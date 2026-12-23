package main

import (
	"errors"
	"fmt"
	"math/big"
	"math/bits"
)

var (
	ErrReducible      = errors.New("reducible polynomial")
	ErrInvalidWitness = errors.New("invalid GF(2) witness")
)

// Polynomial coefficients are packed into bits, with bit i representing X^i.
// Arithmetic helpers do not mutate their input operands.
func polyFromExponents(exps []int) *big.Int {
	p := new(big.Int)
	for _, e := range exps {
		p.SetBit(p, e, 1)
	}
	return p
}

func gf2Degree(a *big.Int) int {
	return a.BitLen() - 1
}

// gf2Mul implements carryless multiplication independently of Kronecker
// substitution, so it can also serve as a reference for spread-form folding.
func gf2Mul(a, b *big.Int) *big.Int {
	if a.BitLen() < b.BitLen() {
		a, b = b, a
	}
	product := new(big.Int)
	var shifted big.Int
	for i, word := range b.Bits() {
		w := uint(word)
		for w != 0 {
			j := bits.TrailingZeros(w)
			shifted.Lsh(a, uint(i*bits.UintSize+j))
			product.Xor(product, &shifted)
			w &= w - 1
		}
	}
	return product
}

// gf2Mod performs polynomial long division using XOR subtraction.
func gf2Mod(a, f *big.Int) *big.Int {
	d := gf2Degree(f)
	if d < 0 {
		panic("gf2Mod: zero modulus")
	}
	r := new(big.Int).Set(a)
	var shifted big.Int
	for k := gf2Degree(r); k >= d; k = gf2Degree(r) {
		shifted.Lsh(f, uint(k-d))
		r.Xor(r, &shifted)
	}
	return r
}

// In characteristic two, squaring simply doubles every occupied exponent
// before reduction. This path is independent of spread-form multiplication.
func gf2SquareMod(a, f *big.Int) *big.Int {
	square := new(big.Int)
	for i, word := range a.Bits() {
		w := uint(word)
		for w != 0 {
			j := bits.TrailingZeros(w)
			square.SetBit(square, 2*(i*bits.UintSize+j), 1)
			w &= w - 1
		}
	}
	return gf2Mod(square, f)
}

func gf2Frobenius(a, f *big.Int, steps int) *big.Int {
	y := new(big.Int).Set(a)
	for i := 0; i < steps; i++ {
		y = gf2SquareMod(y, f)
	}
	return y
}

// gf2ExtGCD returns gcd, u, v satisfying u*a + v*b = gcd in GF(2)[X].
// Each leading-term cancellation is applied to both Bezout coefficients
// alongside the remainder, avoiding any integer quotient arithmetic.
func gf2ExtGCD(a, b *big.Int) (gcd, u, v *big.Int) {
	r0 := new(big.Int).Set(a)
	r1 := new(big.Int).Set(b)
	u0, u1 := big.NewInt(1), new(big.Int)
	v0, v1 := new(big.Int), big.NewInt(1)
	var shifted big.Int

	for r1.Sign() != 0 {
		d := gf2Degree(r1)
		for k := gf2Degree(r0); k >= d; k = gf2Degree(r0) {
			shift := uint(k - d)
			shifted.Lsh(r1, shift)
			r0.Xor(r0, &shifted)
			shifted.Lsh(u1, shift)
			u0.Xor(u0, &shifted)
			shifted.Lsh(v1, shift)
			v0.Xor(v0, &shifted)
		}
		r0, r1 = r1, r0
		u0, u1 = u1, u0
		v0, v1 = v1, v0
	}
	return r0, u0, v0
}

// primeFactorsUint64 returns the distinct prime divisors in ascending order.
// The division-based loop bound avoids overflow in the trial divisor square.
func primeFactorsUint64(d uint64) []uint64 {
	var factors []uint64
	if d < 2 {
		return factors
	}
	for q := uint64(2); q <= d/q; q++ {
		if d%q != 0 {
			continue
		}
		factors = append(factors, q)
		for d%q == 0 {
			d /= q
		}
	}
	if d > 1 {
		factors = append(factors, d)
	}
	return factors
}

// parseHexBitmask admits only unsigned, nonzero hexadecimal bitmasks without
// prefixes, signs, whitespace or separators. Leading zeroes are harmless.
func parseHexBitmask(s string, maxBits int) (*big.Int, error) {
	if len(s) == 0 || maxBits <= 0 {
		return nil, fmt.Errorf("expected nonzero hexadecimal bitmask")
	}
	first := len(s)
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') ||
			(c >= 'a' && c <= 'f') ||
			(c >= 'A' && c <= 'F')) {
			return nil, fmt.Errorf("invalid hexadecimal digit at byte %d", i)
		}
		if c != '0' && first == len(s) {
			first = i
		}
	}
	if first == len(s) {
		return nil, fmt.Errorf("zero bitmask")
	}
	// Bound the significant input before allocating an arbitrary-precision
	// integer, even when called directly rather than through ParseSpec.
	if len(s)-first > (maxBits-1)/4+1 {
		return nil, fmt.Errorf("bitmask exceeds %d bits", maxBits)
	}
	n, ok := new(big.Int).SetString(s[first:], 16)
	if !ok || n.Sign() <= 0 || n.BitLen() > maxBits {
		return nil, fmt.Errorf("expected nonzero bitmask of at most %d bits", maxBits)
	}
	return n, nil
}

// gf2Spread places coefficient i in the low bit of lane i.
func gf2Spread(a *big.Int) *big.Int {
	p := new(big.Int)
	for i, word := range a.Bits() {
		w := uint(word)
		for w != 0 {
			j := bits.TrailingZeros(w)
			p.SetBit(p, kroneckerStride*(i*bits.UintSize+j), 1)
			w &= w - 1
		}
	}
	return p
}

// gf2SpreadMulFold multiplies two reduced polynomials using a single exact
// integer multiplication, then reduces directly in stride-15 spread form.
//
// For degree d <= 4096, each product lane starts at most d. At most d-1
// descending reductions contribute one unit each to any particular lane.
// Even an additive implementation therefore stays below 2*d <= 8192 < 2^15.
// Here we XOR only the lane's parity bit, which is equivalent modulo two and
// cannot introduce a carry. Processed high lanes need not be cleared because
// all taps are strictly lower and only the low d lanes are extracted.
func gf2SpreadMulFold(a, b *big.Int, exps []int) *big.Int {
	d := exps[0]
	// The lane bound requires reduced operands. Keep the helper exact for
	// callers that also use it on unreduced polynomial representatives.
	if a.BitLen() > d || b.BitLen() > d {
		f := polyFromExponents(exps)
		a = gf2Mod(a, f)
		b = gf2Mod(b, f)
	}

	prod := new(big.Int).Mul(gf2Spread(a), gf2Spread(b))
	for k := 2*d - 2; k >= d; k-- {
		if prod.Bit(kroneckerStride*k) == 0 {
			continue
		}
		for _, t := range exps[1:] {
			pos := kroneckerStride * (k - d + t)
			prod.SetBit(prod, pos, prod.Bit(pos)^1)
		}
	}

	result := new(big.Int)
	for i := 0; i < d; i++ {
		if prod.Bit(kroneckerStride*i) != 0 {
			result.SetBit(result, i, 1)
		}
	}
	return result
}

// BuildWitness constructs a compact Rabin certificate, retaining only the
// inverse at each prime-factor checkpoint in the serialized witness.
func BuildWitness(exps []int) (*GF2Witness, error) {
	if err := validateExponents(exps); err != nil {
		return nil, fmt.Errorf("invalid polynomial: %w", err)
	}

	d := exps[0]
	f := polyFromExponents(exps)
	x := big.NewInt(2)
	one := big.NewInt(1)
	factors := primeFactorsUint64(uint64(d))
	checkpoints := make([]*big.Int, len(factors))

	// Ascending prime factors give descending checkpoint indices.
	next := len(factors) - 1
	y := new(big.Int).Set(x)
	for k := 1; k <= d; k++ {
		y = gf2SquareMod(y, f)
		if next >= 0 && k == d/int(factors[next]) {
			checkpoints[next] = new(big.Int).Set(y)
			next--
		}
	}
	if y.Cmp(x) != 0 {
		return nil, fmt.Errorf("%w: degree-%d Frobenius identity failed", ErrReducible, d)
	}

	w := &GF2Witness{
		Degree:   d,
		Inverses: make([]InverseWitness, 0, len(factors)),
	}
	for i, q := range factors {
		h := new(big.Int).Xor(checkpoints[i], x)
		gcd, v, _ := gf2ExtGCD(h, f)
		if gcd.Cmp(one) != 0 {
			return nil, fmt.Errorf("%w: nontrivial gcd at prime factor %d", ErrReducible, q)
		}
		v = gf2Mod(v, f)
		w.Inverses = append(w.Inverses, InverseWitness{
			PrimeFactor: q,
			InverseHex:  v.Text(16),
		})
	}

	// Never emit a certificate merely because the construction succeeded.
	if err := VerifyWitness(exps, w); err != nil {
		return nil, fmt.Errorf("constructed witness failed verification: %w", err)
	}
	return w, nil
}

// VerifyWitness independently recomputes all Frobenius checkpoints and
// checks the supplied single inverses without trusting any builder state.
func VerifyWitness(exps []int, w *GF2Witness) error {
	if err := validateExponents(exps); err != nil {
		return fmt.Errorf("%w: invalid polynomial: %v", ErrInvalidWitness, err)
	}
	if w == nil {
		return fmt.Errorf("%w: missing witness", ErrInvalidWitness)
	}

	d := exps[0]
	if w.Degree != d {
		return fmt.Errorf("%w: degree %d, expected %d", ErrInvalidWitness, w.Degree, d)
	}
	factors := primeFactorsUint64(uint64(d))
	if len(w.Inverses) != len(factors) {
		return fmt.Errorf("%w: expected %d inverses, got %d",
			ErrInvalidWitness, len(factors), len(w.Inverses))
	}
	for i, q := range factors {
		if w.Inverses[i].PrimeFactor != q {
			return fmt.Errorf("%w: inverses[%d] must have prime factor %d",
				ErrInvalidWitness, i, q)
		}
	}

	f := polyFromExponents(exps)
	x := big.NewInt(2)
	one := big.NewInt(1)
	y := new(big.Int).Set(x)
	next := len(factors) - 1

	for k := 1; k <= d; k++ {
		y = gf2SquareMod(y, f)
		if next < 0 || k != d/int(factors[next]) {
			continue
		}

		q := factors[next]
		v, err := parseHexBitmask(w.Inverses[next].InverseHex, d)
		if err != nil {
			return fmt.Errorf("%w: inverse for prime factor %d: %v",
				ErrInvalidWitness, q, err)
		}
		h := new(big.Int).Xor(y, x)
		product := gf2SpreadMulFold(v, h, exps)

		// Cross-check the Kronecker implementation against independent
		// carryless multiplication and polynomial long division.
		reference := gf2Mod(gf2Mul(v, h), f)
		if product.Cmp(reference) != 0 {
			return fmt.Errorf("%w: spread multiplication mismatch at prime factor %d",
				ErrInvalidWitness, q)
		}
		if product.Cmp(one) != 0 {
			return fmt.Errorf("%w: inverse identity failed at prime factor %d",
				ErrInvalidWitness, q)
		}
		next--
	}
	if next >= 0 {
		return fmt.Errorf("%w: missing Frobenius checkpoint", ErrInvalidWitness)
	}
	if y.Cmp(x) != 0 {
		return fmt.Errorf("%w: degree-%d Frobenius identity failed", ErrInvalidWitness, d)
	}
	return nil
}
