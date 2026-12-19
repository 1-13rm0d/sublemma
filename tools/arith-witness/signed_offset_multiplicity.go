package main

import (
	"fmt"
	"math/big"
	"math/bits"
	"sort"
)

type PrimePower struct {
	Prime uint64 `json:"prime"`
	Exp   int    `json:"exp"`
}

type SignedOffsetBoundaryDebit struct {
	W          uint64 `json:"w"`
	U          uint64 `json:"u"`
	DebitMinus bool   `json:"debit_minus"`
	DebitPlus  bool   `json:"debit_plus"`
}

type SignedOffsetSliceReceipt struct {
	Scope          string                      `json:"scope"`
	N              uint64                      `json:"n"`
	R              uint64                      `json:"r"`
	Normalization  string                      `json:"normalization"`
	NormN          uint64                      `json:"norm_n"`
	NormX          uint64                      `json:"norm_x"`
	D              uint64                      `json:"d"`
	Q              uint64                      `json:"q"`
	C              uint64                      `json:"c"`
	Factors        []PrimePower                `json:"factors"`
	BaseCount      uint64                      `json:"base_count"`
	Scale          uint64                      `json:"scale"`
	BoundaryDebits []SignedOffsetBoundaryDebit `json:"boundary_debits"`
	DebitCount     uint64                      `json:"debit_count"`
	Total          uint64                      `json:"total"`
}

type SignedOffsetTotalReceipt struct {
	Scope   string                     `json:"scope"`
	N       uint64                     `json:"n"`
	MaxRoot uint64                     `json:"max_root"`
	Slices  []SignedOffsetSliceReceipt `json:"slices"`
	Total   uint64                     `json:"total"`
}

// signedOffsetMulMod computes a*b modulo m without truncating the product.
// Both operands must be reduced modulo m, so the high word is less than m.
func signedOffsetMulMod(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, rem := bits.Div64(hi, lo, m)
	return rem
}

func signedOffsetPowMod(a, e, m uint64) uint64 {
	v := uint64(1)
	for e != 0 {
		if e&1 != 0 {
			v = signedOffsetMulMod(v, a, m)
		}
		a = signedOffsetMulMod(a, a, m)
		e >>= 1
	}
	return v
}

// signedOffsetIsPrime uses the deterministic Miller-Rabin witness set for
// the entire uint64 range, not a probabilistic primality test.
func signedOffsetIsPrime(n uint64) bool {
	if n < 2 {
		return false
	}
	for _, p := range [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} {
		if n%p == 0 {
			return n == p
		}
	}

	s := bits.TrailingZeros64(n - 1)
	d := (n - 1) >> s
	for _, a := range [...]uint64{2, 325, 9375, 28178, 450775, 9780504, 1795265022} {
		a %= n
		if a == 0 {
			continue
		}
		x := signedOffsetPowMod(a, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		passed := false
		for j := 1; j < s; j++ {
			x = signedOffsetMulMod(x, x, n)
			if x == n-1 {
				passed = true
				break
			}
		}
		if !passed {
			return false
		}
	}
	return true
}

func signedOffsetGCD(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// signedOffsetRhoFactor finds a proper divisor of a known composite.
// Restarting with a different polynomial avoids accepting a failed cycle.
func signedOffsetRhoFactor(n uint64) uint64 {
	for _, p := range [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} {
		if n%p == 0 {
			return p
		}
	}
	for c := uint64(1); c < n; c++ {
		step := func(x uint64) uint64 {
			v := signedOffsetMulMod(x, x, n)
			if v >= n-c {
				return v - (n - c)
			}
			return v + c
		}
		x, y := uint64(2), uint64(2)
		for i := 0; i < 1<<19; i++ {
			x = step(x)
			y = step(step(y))
			var diff uint64
			if x >= y {
				diff = x - y
			} else {
				diff = y - x
			}
			g := signedOffsetGCD(diff, n)
			if g == n {
				break
			}
			if g > 1 {
				return g
			}
		}
	}
	return 0
}

func signedOffsetFactor(n uint64) ([]PrimePower, error) {
	if n == 0 {
		return nil, fmt.Errorf("cannot factor zero")
	}
	counts := make(map[uint64]int)
	var split func(uint64) error
	split = func(v uint64) error {
		if v == 1 {
			return nil
		}
		if signedOffsetIsPrime(v) {
			counts[v]++
			return nil
		}
		p := signedOffsetRhoFactor(v)
		if p <= 1 || p >= v || v%p != 0 {
			return fmt.Errorf("failed to factor %d", v)
		}
		if err := split(p); err != nil {
			return err
		}
		return split(v / p)
	}
	if err := split(n); err != nil {
		return nil, err
	}

	factors := make([]PrimePower, 0, len(counts))
	for p, e := range counts {
		factors = append(factors, PrimePower{Prime: p, Exp: e})
	}
	sort.Slice(factors, func(i, j int) bool {
		return factors[i].Prime < factors[j].Prime
	})
	if err := signedOffsetVerifyFactors(n, factors); err != nil {
		return nil, err
	}
	return factors, nil
}

// Verify the complete product independently of the factorization algorithm.
// No prime power of a uint64 can have exponent greater than 63.
func signedOffsetVerifyFactors(n uint64, factors []PrimePower) error {
	if n == 0 {
		return fmt.Errorf("zero has no prime factorization")
	}
	target := new(big.Int).SetUint64(n)
	product := big.NewInt(1)
	var prev uint64
	for i, f := range factors {
		if f.Prime < 2 || f.Prime <= prev {
			return fmt.Errorf("factor %d is not a strictly ascending prime", i)
		}
		if f.Exp < 1 || f.Exp > 63 {
			return fmt.Errorf("invalid exponent %d for factor %d", f.Exp, f.Prime)
		}
		if !signedOffsetIsPrime(f.Prime) {
			return fmt.Errorf("composite factor %d", f.Prime)
		}
		power := new(big.Int).Exp(
			new(big.Int).SetUint64(f.Prime),
			big.NewInt(int64(f.Exp)),
			nil,
		)
		product.Mul(product, power)
		if product.Cmp(target) > 0 {
			return fmt.Errorf("factor product exceeds %d", n)
		}
		prev = f.Prime
	}
	if product.Cmp(target) != 0 {
		return fmt.Errorf("incomplete factorization of %d", n)
	}
	return nil
}

func signedOffsetBaseCount(c uint64, factors []PrimePower) (uint64, error) {
	if c%8 != 6 {
		return 0, fmt.Errorf("norm %d is not 6 modulo 8", c)
	}
	if err := signedOffsetVerifyFactors(c, factors); err != nil {
		return 0, err
	}

	product := uint64(1)
	inertOdd := false
	for _, f := range factors {
		switch f.Prime % 20 {
		case 1, 3, 7, 9:
			m := uint64(f.Exp + 1)
			if product > ^uint64(0)/m {
				return 0, fmt.Errorf("split-prime product overflow")
			}
			product *= m
		case 11, 13, 17, 19:
			if f.Exp%2 != 0 {
				inertOdd = true
			}
		default:
			if f.Prime != 2 && f.Prime != 5 {
				return 0, fmt.Errorf("unclassified prime %d", f.Prime)
			}
		}
	}
	if inertOdd {
		return 0, nil
	}
	if product%2 != 0 {
		return 0, fmt.Errorf("odd split-prime product for norm %d", c)
	}
	return product / 2, nil
}

func signedOffsetNormalize(n, r uint64) (string, uint64, uint64, error) {
	if n%32 != 28 {
		return "", 0, 0, fmt.Errorf("input %d is not 28 modulo 32", n)
	}
	if r == 0 || r%4 == 0 {
		return "", 0, 0, fmt.Errorf("inadmissible root %d", r)
	}
	if r > isqrtUint64(isqrtUint64(n-1)) {
		return "", 0, 0, fmt.Errorf("root %d does not satisfy r^4 < n", r)
	}
	x := r * r
	if r%2 != 0 {
		return "odd_r", n, x, nil
	}
	return "even_2_mod_4", n / 4, x / 2, nil
}

// signedOffsetGeometry derives all normalized quantities from the original
// input. In particular, no receipt-supplied square root or norm is trusted.
func signedOffsetGeometry(n, r, d uint64) (*SignedOffsetSliceReceipt, error) {
	normalization, normN, x, err := signedOffsetNormalize(n, r)
	if err != nil {
		return nil, err
	}
	if d == 0 || d%2 == 0 {
		return nil, fmt.Errorf("offset %d is not positive and odd", d)
	}
	// The root bound established by signedOffsetNormalize makes x*x safe.
	if x*x >= normN {
		return nil, fmt.Errorf("normalized square is not below the input")
	}

	a := new(big.Int).SetUint64(x)
	a.Mul(a, big.NewInt(12))
	a.Mul(a, a)
	b := new(big.Int).SetUint64(d)
	b.Mul(b, big.NewInt(5))
	b.Mul(b, b)
	q2 := new(big.Int).Add(a, b)
	q := new(big.Int).Sqrt(q2)
	if new(big.Int).Mul(q, q).Cmp(q2) != 0 {
		return nil, fmt.Errorf("offset %d does not give an exact square", d)
	}
	if !q.IsUint64() {
		return nil, fmt.Errorf("square root does not fit uint64")
	}

	c := new(big.Int).SetUint64(normN - x*x)
	c.Mul(c, big.NewInt(5))
	d2 := new(big.Int).SetUint64(d)
	d2.Mul(d2, d2)
	c.Sub(c, d2)
	if c.Sign() <= 0 {
		return nil, fmt.Errorf("non-positive norm for root %d offset %d", r, d)
	}
	if !c.IsUint64() {
		return nil, fmt.Errorf("norm does not fit uint64")
	}
	if c.Uint64()%8 != 6 {
		return nil, fmt.Errorf("norm is not 6 modulo 8")
	}

	return &SignedOffsetSliceReceipt{
		Scope:         "slice",
		N:             n,
		R:             r,
		Normalization: normalization,
		NormN:         normN,
		NormX:         x,
		D:             d,
		Q:             q.Uint64(),
		C:             c.Uint64(),
	}, nil
}

// signedOffsetBoundary enumerates exactly the positive squares U^2 = C-5w^2
// in the strict boundary U < 2D. The two signed failures are independent.
func signedOffsetBoundary(c, d, base uint64) (uint64, []SignedOffsetBoundaryDebit, uint64, uint64, error) {
	if c == 0 || d == 0 {
		return 0, nil, 0, 0, fmt.Errorf("invalid boundary parameters")
	}
	scale := uint64(1)
	if d%5 == 0 {
		scale = 2
	}
	if base > ^uint64(0)/scale {
		return 0, nil, 0, 0, fmt.Errorf("raw count overflow")
	}
	total := scale * base
	debits := make([]SignedOffsetBoundaryDebit, 0)
	var count uint64

	// Compare t directly with 4D^2 rather than subtracting 4D^2 from C.
	// If 4D^2 exceeds uint64, every possible t is below the boundary.
	bound := new(big.Int).SetUint64(d)
	bound.Mul(bound, bound)
	bound.Lsh(bound, 2)
	boundFits := bound.IsUint64()
	bound64 := bound.Uint64()

	for w := isqrtUint64((c - 1) / 5); w > 0; w-- {
		// The initial bound on w guarantees 5*w*w < c without overflow.
		t := c - 5*w*w
		if boundFits && t >= bound64 {
			break
		}
		u, square := exactSqrtUint64(t)
		if !square {
			continue
		}

		// U < 2D is equivalent to floor(U/2) < D. Reducing each
		// operand modulo 5 avoids both signed and unsigned overflow.
		debitMinus := u%5 == 2*(d%5)%5 && u/2 < d
		debitPlus := (u%5+2*(d%5))%5 == 0 && 2*u < d
		if debitMinus {
			if total == 0 {
				return 0, nil, 0, 0, fmt.Errorf("minus debit makes total negative")
			}
			total--
			count++
		}
		if debitPlus {
			if total == 0 {
				return 0, nil, 0, 0, fmt.Errorf("plus debit makes total negative")
			}
			total--
			count++
		}
		if debitMinus || debitPlus {
			debits = append(debits, SignedOffsetBoundaryDebit{
				W:          w,
				U:          u,
				DebitMinus: debitMinus,
				DebitPlus:  debitPlus,
			})
		}
	}
	return scale, debits, count, total, nil
}

// CertifySignedOffsetSlice certifies one admissible (r,D) slice only.
func CertifySignedOffsetSlice(n, r, d uint64) (*SignedOffsetSliceReceipt, error) {
	rec, err := signedOffsetGeometry(n, r, d)
	if err != nil {
		return nil, err
	}
	rec.Factors, err = signedOffsetFactor(rec.C)
	if err != nil {
		return nil, err
	}
	rec.BaseCount, err = signedOffsetBaseCount(rec.C, rec.Factors)
	if err != nil {
		return nil, err
	}
	rec.Scale, rec.BoundaryDebits, rec.DebitCount, rec.Total, err =
		signedOffsetBoundary(rec.C, rec.D, rec.BaseCount)
	if err != nil {
		return nil, err
	}
	if err := VerifySignedOffsetSliceReceipt(rec); err != nil {
		return nil, err
	}
	return rec, nil
}

// VerifySignedOffsetSliceReceipt rederives the geometry, verifies the supplied
// prime powers, and independently replays every signed boundary correction.
func VerifySignedOffsetSliceReceipt(rec *SignedOffsetSliceReceipt) error {
	if rec == nil {
		return fmt.Errorf("nil signed-offset slice receipt")
	}
	if rec.Scope != "slice" {
		return fmt.Errorf("invalid signed-offset slice scope %q", rec.Scope)
	}
	want, err := signedOffsetGeometry(rec.N, rec.R, rec.D)
	if err != nil {
		return err
	}
	if rec.Normalization != want.Normalization || rec.NormN != want.NormN || rec.NormX != want.NormX {
		return fmt.Errorf("incorrect signed-offset normalization")
	}
	if rec.Q != want.Q {
		return fmt.Errorf("incorrect signed-offset square root")
	}
	if rec.C != want.C {
		return fmt.Errorf("incorrect signed-offset norm")
	}
	base, err := signedOffsetBaseCount(want.C, rec.Factors)
	if err != nil {
		return err
	}
	if rec.BaseCount != base {
		return fmt.Errorf("incorrect signed-offset base count")
	}
	scale, debits, count, total, err := signedOffsetBoundary(want.C, want.D, base)
	if err != nil {
		return err
	}
	if rec.Scale != scale {
		return fmt.Errorf("incorrect signed-offset scale")
	}
	if len(rec.BoundaryDebits) != len(debits) {
		return fmt.Errorf("incorrect number of signed-offset boundary records")
	}
	for i := range debits {
		if rec.BoundaryDebits[i] != debits[i] {
			return fmt.Errorf("incorrect signed-offset boundary record %d", i)
		}
	}
	if rec.DebitCount != count {
		return fmt.Errorf("incorrect signed-offset debit count")
	}
	if rec.Total != total {
		return fmt.Errorf("incorrect signed-offset slice total")
	}
	return nil
}

// signedOffsetOffsets enumerates every admissible D for one normalized root.
// For L=12X, (Q-5D)(Q+5D)=L^2. Every positive D therefore corresponds to
// exactly one divisor a=Q-5D below L, with b=L^2/a and b-a=10D.
// Factoring L and doubling its prime exponents avoids storing L^2 in uint64.
func signedOffsetOffsets(normN, x uint64) ([]uint64, error) {
	if x == 0 || x > ^uint64(0)/12 || x > (normN-1)/x || normN == 0 {
		return nil, fmt.Errorf("invalid normalized input for offset enumeration")
	}
	leg := 12 * x
	factors, err := signedOffsetFactor(leg)
	if err != nil {
		return nil, err
	}

	leg2 := new(big.Int).SetUint64(leg)
	leg2.Mul(leg2, leg2)
	// C > 0 is equivalent to D <= floor(sqrt(5*(N-X^2)-1)).
	maxD := new(big.Int).SetUint64(normN - x*x)
	maxD.Mul(maxD, big.NewInt(5))
	maxD.Sub(maxD, big.NewInt(1))
	maxD.Sqrt(maxD)

	offsets := make([]uint64, 0)
	var visit func(int, uint64) error
	visit = func(i int, a uint64) error {
		if i == len(factors) {
			divisor := new(big.Int).SetUint64(a)
			b, rem := new(big.Int).QuoRem(leg2, divisor, new(big.Int))
			if rem.Sign() != 0 {
				return fmt.Errorf("invalid divisor of squared leg")
			}
			diff := new(big.Int).Sub(b, divisor)
			if diff.Sign() <= 0 {
				return nil
			}
			d, rem := new(big.Int).QuoRem(diff, big.NewInt(10), new(big.Int))
			if rem.Sign() != 0 || d.Bit(0) == 0 || d.Cmp(maxD) > 0 {
				return nil
			}
			if !d.IsUint64() {
				return fmt.Errorf("admissible offset does not fit uint64")
			}
			offsets = append(offsets, d.Uint64())
			return nil
		}

		f := factors[i]
		for e := 0; e <= 2*f.Exp; e++ {
			if err := visit(i+1, a); err != nil {
				return err
			}
			// Only a < L can give a positive offset. All remaining
			// prime-power multipliers are at least one.
			if e == 2*f.Exp || a > (leg-1)/f.Prime {
				break
			}
			a *= f.Prime
		}
		return nil
	}
	if err := visit(0, 1); err != nil {
		return nil, err
	}
	sort.Slice(offsets, func(i, j int) bool {
		return offsets[i] < offsets[j]
	})
	for i := 1; i < len(offsets); i++ {
		if offsets[i] == offsets[i-1] {
			return nil, fmt.Errorf("duplicate enumerated offset %d", offsets[i])
		}
	}
	return offsets, nil
}

// signedOffsetWalk visits the complete admissible set in strict (R,D) order.
// Roots divisible by four are excluded by the normalization contract.
func signedOffsetWalk(n uint64, visit func(r, d uint64) error) error {
	if n%32 != 28 {
		return fmt.Errorf("input %d is not 28 modulo 32", n)
	}
	maxRoot := isqrtUint64(isqrtUint64(n - 1))
	for r := uint64(1); r <= maxRoot; r++ {
		if r%4 == 0 {
			continue
		}
		_, normN, x, err := signedOffsetNormalize(n, r)
		if err != nil {
			return err
		}
		offsets, err := signedOffsetOffsets(normN, x)
		if err != nil {
			return fmt.Errorf("root %d: %w", r, err)
		}
		for _, d := range offsets {
			if err := visit(r, d); err != nil {
				return fmt.Errorf("root %d offset %d: %w", r, d, err)
			}
		}
	}
	return nil
}

// CertifySignedOffsetTotal certifies the full positive-x multiplicity. For
// n = 4*(8k+7), Legendre's three-square theorem excludes x=0 as well.
func CertifySignedOffsetTotal(n uint64) (*SignedOffsetTotalReceipt, error) {
	if n%32 != 28 {
		return nil, fmt.Errorf("input %d is not 28 modulo 32", n)
	}
	rec := &SignedOffsetTotalReceipt{
		Scope:   "full_input",
		N:       n,
		MaxRoot: isqrtUint64(isqrtUint64(n - 1)),
		Slices:  make([]SignedOffsetSliceReceipt, 0),
	}
	err := signedOffsetWalk(n, func(r, d uint64) error {
		slice, err := CertifySignedOffsetSlice(n, r, d)
		if err != nil {
			return err
		}
		if slice.Total > ^uint64(0)-rec.Total {
			return fmt.Errorf("signed-offset total overflow")
		}
		rec.Slices = append(rec.Slices, *slice)
		rec.Total += slice.Total
		return nil
	})
	if err != nil {
		return nil, err
	}
	if err := VerifySignedOffsetTotalReceipt(rec); err != nil {
		return nil, err
	}
	return rec, nil
}

// VerifySignedOffsetTotalReceipt regenerates the full admissible index set
// from N, including zero-multiplicity slices. Neither the claimed root bound
// nor the supplied slice list controls the enumeration.
func VerifySignedOffsetTotalReceipt(rec *SignedOffsetTotalReceipt) error {
	if rec == nil {
		return fmt.Errorf("nil signed-offset total receipt")
	}
	if rec.Scope != "full_input" {
		return fmt.Errorf("invalid signed-offset total scope %q", rec.Scope)
	}
	if rec.N%32 != 28 {
		return fmt.Errorf("input %d is not 28 modulo 32", rec.N)
	}
	maxRoot := isqrtUint64(isqrtUint64(rec.N - 1))
	if rec.MaxRoot != maxRoot {
		return fmt.Errorf("incorrect signed-offset maximum root")
	}

	index := 0
	var total uint64
	err := signedOffsetWalk(rec.N, func(r, d uint64) error {
		if index >= len(rec.Slices) {
			return fmt.Errorf("missing signed-offset slice")
		}
		slice := &rec.Slices[index]
		if slice.N != rec.N || slice.R != r || slice.D != d {
			return fmt.Errorf("unexpected signed-offset slice at index %d", index)
		}
		if err := VerifySignedOffsetSliceReceipt(slice); err != nil {
			return err
		}
		if slice.Total > ^uint64(0)-total {
			return fmt.Errorf("signed-offset total overflow")
		}
		total += slice.Total
		index++
		return nil
	})
	if err != nil {
		return err
	}
	if index != len(rec.Slices) {
		return fmt.Errorf("extra signed-offset slices after index %d", index)
	}
	if rec.Total != total {
		return fmt.Errorf("incorrect signed-offset full-input total")
	}
	return nil
}
