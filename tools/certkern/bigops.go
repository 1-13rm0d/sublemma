// Package certkern is a bit-exact Go port of the packed SWAR search kernel
// (`chkT`/`okU`/`topC` ...) used by the search-certificate proofs
// L_meta_136408 / L_meta_136410 in pequalnp-proofs.
//
// Every Lean `Nat` is modelled by an immutable *big.Int; every helper below
// returns an immutable result and never mutates its inputs.  `Nat.sub` is
// truncated subtraction.
package certkern

import (
	"math"
	"math/big"
	"math/bits"
)

// N is an immutable natural number.
type N = *big.Int

var (
	zero    = big.NewInt(0)
	one     = big.NewInt(1)
	pow2Tab [1025]*big.Int
)

func init() {
	for i := range pow2Tab {
		pow2Tab[i] = new(big.Int).Lsh(one, uint(i))
	}
}

func nat(x int64) N {
	if x == 0 {
		return zero
	}
	if x == 1 {
		return one
	}
	return big.NewInt(x)
}

func and(a, b N) N {
	if a.Sign() == 0 || b.Sign() == 0 {
		return zero
	}
	return new(big.Int).And(a, b)
}

func or(a, b N) N {
	if a.Sign() == 0 {
		return b
	}
	if b.Sign() == 0 {
		return a
	}
	return new(big.Int).Or(a, b)
}

func xor(a, b N) N {
	if a.Sign() == 0 {
		return b
	}
	if b.Sign() == 0 {
		return a
	}
	return new(big.Int).Xor(a, b)
}

func add(a, b N) N {
	if a.Sign() == 0 {
		return b
	}
	if b.Sign() == 0 {
		return a
	}
	return new(big.Int).Add(a, b)
}

func mul(a, b N) N {
	if a.Sign() == 0 || b.Sign() == 0 {
		return zero
	}
	if a.IsUint64() && a.Uint64() == 1 {
		return b
	}
	if b.IsUint64() && b.Uint64() == 1 {
		return a
	}
	return new(big.Int).Mul(a, b)
}

// sub is Lean's truncated Nat.sub.
func sub(a, b N) N {
	if b.Sign() == 0 {
		return a
	}
	if a.Cmp(b) <= 0 {
		return zero
	}
	return new(big.Int).Sub(a, b)
}

func shl(a N, k uint) N {
	if a.Sign() == 0 {
		return zero
	}
	if k == 0 {
		return a
	}
	return new(big.Int).Lsh(a, k)
}

func shr(a N, k uint) N {
	if a.Sign() == 0 || k >= uint(a.BitLen()) {
		return zero
	}
	if k == 0 {
		return a
	}
	return new(big.Int).Rsh(a, k)
}

// modUint64 computes x % m for non-negative x and m > 0 without heap allocation.
func modUint64(x N, m uint64) uint64 {
	if m == 1 || x.Sign() == 0 {
		return 0
	}
	if m&(m-1) == 0 {
		if x.IsUint64() {
			return x.Uint64() & (m - 1)
		}
		ws := x.Bits()
		if len(ws) == 0 {
			return 0
		}
		if bits.UintSize == 64 {
			return uint64(ws[0]) & (m - 1)
		}
		lo := uint64(ws[0])
		if len(ws) > 1 {
			lo |= uint64(ws[1]) << 32
		}
		return lo & (m - 1)
	}
	if x.IsUint64() {
		return x.Uint64() % m
	}
	ws := x.Bits()
	var rem uint64
	if bits.UintSize == 64 {
		for i := len(ws) - 1; i >= 0; i-- {
			_, rem = bits.Div64(rem, uint64(ws[i]), m)
		}
		return rem
	}
	// 32-bit big.Word fallback: combine words in pairs (or shift 32 bits per word).
	for i := len(ws) - 1; i >= 0; i-- {
		hi := rem >> 32
		lo := (rem << 32) | uint64(ws[i])
		_, rem = bits.Div64(hi, lo, m)
	}
	return rem
}

// modPow2 computes a % 2^k for non-negative a without general division.
func modPow2(a N, k uint) N {
	if k == 0 || a.Sign() == 0 {
		return zero
	}
	if uint(a.BitLen()) <= k {
		return a
	}
	ws := a.Bits()
	wordBits := uint(bits.UintSize)
	nWords := (k + wordBits - 1) / wordBits
	if int(nWords) > len(ws) {
		return a
	}
	out := make([]big.Word, nWords)
	copy(out, ws[:nWords])
	if rem := k % wordBits; rem != 0 {
		out[nWords-1] &= (big.Word(1) << rem) - 1
	}
	return new(big.Int).SetBits(out)
}

// mod is Lean's Nat.mod (x % 0 = x).
func mod(a, b N) N {
	if b.Sign() == 0 {
		return a
	}
	if a.Sign() == 0 {
		return zero
	}
	if a.Cmp(b) < 0 {
		return a
	}
	bl := uint(b.BitLen())
	if bl > 0 && b.TrailingZeroBits() == bl-1 {
		return modPow2(a, bl-1)
	}
	if b.IsUint64() {
		rem := modUint64(a, b.Uint64())
		if rem == 0 {
			return zero
		}
		if rem == 1 {
			return one
		}
		return new(big.Int).SetUint64(rem)
	}
	return new(big.Int).Mod(a, b)
}

func eq(a, b N) bool { return a.Cmp(b) == 0 }
func le(a, b N) bool { return a.Cmp(b) <= 0 }
func isZ(a N) bool   { return a.Sign() == 0 }

func wordAt(ws []big.Word, i int) big.Word {
	if i < len(ws) {
		return ws[i]
	}
	return 0
}

// andIsZero returns (a & b) == 0 without heap allocation.
func andIsZero(a, b N) bool {
	if a.Sign() == 0 || b.Sign() == 0 {
		return true
	}
	wa, wb := a.Bits(), b.Bits()
	n := len(wa)
	if len(wb) < n {
		n = len(wb)
	}
	for i := 0; i < n; i++ {
		if wa[i]&wb[i] != 0 {
			return false
		}
	}
	return true
}

// hasAllBits returns (a & b) == b without heap allocation.
func hasAllBits(a, b N) bool {
	if b.Sign() == 0 {
		return true
	}
	if a.Sign() == 0 {
		return false
	}
	wa, wb := a.Bits(), b.Bits()
	if len(wa) < len(wb) {
		return false
	}
	for i, w := range wb {
		if wa[i]&w != w {
			return false
		}
	}
	return true
}

// orEquals returns (a | b) == c without heap allocation.
func orEquals(a, b, c N) bool {
	wa, wb, wc := a.Bits(), b.Bits(), c.Bits()
	n := max(len(wa), max(len(wb), len(wc)))
	for i := 0; i < n; i++ {
		if (wordAt(wa, i) | wordAt(wb, i)) != wordAt(wc, i) {
			return false
		}
	}
	return true
}

// orEqualsOr returns (a | b) == (c | d) without heap allocation.
func orEqualsOr(a, b, c, d N) bool {
	wa, wb, wc, wd := a.Bits(), b.Bits(), c.Bits(), d.Bits()
	n := max(max(len(wa), len(wb)), max(len(wc), len(wd)))
	for i := 0; i < n; i++ {
		if (wordAt(wa, i) | wordAt(wb, i)) != (wordAt(wc, i) | wordAt(wd, i)) {
			return false
		}
	}
	return true
}

// and3NonZero returns (a & b & c) != 0 without heap allocation.
func and3NonZero(a, b, c N) bool {
	if a.Sign() == 0 || b.Sign() == 0 || c.Sign() == 0 {
		return false
	}
	wa, wb, wc := a.Bits(), b.Bits(), c.Bits()
	n := min(len(wa), min(len(wb), len(wc)))
	for i := 0; i < n; i++ {
		if wa[i]&wb[i]&wc[i] != 0 {
			return true
		}
	}
	return false
}

// low128 extracts bits [0..63] and [64..127] of non-negative x without allocation.
func low128(x N) (lo, hi uint64) {
	ws := x.Bits()
	if len(ws) == 0 {
		return 0, 0
	}
	if bits.UintSize == 64 {
		lo = uint64(ws[0])
		if len(ws) > 1 {
			hi = uint64(ws[1])
		}
		return lo, hi
	}
	lo = uint64(ws[0])
	if len(ws) > 1 {
		lo |= uint64(ws[1]) << 32
	}
	if len(ws) > 2 {
		hi = uint64(ws[2])
	}
	if len(ws) > 3 {
		hi |= uint64(ws[3]) << 32
	}
	return lo, hi
}

// bitBig is Lean's Nat.testBit x idx for arbitrary-precision non-negative idx;
// indices >= x.BitLen() (including huge values when mod by 0 returns s) are 0.
func bitBig(x, idx N) bool {
	if x == nil || idx == nil || idx.Sign() < 0 || !idx.IsUint64() {
		return false
	}
	u := idx.Uint64()
	if u >= uint64(x.BitLen()) {
		return false
	}
	return x.Bit(int(u)) == 1
}

func pow2(k uint) N {
	if k < uint(len(pow2Tab)) {
		return pow2Tab[k]
	}
	return new(big.Int).Lsh(one, k)
}

// gcdPow2 is Nat.gcd x (2^k).
func gcdPow2(x N, k uint) N {
	if x.Sign() == 0 {
		return pow2(k)
	}
	tz := x.TrailingZeroBits()
	if tz > k {
		tz = k
	}
	return pow2(tz)
}

// tsub is truncated subtraction on small counters.
func tsub(a, b int) int {
	if a <= b {
		return 0
	}
	return a - b
}

func bit(a N, i uint) bool {
	if a == nil || i > uint(math.MaxInt) || i >= uint(a.BitLen()) {
		return false
	}
	return a.Bit(int(i)) == 1
}

// One and Zero are exported fresh constants for callers.
func One() N  { return big.NewInt(1) }
func Zero() N { return big.NewInt(0) }
