// Package ratinterval computes rigorous bounds using rational arithmetic.
package ratinterval

import (
	"errors"
	"math/big"
	"math/bits"
	"sync"
)

// Interval is an immutable closed interval. Accessors return independent values.
type Interval struct{ lo, hi *big.Rat }

func (i Interval) Lo() *big.Rat                 { return new(big.Rat).Set(i.lo) }
func (i Interval) Hi() *big.Rat                 { return new(big.Rat).Set(i.hi) }
func (i Interval) Bounds() (*big.Rat, *big.Rat) { return i.Lo(), i.Hi() }
func (i Interval) Width() *big.Rat              { return new(big.Rat).Sub(i.hi, i.lo) }

// LnCache shares immutable bounds for ln(2) by series length across goroutines.
// The zero value is ready for use. A nil receiver disables caching.
type LnCache struct {
	mu      sync.RWMutex
	byTerms map[int]Interval
}

func NewLnCache() *LnCache { return new(LnCache) }

// Ln encloses the natural logarithm of positive x with width strictly below
// 2^(-precBits). Precision must be in [1, 65536].
func Ln(x *big.Rat, precBits int) (Interval, error) {
	return (*LnCache)(nil).Ln(x, precBits)
}

// Ln computes the same bounds as Ln while reusing ln(2).
func (c *LnCache) Ln(x *big.Rat, precBits int) (Interval, error) {
	if x == nil || x.Sign() <= 0 {
		return Interval{}, errors.New("ln requires a positive argument")
	}
	if precBits <= 0 || precBits > 1<<16 {
		return Interval{}, errors.New("ln precision must be in [1, 65536]")
	}

	// Align the leading bits. The ratio is in (1/2, 2), so at most one
	// correction is needed to obtain x = 2^k y with 1 <= y < 2.
	n, d := x.Num(), x.Denom()
	k := n.BitLen() - d.BitLen()
	if k > 0 {
		d = new(big.Int).Lsh(d, uint(k))
	} else if k < 0 {
		n = new(big.Int).Lsh(n, uint(-k))
	}
	if n.Cmp(d) < 0 {
		n = new(big.Int).Lsh(n, 1)
		k--
	}
	y := new(big.Rat).SetFrac(n, d)

	// Each tail is at most (3/4)*9^(-m). For |k|+1 <= 64,
	// 3m >= precBits+6 suffices for the sum of the scaled tails.
	// Both bit lengths are positive, so even after correction k > MinInt.
	absK := k
	if k < 0 {
		absK = -k
	}
	extra := 8
	if absK > 63 {
		extra += bits.Len64(uint64(absK) + 1)
	}
	m := (precBits + extra) / 3
	result := series(y, m)
	if k == 0 {
		return result, nil
	}
	lo, hi := c.ln2(m).Bounds()
	if k < 0 {
		lo, hi = hi, lo
	}
	scale := big.NewRat(int64(k), 1)
	lo.Mul(lo, scale).Add(lo, result.lo)
	hi.Mul(hi, scale).Add(hi, result.hi)
	return Interval{lo, hi}, nil
}

func (c *LnCache) ln2(m int) Interval {
	if c == nil {
		return series(big.NewRat(2, 1), m)
	}
	c.mu.RLock()
	v, ok := c.byTerms[m]
	c.mu.RUnlock()
	if ok {
		return v
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if v, ok := c.byTerms[m]; ok {
		return v
	}
	if c.byTerms == nil {
		c.byTerms = make(map[int]Interval)
	}
	v = series(big.NewRat(2, 1), m)
	c.byTerms[m] = v
	return v
}

// For 1 <= y <= 2, sum the first m odd powers of u weighted by
// 2/(2j+1). Bounding every omitted denominator below by 2m+1
// gives a geometric tail of at most 2u^(2m+1)/((2m+1)(1-u²)).
func series(y *big.Rat, m int) Interval {
	one := big.NewRat(1, 1)
	u := new(big.Rat).Sub(y, one)
	if u.Sign() == 0 {
		return Interval{new(big.Rat), new(big.Rat)}
	}
	u.Quo(u, new(big.Rat).Add(y, one))
	square := new(big.Rat).Mul(u, u)
	term := new(big.Rat).Add(u, u)
	sum, part := new(big.Rat), new(big.Rat)
	for j := 0; j < m; j++ {
		sum.Add(sum, part.Quo(term, big.NewRat(int64(2*j+1), 1)))
		term.Mul(term, square)
	}
	denom := new(big.Rat).Sub(one, square)
	denom.Mul(denom, big.NewRat(int64(2*m+1), 1))
	tail := term.Quo(term, denom)
	return Interval{sum, new(big.Rat).Add(sum, tail)}
}
