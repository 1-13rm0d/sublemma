package main

import (
	"math/big"
	"slices"
)

const (
	maxVars   = 12
	maxDegree = 256
	maxTerms  = 4096
	maxBits   = 4096
	maxRows   = 64
	maxPairs  = 2016
	maxDim    = 64
)

// Only explicit validation and resource failures unwind to the request boundary.
type failure string

func require(ok bool, msg string) {
	if !ok {
		panic(failure(msg))
	}
}

type mon [maxVars]uint16

func axis(i int) mon { var a mon; a[i] = 1; return a }
func degree(a mon) int {
	d := 0
	for _, x := range a {
		d += int(x)
	}
	return d
}
func product(a, b mon) mon {
	require(degree(a)+degree(b) <= maxDegree, "degree limit")
	for i := range a {
		a[i] += b[i]
	} // sum bounded before uint16 addition
	return a
}
func factor(a, b mon) (mon, bool) {
	for i := range a {
		if a[i] < b[i] {
			return mon{}, false
		}
		a[i] -= b[i]
	}
	return a, true
}

type ring struct {
	n                            int
	binary, lex                  bool
	steps, products, outputBytes int
}

func (r *ring) charge(n int) { r.steps += n; require(r.steps <= 20_000_000, "step limit") }
func (r *ring) cmp(a, b mon) int {
	if r.lex {
		return slices.Compare(a[:], b[:])
	}
	if d := degree(a) - degree(b); d != 0 {
		return d
	}
	for i := r.n - 1; i >= 0; i-- {
		if a[i] != b[i] {
			return int(b[i]) - int(a[i])
		}
	}
	return 0
}

// Scalars are immutable. The zero value represents zero in either field.
type scalar struct {
	q   *big.Rat
	bit uint8
}

func rational(q *big.Rat) scalar {
	require(q.Num().BitLen() <= maxBits && q.Denom().BitLen() <= maxBits, "coefficient bit limit")
	if q.Sign() == 0 {
		return scalar{}
	}
	return scalar{q: q}
}
func (r *ring) one() scalar {
	if r.binary {
		return scalar{bit: 1}
	}
	return rational(big.NewRat(1, 1))
}
func (a scalar) neg() scalar {
	if a.q == nil {
		return a
	}
	return rational(new(big.Rat).Neg(a.q))
}
func (a scalar) add(b scalar) scalar {
	if a == (scalar{}) {
		return b
	}
	if b == (scalar{}) {
		return a
	}
	if a.q == nil {
		return scalar{bit: a.bit ^ b.bit}
	}
	return rational(new(big.Rat).Add(a.q, b.q))
}
func (a scalar) mul(b scalar) scalar {
	if a.q == nil || b.q == nil {
		return scalar{bit: a.bit & b.bit}
	}
	return rational(new(big.Rat).Mul(a.q, b.q))
}
func (a scalar) div(b scalar) scalar {
	require(b != (scalar{}), "division by zero")
	if a.q == nil {
		return a
	}
	return rational(new(big.Rat).Quo(a.q, b.q))
}

type poly map[mon]scalar

func (r *ring) unit() poly { return poly{{}: r.one()} }
func (p poly) accumulate(a mon, c scalar) {
	c = p[a].add(c)
	if c == (scalar{}) {
		delete(p, a)
	} else {
		p[a] = c
		require(len(p) <= maxTerms, "term limit")
	}
}
func (r *ring) keys(p poly) []mon {
	a := make([]mon, 0, len(p))
	for m := range p {
		a = append(a, m)
	}
	slices.SortFunc(a, func(x, y mon) int { return r.cmp(y, x) })
	return a
}
func (r *ring) lm(p poly) mon {
	require(len(p) > 0, "zero has no leader")
	r.charge(len(p))
	var a mon
	for b := range p {
		if r.cmp(b, a) > 0 {
			a = b
		}
	}
	return a
}
func (r *ring) add(p, q poly) poly {
	r.charge(len(p) + len(q))
	s := poly{}
	for a, c := range p {
		s[a] = c
	}
	for _, a := range r.keys(q) {
		s.accumulate(a, q[a])
	}
	return s
}
func (r *ring) mul(p, q poly) poly {
	if len(p)*len(q) == 0 {
		return poly{}
	}
	r.products += len(p) * len(q)
	require(r.products <= 1_000_000, "term product limit")
	s := poly{}
	// Fixed order makes intermediate support and bit limits deterministic.
	bs := r.keys(q)
	for _, a := range r.keys(p) {
		for _, b := range bs {
			s.accumulate(product(a, b), p[a].mul(q[b]))
		}
	}
	return s
}
func (r *ring) sub(p, q poly) poly   { return r.add(p, r.mul(poly{{}: r.one().neg()}, q)) }
func (r *ring) equal(p, q poly) bool { return len(r.sub(p, q)) == 0 }
func (r *ring) dot(a, b []poly) poly {
	require(len(a) == len(b), "row width")
	s := poly{}
	for i, p := range a {
		s = r.add(s, r.mul(p, b[i]))
	}
	return s
}
func (r *ring) standard(a mon, g []poly) bool {
	for _, p := range g {
		if _, ok := factor(a, r.lm(p)); ok {
			return false
		}
	}
	return true
}
