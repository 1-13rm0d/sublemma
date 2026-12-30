package main

import (
	"math"
	"math/big"
)

type interval struct{ Lo, Hi *big.Rat }

func point(x *big.Rat) interval { return interval{x, x} }

func symmetric(x *big.Rat) interval { return interval{new(big.Rat).Neg(x), x} }

func (x interval) mid() *big.Rat { return quotient(plus(x.Lo, x.Hi), integer(2)) }

func (x interval) width() *big.Rat { return minus(x.Hi, x.Lo) }

func (x interval) add(y interval) interval { return interval{plus(x.Lo, y.Lo), plus(x.Hi, y.Hi)} }

func (x interval) neg() interval { return interval{new(big.Rat).Neg(x.Hi), new(big.Rat).Neg(x.Lo)} }

func (x interval) mul(y interval) interval { return corners(x, y, times) }

func corners(x, y interval, f func(*big.Rat, *big.Rat) *big.Rat) interval {
	lo := f(x.Lo, y.Lo)
	hi := lo
	for _, z := range []*big.Rat{f(x.Lo, y.Hi), f(x.Hi, y.Lo), f(x.Hi, y.Hi)} {
		if z.Cmp(lo) < 0 {
			lo = z
		}
		if z.Cmp(hi) > 0 {
			hi = z
		}
	}
	return interval{lo, hi}
}

// Count scalar endpoint operations (including natural powers) and comparisons.
// Division takes four corner quotients, six extrema tests and two sign tests.
type cost struct{ ops, cmps int }

func (c *cost) apply(op string, x, y interval, n int) interval {
	switch op {
	case "neg":
		c.ops += 2
		return x.neg()
	case "add":
		c.ops += 2
		return x.add(y)
	case "sub":
		c.ops += 2
		return interval{minus(x.Lo, y.Hi), minus(x.Hi, y.Lo)}
	case "mul":
		c.ops += 4
		c.cmps += 6
		return x.mul(y)
	case "div":
		a, b := y.Lo.Sign(), y.Hi.Sign()
		require(a > 0 || b < 0, "DIV_CONTAINS_ZERO")
		c.ops += 4
		c.cmps += 8
		return corners(x, y, func(a, b *big.Rat) *big.Rat { return checked(new(big.Rat).Quo(a, b)) })
	case "pow":
		c.ops += 2
		l, h := power(x.Lo, n), power(x.Hi, n)
		if n > 0 && n%2 == 0 {
			c.cmps += 3
			if l.Cmp(h) > 0 {
				l, h = h, l
			}
			a, b := x.Lo.Sign(), x.Hi.Sign()
			if a <= 0 && b >= 0 {
				l = integer(0)
			}
		}
		return interval{l, h}
	}
	panic(rejection("invalid arithmetic node"))
}

func (x interval) pow(n int) interval { return new(cost).apply("pow", x, interval{}, n) }

func expEndpoint(x *big.Rat, n int, upper bool) *big.Rat {
	scale := integer(1)
	if x.Sign() > 0 {
		k := ceilDiv(x.Num(), x.Denom())
		require(k.IsInt64() && k.Sign() >= 0 && k.Int64() <= math.MaxInt && k.Int64() <= maxTaylorExpCeil, "exp ceiling exceeds cap")
		scale = power(integer(3), int(k.Int64()))
	}
	term := integer(1)
	sum := term
	for i := 1; i <= n; i++ {
		term = quotient(times(term, x), integer(i))
		sum = plus(sum, term)
	}
	delta := times(scale, absRat(quotient(times(term, x), integer(n+1))))
	if upper {
		return plus(sum, delta)
	}
	return minus(sum, delta)
}

func sinRange(x interval, m int) interval {
	sum := point(integer(0))
	fact := integer(1)
	for i := 1; i <= 2*m+3; i++ {
		fact = times(fact, integer(i))
		if i%2 == 0 {
			continue
		}
		p := x.pow(i)
		if i == 2*m+3 {
			radius := absRat(p.Lo)
			if absRat(p.Hi).Cmp(radius) > 0 {
				radius = absRat(p.Hi)
			}
			sum = sum.add(symmetric(quotient(radius, fact)))
			break
		}
		sign := 1
		if i%4 == 3 {
			sign = -1
		}
		sum = sum.add(p.mul(point(quotient(integer(sign), fact))))
	}
	if sum.Lo.Cmp(integer(-1)) < 0 {
		sum.Lo = integer(-1)
	}
	if sum.Hi.Cmp(integer(1)) > 0 {
		sum.Hi = integer(1)
	}
	return sum
}

func logRange(x interval, n, m int) interval {
	require(x.Lo.Sign() > 0, "LOG_DOMAIN")
	one := integer(1)
	c := x.mid()
	u := quotient(minus(c, one), plus(c, one))
	rho := quotient(x.width(), plus(x.Lo, x.Hi))
	center := integer(0)
	for j := 0; j <= m; j++ {
		i := 2*j + 1
		center = plus(center, quotient(power(u, i), integer(i)))
	}
	i := 2*m + 3
	tail := quotient(times(integer(2), power(absRat(u), i)), times(integer(i), minus(one, times(u, u))))
	sum := point(times(integer(2), center)).add(symmetric(tail))
	for j := 1; j <= n; j++ {
		sign := 1
		if j%2 == 0 {
			sign = -1
		}
		sum = sum.add(symmetric(rho).pow(j).mul(point(quotient(integer(sign), integer(j)))))
	}
	return sum.add(symmetric(quotient(power(rho, n+1), times(integer(n+1), minus(one, rho)))))
}

// Generalized Horner recurrence for the normalized derivatives. Evaluate
// the last derivative over the entire box for the Lagrange term.
func polyRange(x interval, p []*big.Rat, n int) interval {
	c := point(x.mid())
	h := symmetric(quotient(x.width(), integer(2)))
	a := make([]interval, min(len(p), n+1))
	for i := range a {
		a[i] = point(integer(0))
	}
	for i := len(p) - 1; i >= 0; i-- {
		for j := len(a) - 1; j >= 0; j-- {
			lower := point(p[i])
			if j > 0 {
				lower = a[j-1]
			}
			a[j] = a[j].mul(c).add(lower)
		}
	}
	if n+1 < len(p) {
		r := point(integer(0))
		for i := len(p) - 1; i >= n+1; i-- {
			b := new(big.Rat).SetInt(new(big.Int).Binomial(int64(i), int64(n+1)))
			r = r.mul(x).add(point(times(p[i], b)))
		}
		a = append(a, r)
	}
	sum := a[0]
	for j := 1; j < len(a); j++ {
		sum = sum.add(a[j].mul(h.pow(j)))
	}
	return sum
}
