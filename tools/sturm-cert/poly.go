package main

import "math/big"

// Coefficients are immutable. Only division's private working copy is mutated.
type rat = big.Rat
type poly []*rat

func integer(n int) *rat { return big.NewRat(int64(n), 1) }
func trim(p poly) poly {
	for len(p) > 0 && p[len(p)-1].Sign() == 0 {
		p = p[:len(p)-1]
	}
	return p
}

func (p poly) lead() *rat { return p[len(p)-1] }
func (p poly) derivative() poly {
	d := make(poly, len(p)-1)
	for i := range d {
		d[i] = new(rat).Mul(integer(i+1), p[i+1])
	}
	return d
}

func (p poly) sign(x *rat) int {
	y := new(rat)
	for i := len(p) - 1; i >= 0; i-- {
		y.Mul(y, x).Add(y, p[i])
	}
	return y.Sign()
}

func (p poly) scale(c *rat) poly {
	q := make(poly, len(p))
	for i, a := range p {
		q[i] = new(rat).Mul(a, c)
	}
	return q
}

func divRem(p, q poly) (poly, poly) {
	r := p.scale(integer(1))
	b := make(poly, max(0, len(p)-len(q)+1))
	for i := len(b) - 1; i >= 0; i-- {
		b[i] = new(rat).Quo(r[i+len(q)-1], q.lead())
		for j, a := range q {
			r[i+j].Sub(r[i+j], new(rat).Mul(a, b[i]))
		}
	}
	return trim(b), trim(r)
}

// primitive returns the positive factor clearing denominators and removing content.
func primitive(p poly) *rat {
	g, l := new(big.Int), big.NewInt(1)
	for _, a := range p {
		g.GCD(nil, nil, g, a.Num())
		d := new(big.Int).GCD(nil, nil, l, a.Denom())
		l.Quo(l, d).Mul(l, a.Denom())
	}
	return new(rat).SetFrac(l, g)
}

func squareFree(p poly) poly {
	a, b := p, p.derivative()
	for len(b) > 0 {
		_, r := divRem(a, b)
		if len(r) > 0 {
			r = r.scale(primitive(r))
		}
		a, b = b, r
	}
	q, _ := divRem(p, a.scale(new(rat).Inv(a.lead())))
	return q
}

type chain struct {
	seq    []poly
	scales []*rat
}

func sturm(p poly) chain {
	f := squareFree(p)
	s := chain{[]poly{f}, []*rat{}}
	if len(f) == 1 {
		return s
	}
	a, b := f, f.derivative()
	s.seq = append(s.seq, b)
	for len(b) > 1 {
		_, r := divRem(a, b)
		c := primitive(r)
		a, b = b, r.scale(new(rat).Neg(c))
		s.seq = append(s.seq, b)
		s.scales = append(s.scales, c)
	}
	return s
}

func (s chain) variations(x *rat) int {
	prev, v := 0, 0
	for _, p := range s.seq {
		t := p.sign(x)
		if t == 0 {
			continue
		}
		if prev*t < 0 {
			v++
		}
		prev = t
	}
	return v
}

func bound(p poly) *rat {
	m := new(rat)
	for _, a := range p[:len(p)-1] {
		t := new(rat).Quo(a, p.lead())
		if t.Abs(t).Cmp(m) > 0 {
			m = t
		}
	}
	return m.Add(m, integer(1))
}

type root struct {
	Interval [2]string `json:"interval"`
	Exact    string    `json:"exact,omitempty"`
}

// Split only at non-roots. A midpoint root gets its own symmetric bracket.
func (s chain) isolate(a, b *rat) []root {
	roots := []root{}
	f := s.seq[0]
	var visit func(*rat, *rat, int, int)
	visit = func(l, r *rat, vl, vr int) {
		if vl == vr {
			return
		}
		mid := new(rat).Add(l, r)
		mid.Quo(mid, integer(2))
		exact := f.sign(mid) == 0
		if vl-vr == 1 {
			w := root{Interval: [2]string{l.RatString(), r.RatString()}}
			if exact {
				w.Exact = mid.RatString()
			}
			roots = append(roots, w)
			return
		}
		if !exact {
			vm := s.variations(mid)
			visit(l, mid, vl, vm)
			visit(mid, r, vm, vr)
			return
		}
		delta := new(rat).Sub(r, mid)
		for {
			delta.Quo(delta, integer(2))
			u, v := new(rat).Sub(mid, delta), new(rat).Add(mid, delta)
			if f.sign(u) == 0 || f.sign(v) == 0 {
				continue
			}
			vu, vv := s.variations(u), s.variations(v)
			if vu-vv != 1 {
				continue
			}
			visit(l, u, vl, vu)
			visit(u, v, vu, vv)
			visit(v, r, vv, vr)
			return
		}
	}
	visit(a, b, s.variations(a), s.variations(b))
	return roots
}
