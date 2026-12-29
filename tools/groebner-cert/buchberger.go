package main

type peaks struct{ degree, terms, pairs int }

func (s *peaks) observe(p poly) {
	if s == nil {
		return
	}
	s.terms = max(s.terms, len(p))
	for a := range p {
		s.degree = max(s.degree, degree(a))
	}
}

func (r *ring) divide(p poly, g []poly, s *peaks) ([]poly, poly) {
	q, rem := make([]poly, len(g)), poly{}
next:
	for len(p) > 0 {
		s.observe(p)
		a := r.lm(p)
		for i, h := range g {
			if len(h) == 0 {
				continue
			}
			b := r.lm(h)
			if m, ok := factor(a, b); ok {
				t := poly{m: p[a].div(h[b])}
				q[i] = r.add(q[i], t)
				p = r.sub(p, r.mul(t, h))
				continue next
			}
		}
		rem.accumulate(a, p[a])
		p = r.sub(p, poly{a: p[a]})
	}
	s.observe(rem)
	return q, rem
}

func (r *ring) pair(g []poly, i, j int) ([]poly, mon) {
	a, b := r.lm(g[i]), r.lm(g[j])
	var l mon
	for k := range l {
		l[k] = max(a[k], b[k])
	}
	require(degree(l) <= maxDegree, "lcm degree limit")
	x, _ := factor(l, a)
	y, _ := factor(l, b)
	v := make([]poly, len(g))
	v[i] = poly{x: r.one().div(g[i][a])}
	v[j] = poly{y: r.one().neg().div(g[j][b])}
	return v, l
}

func (r *ring) lift(v []poly, c [][]poly, width int) []poly {
	out := make([]poly, width)
	for i, t := range v {
		if len(t) > 0 {
			for j, p := range c[i] {
				out[j] = r.add(out[j], r.mul(t, p))
			}
		}
	}
	return out
}

// Insertion order gives FIFO pairs (j increasing, then i increasing).
// Every row of C expresses the corresponding monic generator in F.
func (r *ring) buch(f []poly) (g []poly, c [][]poly, s peaks) {
	insert := func(p poly, row []poly) {
		require(len(g) < maxRows && len(g)*(len(g)+1)/2 <= maxPairs, "basis or pair limit")
		s.observe(p)
		scale := poly{{}: r.one().div(p[r.lm(p)])}
		g = append(g, r.mul(scale, p))
		for j, h := range row {
			row[j] = r.mul(scale, h)
		}
		c = append(c, row)
	}
	for i, p := range f {
		if len(p) > 0 {
			row := make([]poly, len(f))
			row[i] = r.unit()
			insert(p, row)
		}
	}
	for j := 1; j < len(g); j++ {
		for i := 0; i < j; i++ {
			s.pairs++
			v, _ := r.pair(g, i, j)
			q, rem := r.divide(r.dot(v, g), g, &s)
			if len(rem) > 0 {
				for k := range v {
					v[k] = r.sub(v[k], q[k])
				}
				insert(rem, r.lift(v, c, len(f)))
			}
		}
	}
	return
}
