package main

func (r *ring) prove(f []poly, target poly) object {
	g, c, _ := r.buch(f)
	q, rem := r.divide(target, g, nil)
	if len(rem) == 0 {
		return object{"kind": "member", "h": r.encodeRow(r.lift(q, c, len(f)))}
	}
	rows := func(m [][]poly) []any {
		a := make([]any, len(m))
		for i, row := range m {
			a[i] = r.encodeRow(row)
		}
		return a
	}
	represent := func(p poly) []poly {
		v, res := r.divide(p, g, nil)
		require(len(res) == 0, "incomplete basis")
		return v
	}
	b := make([][]poly, len(f))
	for i, p := range f {
		b[i] = represent(p)
	}
	var pairs [][]poly
	for i := range g {
		for j := i + 1; j < len(g); j++ {
			v, _ := r.pair(g, i, j)
			pairs = append(pairs, represent(r.dot(v, g)))
		}
	}
	return object{"kind": "nonmember", "G": r.encodeRow(g), "C": rows(c), "B": rows(b), "pairs": rows(pairs), "q": r.encodeRow(q), "r": r.encode(rem)}
}

// Replay only supplied identities. No division or completion occurs here.
func (r *ring) verify(f []poly, target poly, p object) {
	switch p["kind"] {
	case "member":
		keys(p, "kind", "h")
	case "sat", "unsat":
		generators := r.boolean(p["cnf"])
		require(len(f) == len(generators) && r.equal(target, r.unit()), "invalid Boolean statement")
		for i, h := range generators {
			require(r.equal(h, f[i]), "CNF binding")
		}
		if p["kind"] == "sat" {
			keys(p, "kind", "cnf", "point")
			point := array(p["point"], r.n)
			require(len(point) == r.n, "point width")
			mask := 0
			for i, x := range point {
				mask |= unsigned(x, 1) << i
			}
			for _, h := range f {
				require(!r.evaluate(h, mask), "unsatisfied clause")
			}
			return
		}
		keys(p, "kind", "cnf", "h")
	case "nonmember":
		keys(p, "kind", "G", "C", "B", "pairs", "q", "r")
		g := r.list(p["G"])
		for _, h := range g {
			require(len(h) > 0, "zero basis entry")
		}
		check := func(raw any, left, right []poly) {
			rows := array(raw, maxRows)
			require(len(rows) == len(left), "matrix height")
			for i, row := range rows {
				require(r.equal(left[i], r.dot(r.list(row), right)), "matrix identity")
			}
		}
		check(p["C"], g, f)
		check(p["B"], f, g)
		pairs := array(p["pairs"], maxPairs)
		require(len(pairs) == len(g)*(len(g)-1)/2, "pair count")
		for i := range g {
			for j := i + 1; j < len(g); j++ {
				v, l := r.pair(g, i, j)
				a := r.list(pairs[0])
				pairs = pairs[1:]
				require(len(a) == len(g), "pair width")
				for k, h := range a {
					if len(h) > 0 {
						require(r.cmp(product(r.lm(h), r.lm(g[k])), l) < 0, "strict pair bound")
					}
				}
				require(r.equal(r.dot(v, g), r.dot(a, g)), "pair identity")
			}
		}
		rem := r.parse(p["r"])
		require(len(rem) > 0 && r.equal(target, r.add(r.dot(r.list(p["q"]), g), rem)), "remainder identity")
		for a := range rem {
			require(r.standard(a, g), "unreduced remainder")
		}
		return
	default:
		panic(failure("invalid proof kind"))
	}
	require(r.equal(target, r.dot(r.list(p["h"]), f)), "cofactor identity")
}

func (r *ring) boolean(raw any) []poly {
	require(r.binary, "CNF requires F2")
	var f []poly
	for _, clause := range array(raw, maxRows-r.n) {
		p := r.unit()
		for _, lit := range array(clause, maxDegree) {
			o, _ := lit.(object)
			keys(o, "index", "positive")
			i := unsigned(o["index"], maxVars)
			require(i < r.n, "literal index")
			positive, ok := o["positive"].(bool)
			require(ok, "literal polarity")
			x := poly{axis(i): r.one()}
			if positive {
				x = r.add(x, r.unit())
			}
			p = r.mul(p, x)
		}
		f = append(f, p)
	}
	for i := range r.n {
		a := axis(i)
		f = append(f, poly{a: r.one(), product(a, a): r.one()})
	}
	return f
}

func (r *ring) evaluate(p poly, mask int) bool {
	r.charge(len(p) + 1)
	value := false
term:
	for a := range p {
		for i, e := range a {
			if e > 0 && mask&(1<<i) == 0 {
				continue term
			}
		}
		value = !value
	}
	return value
}

// Assign each point to its first violated clause, then lift from the cube
// to the ordinary polynomial ring by division by the field equations.
func (r *ring) decide(f []poly, cnf any) object {
	m := len(f) - r.n
	h := make([]poly, m)
	for mask := 0; mask < 1<<r.n; mask++ {
		j := 0
		for j < m && !r.evaluate(f[j], mask) {
			j++
		}
		if j == m {
			point := make([]int, r.n)
			for i := range point {
				point[i] = (mask >> i) & 1
			}
			return object{"kind": "sat", "cnf": cnf, "point": point}
		}
		indicator := r.unit()
		for i := range r.n {
			x := poly{axis(i): r.one()}
			if mask&(1<<i) == 0 {
				x = r.add(x, r.unit())
			}
			indicator = r.mul(indicator, x)
		}
		h[j] = r.add(h[j], indicator)
	}
	s, rem := r.divide(r.sub(r.unit(), r.dot(h, f[:m])), f[m:], nil)
	require(len(rem) == 0, "field correction failed")
	return object{"kind": "unsat", "cnf": cnf, "h": r.encodeRow(append(h, s...))}
}
