package main

type vector []scalar
type edge struct {
	variable int
	parent   vector
}
type pivot struct {
	index int
	u, h  vector
}

// Enumerate the source staircase. An infinite staircase also crosses maxDim.
func (r *ring) matrices(g []poly) ([]mon, [][]vector) {
	basis := []mon{}
	seen := map[mon]bool{}
	todo := []mon{{}}
	for len(todo) > 0 {
		a := todo[0]
		todo = todo[1:]
		if seen[a] || !r.standard(a, g) {
			continue
		}
		require(len(basis) < maxDim, "positive-dimensional ideal or dimension limit")
		seen[a] = true
		basis = append(basis, a)
		for i := range r.n {
			todo = append(todo, product(a, axis(i)))
		}
	}
	d := len(basis)
	mat := make([][]vector, r.n)
	for i := range mat {
		mat[i] = make([]vector, d)
		for j, a := range basis {
			_, rem := r.divide(poly{product(a, axis(i)): r.one()}, g, nil)
			col := make(vector, d)
			for k, b := range basis {
				col[k] = rem[b]
			}
			mat[i][j] = col
		}
	}
	return basis, mat
}

// Matrices store columns. Only dense conversion arithmetic counts toward ops.
func (r *ring) convert(g []poly, lex bool) (rules []poly, standard []mon, ops int) {
	source, mat := r.matrices(g)
	d := len(source)
	r.lex = lex
	if d == 0 {
		return []poly{r.unit()}, []mon{}, 0
	}
	if r.n == 0 {
		return []poly{}, source, 0
	}
	pending := map[mon]edge{{}: {}}
	var rows []pivot
	for len(pending) > 0 {
		var a mon
		first := true
		for b := range pending {
			if first || r.cmp(b, a) < 0 {
				first = false
				a = b
			}
		}
		e := pending[a]
		delete(pending, a)
		if !r.standard(a, rules) {
			continue
		}
		v := make(vector, d)
		if e.parent == nil {
			v[0] = r.one()
		} else {
			for j, col := range mat[e.variable] {
				for k, x := range col {
					v[k] = v[k].add(x.mul(e.parent[j]))
				}
			}
			ops += 2 * d * d
		}
		// Preserve w = v + sum c[j] [standard[j]] throughout elimination.
		w, c := append(vector{}, v...), make(vector, d)
		for _, row := range rows {
			t := w[row.index].neg()
			for j := range d {
				w[j] = w[j].add(t.mul(row.u[j]))
				c[j] = c[j].add(t.mul(row.h[j]))
			}
			ops += 4 * d
		}
		k := 0
		for k < d && w[k] == (scalar{}) {
			k++
		}
		if k == d {
			p := poly{a: r.one()}
			for j, b := range standard {
				p.accumulate(b, c[j])
			}
			rules = append(rules, p)
			continue
		}
		require(len(rows) < d, "rank overflow")
		c[len(rows)] = r.one()
		scale := w[k]
		for j := range d {
			w[j] = w[j].div(scale)
			c[j] = c[j].div(scale)
		}
		ops += 2 * d
		rows = append(rows, pivot{k, w, c})
		standard = append(standard, a)
		for i := range r.n {
			b := product(a, axis(i))
			if _, ok := pending[b]; !ok {
				pending[b] = edge{i, v}
			}
		}
	}
	require(len(rows) == d && ops <= 8*r.n*d*d*d, "conversion invariant")
	return
}
