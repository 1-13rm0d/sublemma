package main

import "fmt"

type merge struct{ u, v, assumption int } // -1 denotes congruence
type edge struct{ parent, assumption, time int }
type closure struct {
	problem
	rep            []int
	classes, uses  [][]int
	lookup         map[pair]int
	pending        []merge
	forest         []edge
	clock, reroots int
}

func closeTerms(p problem) *closure {
	n := len(p.Nodes)
	c := &closure{problem: p, rep: make([]int, n), classes: make([][]int, n), uses: make([][]int, n), lookup: map[pair]int{}, forest: make([]edge, n)}
	for i, a := range p.Assumptions {
		c.pending = append(c.pending, merge{a[0], a[1], i})
	}
	for i, t := range p.Nodes {
		c.rep[i] = i
		c.classes[i] = []int{i}
		c.forest[i].parent = -1
		if t.App != nil {
			for _, child := range t.App {
				c.uses[child] = append(c.uses[child], i)
			}
			c.index(i)
		}
	}
	for len(c.pending) > 0 {
		m := c.pending[0]
		c.pending = c.pending[1:]
		c.join(m)
	}
	return c
}

func (c *closure) signature(i int) pair {
	t := c.Nodes[i].App
	return pair{c.rep[t[0]], c.rep[t[1]]}
}
func (c *closure) index(i int) {
	k := c.signature(i)
	if w, ok := c.lookup[k]; ok {
		if c.rep[w] != c.rep[i] {
			c.pending = append(c.pending, merge{w, i, -1})
		}
	} else {
		c.lookup[k] = i
	}
}

func (c *closure) join(m merge) {
	a, b := c.rep[m.u], c.rep[m.v]
	if a == b {
		return
	}
	// Proof roots are independent of signature representatives. Every
	// reversed path belongs to a tree whose vertex count at least doubles.
	u, v := m.u, m.v
	if len(c.classes[a]) > len(c.classes[b]) {
		u, v = v, u
	}
	c.clock++
	next := edge{v, m.assumption, c.clock}
	for {
		old := c.forest[u]
		c.forest[u] = next
		if old.parent < 0 {
			break
		}
		c.reroots++
		next = edge{u, old.assumption, old.time}
		u = old.parent
	}

	if len(c.classes[a])+len(c.uses[a]) > len(c.classes[b])+len(c.uses[b]) {
		a, b = b, a
	}
	// Remove all obsolete keys before changing either coordinate.
	for _, i := range c.uses[a] {
		delete(c.lookup, c.signature(i))
	}
	for _, i := range c.classes[a] {
		c.rep[i] = b
	}
	for _, i := range c.uses[a] {
		c.index(i)
	}
	c.classes[b] = append(c.classes[b], c.classes[a]...)
	c.uses[b] = append(c.uses[b], c.uses[a]...)
	c.classes[a], c.uses[a] = nil, nil
}

type extractor struct {
	*closure
	memo  map[pair]int
	steps []step
}

func (e *extractor) add(kind string, args ...int) int {
	e.steps = append(e.steps, step{kind: args})
	return len(e.steps) - 1
}

// Walk outwards from both endpoints until the paths meet.
func (c *closure) lca(u, v int) int {
	seen := map[int]bool{}
	for {
		for _, x := range []int{u, v} {
			if x >= 0 {
				if seen[x] {
					return x
				}
				seen[x] = true
			}
		}
		if u >= 0 {
			u = c.forest[u].parent
		}
		if v >= 0 {
			v = c.forest[v].parent
		}
	}
}

func (e *extractor) explain(u, v, before int) int {
	k := pair{u, v}
	if id, ok := e.memo[k]; ok {
		return id
	}
	id := -1
	if u == v {
		id = e.add("Refl", u)
	} else {
		l := e.lca(u, v)
		var down []int
		appendEdge := func(x int, reverse bool) {
			edge := e.forest[x]
			if edge.time >= before {
				panic("non-decreasing congruence dependency")
			}
			a, b := x, edge.parent
			if reverse {
				a, b = b, a
			}
			var p int
			if edge.assumption >= 0 {
				p = e.add("Assump", edge.assumption)
				if e.Assumptions[edge.assumption][0] != a {
					p = e.add("Symm", p)
				}
			} else {
				f, g := e.Nodes[a].App, e.Nodes[b].App
				pf := e.explain(f[0], g[0], edge.time)
				px := e.explain(f[1], g[1], edge.time)
				p = e.add("Cong", a, b, pf, px)
			}
			if id < 0 {
				id = p
			} else {
				id = e.add("Trans", id, p)
			}
		}
		for x := u; x != l; x = e.forest[x].parent {
			appendEdge(x, false)
		}
		for x := v; x != l; x = e.forest[x].parent {
			down = append(down, x)
		}
		for i := len(down) - 1; i >= 0; i-- {
			appendEdge(down[i], true)
		}
	}
	e.memo[k] = id
	return id
}

func (c *closure) prove(goal pair) (certificate, error) {
	u, v := goal[0], goal[1]
	if c.rep[u] != c.rep[v] {
		return certificate{}, fmt.Errorf("goal is not entailed")
	}
	e := extractor{closure: c, memo: map[pair]int{}}
	root := e.explain(u, v, c.clock+1)
	p := c.problem
	p.Goal = goal
	return certificate{p, e.steps, root}, nil
}
