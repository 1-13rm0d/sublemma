package main

import (
	"encoding/binary"
	"fmt"
	"sort"
)

type signature struct {
	head
	reps string
}
type witness struct {
	node  int
	slots []int
}

func inverse(perm []int) []int {
	if perm == nil {
		return nil
	}
	inv := make([]int, len(perm))
	for i, j := range perm {
		inv[j] = i
	}
	return inv
}

type merge struct {
	u, v, assumption int
	perm             []int
} // -1 denotes congruence
type edge struct {
	parent, assumption, time int
	perm                     []int
}
type closure struct {
	problem
	rep            []int
	classes, uses  [][]int
	lookup         map[signature]witness
	pending        []merge
	forest         []edge
	clock, reroots int
}

func closeTerms(p problem) *closure {
	n := len(p.Nodes)
	c := &closure{problem: p, rep: make([]int, n), classes: make([][]int, n), uses: make([][]int, n), lookup: map[signature]witness{}, forest: make([]edge, n)}
	for i, a := range p.Assumptions {
		c.pending = append(c.pending, merge{a[0], a[1], i, nil})
	}
	for i, t := range p.Nodes {
		c.rep[i] = i
		c.classes[i] = []int{i}
		c.forest[i].parent = -1
		if _, children := t.term(); children != nil {
			for _, child := range children {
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

// Stable sorting breaks ties by original slot. Only the self-delimiting
// sequence of representatives contributes to the key.
func (c *closure) signature(i int) (signature, []int) {
	h, x := c.Nodes[i].term()
	var slots []int
	var key []byte
	if h.rule == "Cong" {
		for _, child := range x {
			key = binary.AppendUvarint(key, uint64(c.rep[child]))
		}
	} else {
		slots = make([]int, len(x))
		for j := range slots {
			slots[j] = j
		}
		sort.SliceStable(slots, func(a, b int) bool { return c.rep[x[slots[a]]] < c.rep[x[slots[b]]] })
		for _, j := range slots {
			key = binary.AppendUvarint(key, uint64(c.rep[x[j]]))
		}
	}
	return signature{h, string(key)}, slots
}

func (c *closure) index(i int) {
	k, slots := c.signature(i)
	if w, ok := c.lookup[k]; ok {
		if c.rep[w.node] != c.rep[i] {
			var perm []int
			if slots != nil {
				perm = make([]int, len(slots))
				for j, h := range w.slots {
					perm[h] = slots[j]
				}
			}
			c.pending = append(c.pending, merge{w.node, i, -1, perm})
		}
	} else {
		c.lookup[k] = witness{i, slots}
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
		m.perm = inverse(m.perm)
	}
	c.clock++
	next := edge{v, m.assumption, c.clock, m.perm}
	for {
		old := c.forest[u]
		c.forest[u] = next
		if old.parent < 0 {
			break
		}
		c.reroots++
		next = edge{u, old.assumption, old.time, inverse(old.perm)}
		u = old.parent
	}

	if len(c.classes[a])+len(c.uses[a]) > len(c.classes[b])+len(c.uses[b]) {
		a, b = b, a
	}
	// Count all occurrences for movement, but reindex each affected
	// parent once, in use-list order, even after child classes coalesce.
	seen := make(map[int]bool)
	var affected []int
	for _, i := range c.uses[a] {
		if seen[i] {
			continue
		}
		seen[i] = true
		affected = append(affected, i)
		k, _ := c.signature(i)
		delete(c.lookup, k)
	}
	for _, i := range c.classes[a] {
		c.rep[i] = b
	}
	for _, i := range affected {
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
				edge.perm = inverse(edge.perm)
			}
			var p int
			if edge.assumption >= 0 {
				p = e.add("Assump", edge.assumption)
				if e.Assumptions[edge.assumption][0] != a {
					p = e.add("Symm", p)
				}
			} else {
				h, x := e.Nodes[a].term()
				_, y := e.Nodes[b].term()
				args := append([]int{a, b}, edge.perm...)
				for j, child := range x {
					target := j
					if edge.perm != nil {
						target = edge.perm[j]
					}
					args = append(args, e.explain(child, y[target], edge.time))
				}
				p = e.add(h.rule, args...)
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
