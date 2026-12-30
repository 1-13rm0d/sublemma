package main

import (
	"math"
	"math/bits"
	"slices"
)

type RadixNode struct {
	edge, payload []string
	children      *avl
}

type avl struct {
	child        *RadixNode
	left, right  *avl
	height, size int
}

type allocations struct {
	Radix      int   `json:"radix_allocs"`
	AVL        int   `json:"avl_allocs"`
	Steps      int   `json:"avl_steps"`
	Shared     int   `json:"shared_children"`
	RadixBound int   `json:"radix_alloc_bound"`
	AVLBound   int64 `json:"avl_alloc_bound"`
	StepBound  int64 `json:"avl_step_bound"`
}

func (a *avl) heightSize() (int, int) {
	if a == nil {
		return 0, 0
	}
	return a.height, a.size
}

func (m *allocations) node(c *RadixNode, l, r *avl) *avl {
	m.AVL++
	lh, ls := l.heightSize()
	rh, rs := r.heightSize()
	return &avl{c, l, r, 1 + max(lh, rh), 1 + ls + rs}
}

func (a *avl) balance() int {
	l, _ := a.left.heightSize()
	r, _ := a.right.heightSize()
	return l - r
}

func (m *allocations) rotateRight(a *avl) *avl {
	b := a.left
	return m.node(b.child, b.left, m.node(a.child, b.right, a.right))
}
func (m *allocations) rotateLeft(a *avl) *avl {
	b := a.right
	return m.node(b.child, m.node(a.child, a.left, b.left), b.right)
}

func (m *allocations) put(a *avl, c *RadixNode) *avl {
	if a == nil {
		return m.node(c, nil, nil)
	}
	m.Steps++
	k, key := c.edge[0], a.child.edge[0]
	if k == key {
		return m.node(c, a.left, a.right)
	}
	if k < key {
		a = m.node(a.child, m.put(a.left, c), a.right)
	} else {
		a = m.node(a.child, a.left, m.put(a.right, c))
	}
	switch a.balance() {
	case 2:
		if a.left.balance() < 0 {
			a = m.node(a.child, m.rotateLeft(a.left), a.right)
		}
		return m.rotateRight(a)
	case -2:
		if a.right.balance() > 0 {
			a = m.node(a.child, a.left, m.rotateRight(a.right))
		}
		return m.rotateLeft(a)
	}
	return a
}

func (a *avl) get(key string, steps *int) *RadixNode {
	for a != nil {
		*steps++
		k := a.child.edge[0]
		if key == k {
			return a.child
		}
		if key < k {
			a = a.left
		} else {
			a = a.right
		}
	}
	return nil
}

func (a *avl) each(visit func(*RadixNode)) {
	if a == nil {
		return
	}
	a.left.each(visit)
	visit(a.child)
	a.right.each(visit)
}

// Insert assumes a validated, prefix-free sequence and a fresh branch-local ID.
func Insert(root *RadixNode, seq []string, id string, sigma int) (*RadixNode, allocations) {
	if sigma < 1 || sigma == math.MaxInt {
		panic("invalid alphabet size")
	}
	factor := (int64(len(seq)) + 2) * int64(bits.Len(uint(sigma+1)))
	m := allocations{RadixBound: len(seq) + 3, AVLBound: 6 * factor, StepBound: 4 * factor}
	next := m.insert(root, slices.Clone(seq), id)
	return next, m
}

func (m *allocations) insert(n *RadixNode, s []string, id string) *RadixNode {
	m.Radix++
	copyNode := *n
	_, size := n.children.heightSize()
	m.Shared += size
	if len(s) == 0 {
		copyNode.payload = append(slices.Clip(n.payload), id)
		return &copyNode
	}
	old := n.children.get(s[0], &m.Steps)
	var child *RadixNode
	if old == nil {
		m.Radix++
		child = &RadixNode{edge: s, payload: []string{id}}
	} else {
		m.Shared--
		i := 1
		for i < len(old.edge) && old.edge[i] == s[i] {
			i++
		}
		if i == len(old.edge) {
			child = m.insert(old, s[i:], id)
		} else {
			// The prefix code guarantees two nonempty suffixes.
			m.Radix += 3
			suffix := *old
			suffix.edge = old.edge[i:]
			_, count := old.children.heightSize()
			m.Shared += count
			children := m.put(nil, &suffix)
			leaf := &RadixNode{edge: s[i:], payload: []string{id}}
			child = &RadixNode{edge: s[:i], children: m.put(children, leaf)}
		}
	}
	copyNode.children = m.put(n.children, child)
	return &copyNode
}

type entry struct {
	ID  string   `json:"term_id"`
	Seq []string `json:"flattened_seq"`
}

func Enumerate(root *RadixNode) []entry {
	entries := []entry{}
	var path []string
	var walk func(*RadixNode)
	walk = func(n *RadixNode) {
		start := len(path)
		path = append(path, n.edge...)
		ids := slices.Clone(n.payload)
		slices.Sort(ids)
		for _, id := range ids {
			entries = append(entries, entry{id, slices.Clone(path)})
		}
		n.children.each(walk)
		path = path[:start]
	}
	walk(root)
	return entries
}

type traversal struct {
	Positions int `json:"visited_positions"`
	Nodes     int `json:"visited_nodes"`
	Lookups   int `json:"avl_lookups"`
}

// Each edge has a unique incoming state. A query wildcard consumes the
// entire stored subterm, including a stored wildcard, on a single path.
func Retrieve(root *RadixNode, q []string, alphabet map[string]int, mode string) ([]string, traversal) {
	skip := make([]int, len(q))
	for i := len(q) - 1; i >= 0; i-- {
		end := i + 1
		for range alphabet[q[i]] {
			end = skip[end]
		}
		skip[i] = end
	}
	ids := []string{}
	var m traversal
	var walk func(*RadixNode, int, int)
	walk = func(n *RadixNode, pos, slots int) {
		m.Nodes++
		for _, k := range n.edge {
			m.Positions++
			switch {
			case slots > 0:
				slots += alphabet[k] - 1
			case pos == len(q):
				return
			case mode == "unify" && q[pos] == "*":
				slots = alphabet[k]
				pos++
			case mode != "exact" && k == "*":
				pos = skip[pos]
			case k == q[pos]:
				pos++
			default:
				return
			}
		}
		if slots > 0 || (pos < len(q) && mode == "unify" && q[pos] == "*") {
			n.children.each(func(c *RadixNode) { walk(c, pos, slots) })
		} else if pos == len(q) {
			ids = append(ids, n.payload...)
		} else {
			lookup := func(k string) {
				m.Lookups++
				var steps int
				if c := n.children.get(k, &steps); c != nil {
					walk(c, pos, 0)
				}
			}
			lookup(q[pos])
			if mode != "exact" && q[pos] != "*" {
				lookup("*")
			}
		}
	}
	walk(root, 0, 0)
	slices.Sort(ids)
	return ids, m
}
