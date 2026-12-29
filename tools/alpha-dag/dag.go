package main

import (
	"cmp"
	"errors"
	"hash/maphash"
	"slices"
)

const maxNodes = 100000

type Tag string

const (
	TagBound   Tag = "bound"
	TagFree    Tag = "free"
	TagConst   Tag = "const"
	TagApp     Tag = "app"
	TagLam     Tag = "lam"
	TagPi      Tag = "pi"
	TagLet     Tag = "let"
	TagMissing Tag = "missing"
)

type NodeKey struct {
	Tag                    Tag
	BinderInfo, Aux        uint32
	Child0, Child1, Child2 uint32
}

func (k NodeKey) children() []uint32 {
	switch k.Tag {
	case TagApp, TagLam, TagPi:
		return []uint32{k.Child0, k.Child1}
	case TagLet:
		return []uint32{k.Child0, k.Child1, k.Child2}
	}
	return nil
}

type graph struct {
	Nodes   []NodeKey
	Roots   []uint32
	Symbols []string
}
type Mode string

const (
	ModeSort    Mode = "sort"
	ModeHash    Mode = "hash"
	ModeCollide Mode = "collide"
)

// Every conversion of a slice index below is bounded by maxNodes.
func (g graph) strata() ([][]int, error) {
	n := len(g.Nodes)
	if n == 0 || n > maxNodes || len(g.Roots) == 0 || len(g.Roots) > maxNodes {
		return nil, errors.New("invalid node or root count")
	}
	parents := make([][]int, n)
	pending := make([]int, n)
	var leaves []int
	for i, k := range g.Nodes {
		children := k.children()
		pending[i] = len(children)
		if len(children) == 0 {
			leaves = append(leaves, i)
		}
		for _, c := range children {
			if c >= uint32(n) {
				return nil, errors.New("child out of bounds")
			}
			parents[c] = append(parents[c], i)
		}
	}
	seen := make([]bool, n)
	stack := slices.Clone(g.Roots)
	count := 0
	for len(stack) > 0 {
		id := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if id >= uint32(n) {
			return nil, errors.New("root out of bounds")
		}
		if seen[id] {
			continue
		}
		seen[id] = true
		count++
		stack = append(stack, g.Nodes[id].children()...)
	}
	if count != n {
		return nil, errors.New("unreachable nodes")
	}
	// A parent becomes ready one round after its tallest child.
	var levels [][]int
	for len(leaves) > 0 {
		levels = append(levels, leaves)
		var next []int
		for _, i := range leaves {
			count--
			for _, p := range parents[i] {
				pending[p]--
				if pending[p] == 0 {
					next = append(next, p)
				}
			}
		}
		leaves = next
	}
	if count != 0 {
		return nil, errors.New("cycle")
	}
	return levels, nil
}

type arena struct {
	graph
	mode         Mode
	seed         maphash.Seed
	heads, links []int // one-based links, zero ends a chain
}

func (a *arena) intern(k NodeKey) uint32 {
	if a.mode == ModeSort {
		if n := len(a.Nodes); n > 0 && a.Nodes[n-1] == k {
			return uint32(n - 1)
		}
	} else {
		var bucket uint64
		if a.mode == ModeHash {
			bucket = maphash.Comparable(a.seed, k) % uint64(len(a.heads))
		}
		for j := a.heads[bucket]; j != 0; j = a.links[j-1] {
			if a.Nodes[j-1] == k {
				return uint32(j - 1)
			}
		}
		a.links = append(a.links, a.heads[bucket])
		a.heads[bucket] = len(a.links)
	}
	a.Nodes = append(a.Nodes, k)
	return uint32(len(a.Nodes) - 1)
}

func (g graph) compare(a, b NodeKey) int {
	if c := cmp.Compare(a.Tag, b.Tag); c != 0 {
		return c
	}
	if a.Tag == TagConst || a.Tag == TagFree {
		return cmp.Compare(g.Symbols[a.Aux], g.Symbols[b.Aux])
	}
	return cmp.Or(cmp.Compare(a.BinderInfo, b.BinderInfo), cmp.Compare(a.Aux, b.Aux), cmp.Compare(a.Child0, b.Child0), cmp.Compare(a.Child1, b.Child1), cmp.Compare(a.Child2, b.Child2))
}

func (g graph) quotient(mode Mode) (graph, error) {
	levels, err := g.strata()
	if err != nil {
		return graph{}, err
	}
	a := arena{mode: mode}
	a.Symbols = g.Symbols
	if mode != ModeSort {
		a.heads = make([]int, len(g.Nodes))
		a.seed = maphash.MakeSeed()
	}
	ids := make([]uint32, len(g.Nodes))
	keys := slices.Clone(g.Nodes)
	for _, level := range levels {
		for _, i := range level {
			k := &keys[i]
			switch len(k.children()) {
			case 3:
				k.Child2 = ids[k.Child2]
				fallthrough
			case 2:
				k.Child0, k.Child1 = ids[k.Child0], ids[k.Child1]
			}
		}
		if mode == ModeSort {
			slices.SortFunc(level, func(i, j int) int { return g.compare(keys[i], keys[j]) })
		}
		for _, i := range level {
			ids[i] = a.intern(keys[i])
		}
	}
	for _, r := range g.Roots {
		a.Roots = append(a.Roots, ids[r])
	}
	return a.graph, nil
}
