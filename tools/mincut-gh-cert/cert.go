package main

import (
	"fmt"
	"math/big"
)

type Result struct {
	OK           bool   `json:"ok"`
	Mode         string `json:"mode"`
	Value        string `json:"value,omitempty"`
	Terminals    int    `json:"num_terminals"`
	Pairs        int    `json:"certified_pairs"`
	EmittedPath  string `json:"emitted_path,omitempty"`
	EmittedBytes int    `json:"emitted_bytes,omitempty"`
}

type VerifiedCert struct {
	Spec
	Result Result
	caps   []*big.Rat
	flows  [][]*big.Rat
	labels []*big.Rat
}

func (s Spec) valid(v int) bool { return v >= 0 && v < s.N }
func (s Spec) subset(xs []int) (map[int]bool, error) {
	m := map[int]bool{}
	for _, x := range xs {
		if !s.valid(x) || m[x] {
			return nil, fmt.Errorf("invalid or duplicate vertex %d", x)
		}
		m[x] = true
	}
	return m, nil
}

func Certify(s Spec) (*VerifiedCert, error) {
	if s.Mode != "mincut" && s.Mode != "gomory-hu" {
		return nil, fmt.Errorf("invalid mode")
	}
	c := &VerifiedCert{Spec: s}
	for i, e := range s.Edges {
		a, err := parseRat(e.Cap)
		if !s.valid(e.U) || !s.valid(e.V) || err != nil || a.Sign() < 0 {
			return nil, fmt.Errorf("invalid edge %d", i)
		}
		c.caps = append(c.caps, a)
	}
	if s.Mode == "mincut" {
		c.Terminals = []int{s.S, s.T}
		c.Tree = []Witness{{s.S, s.T, "", s.Flow, s.Cut}}
	}
	k := len(c.Terminals)
	terminals, err := s.subset(c.Terminals)
	if err != nil || k == 0 || k > 65535 || len(c.Tree) != k-1 {
		return nil, fmt.Errorf("invalid terminals or tree size")
	}
	adj := map[int][]int{}
	for _, w := range c.Tree {
		if !terminals[w.U] || !terminals[w.V] || w.U == w.V {
			return nil, fmt.Errorf("invalid endpoints")
		}
		adj[w.U] = append(adj[w.U], w.V)
		adj[w.V] = append(adj[w.V], w.U)
	}
	// Connectivity and k-1 edges imply acyclicity. Each fundamental cut
	// must cross just its own tree edge, including on Steiner instances.
	seen := map[int]bool{}
	queue := []int{c.Terminals[0]}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		if !seen[v] {
			seen[v] = true
			queue = append(queue, adj[v]...)
		}
	}
	if len(seen) != k {
		return nil, fmt.Errorf("disconnected tree")
	}
	c.Result = Result{OK: true, Mode: s.Mode, Terminals: k, Pairs: int(int64(k) * (int64(k) - 1) / 2)}
	for i, w := range c.Tree {
		cut, err := s.subset(w.Cut)
		if err != nil || !cut[w.U] || cut[w.V] || len(w.Flow) != len(c.Edges) {
			return nil, fmt.Errorf("invalid cut or flow length at %d", i)
		}
		for j, e := range c.Tree {
			if j != i && cut[e.U] != cut[e.V] {
				return nil, fmt.Errorf("component mismatch at %d", i)
			}
		}
		net := map[int]*big.Rat{w.U: new(big.Rat)}
		cost := new(big.Rat)
		flow := make([]*big.Rat, len(c.Edges))
		for j, e := range c.Edges {
			f, err := parseRat(w.Flow[j])
			if err != nil || new(big.Rat).Abs(f).Cmp(c.caps[j]) > 0 {
				return nil, fmt.Errorf("invalid flow or capacity bound at witness %d edge %d", i, j)
			}
			flow[j] = f
			if e.U == e.V {
				continue
			}
			if cut[e.U] != cut[e.V] {
				cost.Add(cost, c.caps[j])
			}
			if net[e.U] == nil {
				net[e.U] = new(big.Rat)
			}
			if net[e.V] == nil {
				net[e.V] = new(big.Rat)
			}
			net[e.U].Add(net[e.U], f)
			net[e.V].Sub(net[e.V], f)
		}
		for v, b := range net {
			if v != w.U && v != w.V && b.Sign() != 0 {
				return nil, fmt.Errorf("conservation failure at witness %d", i)
			}
		}
		if net[w.U].Cmp(cost) != 0 {
			return nil, fmt.Errorf("duality gap at %d", i)
		}
		if s.Mode == "mincut" {
			c.Result.Value = cost.RatString()
		} else if l, err := parseRat(w.Label); err != nil || l.Cmp(cost) != 0 {
			return nil, fmt.Errorf("invalid label at %d", i)
		}
		c.labels = append(c.labels, cost)
		c.flows = append(c.flows, flow)
	}
	return c, nil
}
