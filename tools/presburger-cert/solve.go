package main

import (
	"fmt"
	"math/big"
)

type search struct {
	nodes, cells int
	model        []string
}

func solve(p spec) (certificate, error) {
	t := certificate{Spec: p}
	s, err := compile(p)
	if err != nil {
		return t, err
	}
	w := search{nodes: maxNodes, cells: 20000000}
	proof, err := w.visit(s, 1, false)
	if err != nil {
		return t, err
	}
	if w.model != nil {
		t.Status = "SAT"
		t.Model = w.model
	} else {
		t.Status = "UNSAT"
		t.Refutation = proof
	}
	return t, nil
}

// Each recursive call either installs a model, returns a refutation,
// or aborts the entire search on resource exhaustion.
func (w *search) visit(s system, depth int, boxed bool) (*node, error) {
	if depth > maxDepth || w.nodes <= 0 {
		return nil, fmt.Errorf("search depth or node limit exceeded")
	}
	w.nodes--
	for i, r := range s.rows {
		if impossible(r) {
			for j := max(i+1, s.checkedRows); j < len(s.rows); j++ {
				if opposite(r, s.rows[j]) {
					return &node{Kind: "gcd", Rows: []int{i, j}}, nil
				}
			}
		}
	}
	if !boxed {
		if p := s.combinedGCD(); p != nil {
			return p, nil
		}
	}
	s.checkedRows = len(s.rows)
	if i := s.pending(); i >= 0 {
		s.resolved[i] = true
		c := s.atoms[i]
		if c.kind == "ne" {
			return w.binary(s, depth, boxed, &node{Kind: "diseq_split", Index: &i}, c.strict(), c.neg().strict())
		}
		p := &node{Kind: "not_divides_split", Index: &i, Children: []*node{}}
		for rem := 1; int64(rem) < c.mod.Int64(); rem++ {
			t := s
			t.quotient(c, rem)
			q, err := w.visit(t, depth+1, boxed)
			if err != nil || w.model != nil {
				return nil, err
			}
			p.Children = append(p.Children, q)
		}
		return p, nil
	}
	x, proof, err := w.relax(s)
	if err != nil || proof != nil {
		return proof, err
	}
	for j, v := range x {
		if v.IsInt() {
			continue
		}
		if !boxed {
			_, b, err := s.bounds()
			if err != nil {
				return nil, err
			}
			s.box(b)
			child, err := w.visit(s, depth+1, true)
			if err != nil || w.model != nil {
				return nil, err
			}
			return &node{Kind: "box", Bound: b.String(), Child: child}, nil
		}
		k := new(big.Int).Div(v.Num(), v.Denom())
		r := row{unit(s.n, j), k}
		p := &node{Kind: "split", Bound: k.String(), Coeffs: make([]string, s.n)}
		for i, a := range r.a {
			p.Coeffs[i] = a.String()
		}
		return w.binary(s, depth, boxed, p, r, r.neg().strict())
	}
	w.model = make([]string, s.original)
	for j := range w.model {
		w.model[j] = x[j].Num().String()
	}
	return nil, nil
}

func (w *search) binary(s system, depth int, boxed bool, p *node, left, right row) (*node, error) {
	t := s
	t.rows = append(t.rows, left)
	var err error
	p.Left, err = w.visit(t, depth+1, boxed)
	if err != nil || w.model != nil {
		return nil, err
	}
	s.rows = append(s.rows, right)
	p.Right, err = w.visit(s, depth+1, boxed)
	if err != nil || w.model != nil {
		return nil, err
	}
	return p, nil
}

// Eliminate a common coordinate between two equations. This catches
// incompatible residue classes without walking down an unbounded strip.
func (s system) combinedGCD() *node {
	for h, i := range s.equalities {
		if i < s.checkedRows {
			continue
		}
		for _, j := range s.equalities[:h] {
			r, t := s.rows[i], s.rows[j]
			for k := range s.original {
				if r.a[k].Sign() == 0 || t.a[k].Sign() == 0 {
					continue
				}
				u, v := t.a[k], new(big.Int).Neg(r.a[k])
				if impossible(combine(r, t, u, v)) {
					return &node{Kind: "gcd", Rows: []int{i, i + 1, j, j + 1}, Weights: []string{u.String(), v.String()}}
				}
				break
			}
		}
	}
	return nil
}
