package main

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"
)

type certificate struct {
	Spec       spec     `json:"spec"`
	Status     string   `json:"status"`
	Model      []string `json:"model,omitempty"`
	Refutation *node    `json:"refutation,omitempty"`
}
type node struct {
	Kind        string   `json:"kind"`
	Multipliers []string `json:"multipliers,omitempty"`
	Rows        []int    `json:"rows,omitempty"`
	Weights     []string `json:"weights,omitempty"`
	Coeffs      []string `json:"coeffs,omitempty"`
	Bound       string   `json:"bound,omitempty"`
	Index       *int     `json:"constraint_index,omitempty"`
	Left        *node    `json:"left,omitempty"`
	Right       *node    `json:"right,omitempty"`
	Children    []*node  `json:"children,omitzero"`
	Child       *node    `json:"child,omitempty"`
}

func check(t certificate) error {
	s, err := compile(t.Spec)
	if err != nil {
		return err
	}
	switch t.Status {
	case "SAT":
		if t.Refutation != nil {
			return fmt.Errorf("unexpected refutation")
		}
		x, err := vector(t.Model, t.Spec.NumVars, proofBits)
		if err != nil {
			return err
		}
		for i, c := range s.atoms {
			v := new(big.Int)
			for j, a := range c.a {
				v.Add(v, new(big.Int).Mul(a, x[j]))
			}
			cmp := v.Cmp(c.b)
			var ok bool
			switch c.kind {
			case "le":
				ok = cmp <= 0
			case "eq":
				ok = cmp == 0
			case "ne":
				ok = cmp != 0
			case "divides", "not_divides":
				ok = (v.Add(v, c.b).Mod(v, c.mod).Sign() == 0) == (c.kind == "divides")
			}
			if !ok {
				return fmt.Errorf("model violates constraint %d", i)
			}
		}
		return nil
	case "UNSAT":
		if t.Model != nil {
			return fmt.Errorf("unexpected model")
		}
		budget := maxNodes
		return verify(s, t.Refutation, 1, &budget)
	}
	return fmt.Errorf("invalid status")
}

// An equality is witnessed by two opposite active inequalities. This
// also covers equalities formed by a branch and an earlier inequality.
func opposite(r, t row) bool {
	if new(big.Int).Add(r.b, t.b).Sign() != 0 {
		return false
	}
	for i := range max(len(r.a), len(t.a)) {
		var z big.Int
		if i < len(r.a) {
			z.Set(r.a[i])
		}
		if i < len(t.a) {
			z.Add(&z, t.a[i])
		}
		if z.Sign() != 0 {
			return false
		}
	}
	return true
}
func impossible(r row) bool {
	g := new(big.Int)
	for _, a := range r.a {
		g.GCD(nil, nil, g, a)
	}
	if g.Sign() == 0 {
		return r.b.Sign() != 0
	}
	return new(big.Int).Mod(r.b, g).Sign() != 0
}

func rational(v string) (*big.Rat, error) {
	p, q, frac := strings.Cut(v, "/")
	a, err := integer(p, proofBits)
	if err != nil || a.Sign() < 0 {
		return nil, fmt.Errorf("invalid multiplier numerator")
	}
	if !frac {
		return new(big.Rat).SetInt(a), nil
	}
	b, err := integer(q, proofBits)
	if err != nil || b.Sign() <= 0 {
		return nil, fmt.Errorf("invalid multiplier denominator")
	}
	r := new(big.Rat).SetFrac(a, b)
	if r.RatString() != v {
		return nil, fmt.Errorf("noncanonical multiplier")
	}
	return r, nil
}
func farkas(s system, v []string) error {
	if len(v) != len(s.rows) {
		return fmt.Errorf("wrong multiplier count")
	}
	sums := make([]big.Rat, s.n+1)
	for i, r := range s.rows {
		if v[i] == "0" {
			continue
		}
		k, err := rational(v[i])
		if err != nil {
			return err
		}
		add := func(j int, a *big.Int) error {
			if a.Sign() == 0 {
				return nil
			}
			z := new(big.Rat).SetInt(a)
			sums[j].Add(&sums[j], z.Mul(z, k))
			if tooLarge(&sums[j]) {
				return fmt.Errorf("Farkas sum exceeds bit limit")
			}
			return nil
		}
		for j, a := range r.a {
			if err := add(j, a); err != nil {
				return err
			}
		}
		if err := add(s.n, r.b); err != nil {
			return err
		}
	}
	for j := range s.n {
		if sums[j].Sign() != 0 {
			return fmt.Errorf("nonzero Farkas column")
		}
	}
	if sums[s.n].Sign() >= 0 {
		return fmt.Errorf("nonnegative Farkas RHS")
	}
	return nil
}
func tooLarge(v *big.Rat) bool { return v.Num().BitLen() > proofBits || v.Denom().BitLen() > proofBits }

func verify(s system, p *node, depth int, budget *int) error {
	if p == nil || depth > maxDepth || *budget <= 0 {
		return fmt.Errorf("missing node or proof limit exceeded")
	}
	*budget--
	// Match only the fields belonging to the selected rule. Child pointers
	// are identical here, so this comparison does not traverse subtrees.
	want := node{Kind: p.Kind}
	switch p.Kind {
	case "farkas":
		want.Multipliers = p.Multipliers
	case "gcd":
		want.Rows = p.Rows
		want.Weights = p.Weights
	case "split":
		want.Coeffs, want.Bound, want.Left, want.Right = p.Coeffs, p.Bound, p.Left, p.Right
	case "diseq_split":
		want.Index, want.Left, want.Right = p.Index, p.Left, p.Right
	case "not_divides_split":
		want.Index, want.Children = p.Index, p.Children
	case "box":
		want.Bound, want.Child = p.Bound, p.Child
	default:
		return fmt.Errorf("unknown proof rule")
	}
	if !reflect.DeepEqual(want, *p) {
		return fmt.Errorf("unexpected fields for %s", p.Kind)
	}
	next := func(t system, q *node) error { return verify(t, q, depth+1, budget) }
	var left, right row
	switch p.Kind {
	case "farkas":
		return farkas(s, p.Multipliers)
	case "gcd":
		return checkGCD(s, p)
	case "box":
		if s.pending() != -1 {
			return fmt.Errorf("box before case resolution")
		}
		b, err := integer(p.Bound, proofBits)
		if err != nil {
			return err
		}
		_, minimum, err := s.bounds()
		if err != nil {
			return err
		}
		if b.Cmp(minimum) < 0 {
			return fmt.Errorf("box too small")
		}
		s.box(b)
		return next(s, p.Child)
	case "split":
		a, err := vector(p.Coeffs, s.n, proofBits)
		if err != nil {
			return err
		}
		b, err := integer(p.Bound, proofBits)
		if err != nil {
			return err
		}
		left = row{a, b}
		right = left.neg().strict()
	case "diseq_split", "not_divides_split":
		if p.Index == nil || *p.Index < 0 || *p.Index >= len(s.atoms) || s.resolved[*p.Index] {
			return fmt.Errorf("invalid constraint index")
		}
		c := s.atoms[*p.Index]
		s.resolved[*p.Index] = true
		if p.Kind == "not_divides_split" {
			if c.kind != "not_divides" || p.Children == nil || int64(len(p.Children))+1 != c.mod.Int64() {
				return fmt.Errorf("invalid remainder split")
			}
			for i, q := range p.Children {
				t := s
				t.quotient(c, i+1)
				if err := next(t, q); err != nil {
					return err
				}
			}
			return nil
		}
		if c.kind != "ne" {
			return fmt.Errorf("expected disequality")
		}
		left, right = c.strict(), c.neg().strict()
	}
	t := s
	t.rows = append(t.rows, left)
	if err := next(t, p.Left); err != nil {
		return err
	}
	s.rows = append(s.rows, right)
	return next(s, p.Right)
}

func combine(r, t row, u, v *big.Int) row {
	a := make([]*big.Int, max(len(r.a), len(t.a)))
	for j := range a {
		a[j] = new(big.Int)
		if j < len(r.a) {
			a[j].Mul(u, r.a[j])
		}
		if j < len(t.a) {
			a[j].Add(a[j], new(big.Int).Mul(v, t.a[j]))
		}
	}
	b := new(big.Int).Mul(u, r.b)
	return row{a, b.Add(b, new(big.Int).Mul(v, t.b))}
}

func checkGCD(s system, p *node) error {
	if len(p.Rows) != 2 && len(p.Rows) != 4 {
		return fmt.Errorf("expected one or two equality pairs")
	}
	for k := 0; k < len(p.Rows); k += 2 {
		i, j := p.Rows[k], p.Rows[k+1]
		if i < 0 || j < 0 || i >= len(s.rows) || j >= len(s.rows) || !opposite(s.rows[i], s.rows[j]) {
			return fmt.Errorf("invalid equality pair")
		}
	}
	r := s.rows[p.Rows[0]]
	if len(p.Rows) == 4 {
		w, err := vector(p.Weights, 2, proofBits)
		if err != nil {
			return err
		}
		r = combine(r, s.rows[p.Rows[2]], w[0], w[1])
	} else if p.Weights != nil {
		return fmt.Errorf("unexpected gcd weights")
	}
	if !impossible(r) {
		return fmt.Errorf("gcd does not prove contradiction")
	}
	return nil
}
