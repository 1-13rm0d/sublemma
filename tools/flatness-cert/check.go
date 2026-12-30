package main

import (
	"fmt"
	"math/big"
	"strings"
)

type spec struct {
	A    [][]string `json:"A"`
	B    []string   `json:"b"`
	Root node       `json:"root"`
}
type slice struct {
	K     string `json:"k"`
	Child node   `json:"child"`
}
type node struct {
	Kind   string     `json:"kind"`
	Y      []string   `json:"y,omitzero"`
	Row    *int       `json:"row,omitempty"`
	C      []string   `json:"c,omitzero"`
	U      [][]string `json:"U,omitzero"`
	Lo     *string    `json:"lo,omitempty"`
	Hi     *string    `json:"hi,omitempty"`
	Low    []string   `json:"low_y,omitzero"`
	High   []string   `json:"high_y,omitzero"`
	Slices []slice    `json:"slices,omitzero"`
}
type vector []*big.Rat
type matrix []vector

func rational(s string) *big.Rat {
	if len(s) > 80 || strings.Trim(s, "-0123456789/") != "" {
		return nil
	}
	x, ok := new(big.Rat).SetString(s)
	if !ok || x.RatString() != s || x.Num().BitLen() > 128 || x.Denom().BitLen() > 128 {
		return nil
	}
	return x
}

func integer(s string) *big.Int {
	x := rational(s)
	if x == nil || !x.IsInt() {
		return nil
	}
	return x.Num()
}

func unimodular(u matrix) bool {
	a := make(matrix, len(u))
	for i := range u {
		a[i] = append(vector{}, u[i]...)
	}
	det := big.NewRat(1, 1)
	for i := range a {
		j := i
		for j < len(a) && a[j][i].Sign() == 0 {
			j++
		}
		if j == len(a) {
			return false
		}
		a[i], a[j] = a[j], a[i] // determinant sign is immaterial
		det.Mul(det, a[i][i])
		for j = i + 1; j < len(a); j++ {
			f := new(big.Rat).Quo(a[j][i], a[i][i])
			for k := i + 1; k < len(a); k++ {
				a[j][k] = new(big.Rat).Sub(a[j][k], new(big.Rat).Mul(f, a[i][k]))
			}
		}
	}
	return det.Abs(det).Cmp(big.NewRat(1, 1)) == 0
}

func farkas(a matrix, b vector, y []string) bool {
	if len(y) != len(a) {
		return false
	}
	sum := make(vector, len(a[0]))
	for j := range sum {
		sum[j] = new(big.Rat)
	}
	rhs := new(big.Rat)
	for i, s := range y {
		x := rational(s)
		if x == nil || x.Sign() < 0 {
			return false
		}
		for j, v := range a[i] {
			sum[j].Add(sum[j], new(big.Rat).Mul(x, v))
		}
		rhs.Add(rhs, new(big.Rat).Mul(x, b[i]))
	}
	for _, v := range sum {
		if v.Sign() != 0 {
			return false
		}
	}
	return rhs.Sign() < 0
}

type stats struct{ nodes, leaves int }

func (t *stats) check(a matrix, b vector, h node) error {
	t.nodes++
	n := len(a[0])
	bad := fmt.Errorf("invalid %q certificate in dimension %d", h.Kind, n)
	if t.nodes > 256 {
		return fmt.Errorf("node limit exceeded")
	}
	if h.Kind == "farkas" {
		if h.C != nil || h.U != nil || h.Lo != nil || h.Hi != nil || h.Low != nil || h.High != nil || h.Slices != nil {
			return bad
		}
		if h.Row != nil {
			if n != 0 || h.Y != nil || *h.Row < 0 || *h.Row >= len(b) || b[*h.Row].Sign() >= 0 {
				return bad
			}
		} else if !farkas(a, b, h.Y) {
			return bad
		}
		t.leaves++
		return nil
	}
	if h.Kind != "branch" || n == 0 || h.Y != nil || h.Row != nil || len(h.C) != n || len(h.U) != n || h.Lo == nil || h.Hi == nil || h.Slices == nil || len(h.Slices) > 128 {
		return bad
	}
	lo, hi := integer(*h.Lo), integer(*h.Hi)
	if lo == nil || hi == nil {
		return bad
	}
	one := big.NewInt(1)
	count := new(big.Int).Add(new(big.Int).Sub(hi, lo), one)
	if count.Sign() < 0 {
		count.SetInt64(0)
	}
	if count.Cmp(big.NewInt(int64(len(h.Slices)))) != 0 {
		return bad
	}
	c, neg, u := make(vector, n), make(vector, n), make(matrix, n)
	gcd := new(big.Int)
	for i, s := range h.C {
		v := integer(s)
		if v == nil || len(h.U[i]) != n {
			return bad
		}
		gcd.GCD(nil, nil, gcd, v)
		c[i] = new(big.Rat).SetInt(v)
		neg[i] = new(big.Rat).Neg(c[i])
		for _, s := range h.U[i] {
			x := integer(s)
			if x == nil {
				return bad
			}
			u[i] = append(u[i], new(big.Rat).SetInt(x))
		}
	}
	if gcd.Cmp(one) != 0 || !unimodular(u) {
		return bad
	}
	for j := range c {
		sum := new(big.Int)
		for i := range c {
			sum.Add(sum, new(big.Int).Mul(c[i].Num(), u[i][j].Num()))
		}
		if j == 0 {
			sum.Sub(sum, one)
		}
		if sum.Sign() != 0 {
			return bad
		}
	}
	low := new(big.Int).Sub(lo, one)
	high := new(big.Int).Sub(new(big.Int).Neg(hi), one)
	if !farkas(append(a, c), append(b, new(big.Rat).SetInt(low)), h.Low) || !farkas(append(a, neg), append(b, new(big.Rat).SetInt(high)), h.High) {
		return bad
	}
	z := make(matrix, len(a))
	offset := make(vector, len(a))
	for i, r := range a {
		ru := make(vector, n)
		for j := range ru {
			ru[j] = new(big.Rat)
			for k, x := range r {
				ru[j].Add(ru[j], new(big.Rat).Mul(x, u[k][j]))
			}
		}
		offset[i], z[i] = ru[0], ru[1:]
	}
	seen := map[string]bool{}
	for _, s := range h.Slices {
		k := integer(s.K)
		if k == nil || k.Cmp(lo) < 0 || k.Cmp(hi) > 0 || seen[s.K] {
			return bad
		}
		seen[s.K] = true
		rhs := make(vector, len(b))
		for i, x := range b {
			rhs[i] = new(big.Rat).Sub(x, new(big.Rat).Mul(offset[i], new(big.Rat).SetInt(k)))
		}
		if err := t.check(z, rhs, s.Child); err != nil {
			return fmt.Errorf("slice %s: %w", s.K, err)
		}
	}
	return nil
}

func verify(s spec) (map[string]any, error) {
	if len(s.A) == 0 || len(s.A) > 64 || len(s.B) != len(s.A) || len(s.A[0]) > 8 {
		return nil, fmt.Errorf("invalid dimensions")
	}
	a, b := make(matrix, len(s.A)), make(vector, len(s.B))
	for i, r := range s.A {
		b[i] = rational(s.B[i])
		if b[i] == nil || len(r) != len(s.A[0]) {
			return nil, fmt.Errorf("invalid row %d", i)
		}
		for _, v := range r {
			x := rational(v)
			if x == nil {
				return nil, fmt.Errorf("invalid coefficient")
			}
			a[i] = append(a[i], x)
		}
	}
	var t stats
	if err := t.check(a, b, s.Root); err != nil {
		return nil, err
	}
	return map[string]any{"dimension": len(a[0]), "leaves": t.leaves}, nil
}
