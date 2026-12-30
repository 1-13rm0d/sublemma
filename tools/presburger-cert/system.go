package main

import (
	"fmt"
	"math/big"
)

const (
	maxBytes       = 4 << 20
	maxVars        = 32
	maxConstraints = 96
	maxMod         = 32
	maxBits        = 256
	proofBits      = 8192
	maxDepth       = 96
	maxNodes       = 4095
)

type spec struct {
	NumVars     int          `json:"num_vars"`
	Constraints []constraint `json:"constraints"`
}
type constraint struct {
	Kind    string   `json:"kind"`
	Coeffs  []string `json:"coeffs"`
	RHS     string   `json:"rhs,omitempty"`
	Modulus string   `json:"modulus,omitempty"`
	Offset  string   `json:"offset,omitempty"`
}

var one = big.NewInt(1)

func integer(s string, bits int) (*big.Int, error) {
	if len(s) <= bits+1 {
		if z, ok := new(big.Int).SetString(s, 10); ok && z.BitLen() <= bits && z.String() == s {
			return z, nil
		}
	}
	return nil, fmt.Errorf("expected canonical decimal integer of at most %d bits", bits)
}
func vector(v []string, n, bits int) ([]*big.Int, error) {
	if len(v) != n {
		return nil, fmt.Errorf("expected %d coordinates", n)
	}
	a := make([]*big.Int, n)
	for i, s := range v {
		z, err := integer(s, bits)
		if err != nil {
			return nil, err
		}
		a[i] = z
	}
	return a, nil
}

// Rows are immutable. Missing trailing coefficients denote zero for
// quotient variables introduced later on this path.
type row struct {
	a []*big.Int
	b *big.Int
}

func (r row) neg() row {
	a := make([]*big.Int, len(r.a))
	for i, v := range r.a {
		a[i] = new(big.Int).Neg(v)
	}
	return row{a, new(big.Int).Neg(r.b)}
}
func (r row) strict() row { return row{r.a, new(big.Int).Sub(r.b, one)} }

type atom struct {
	kind string
	row
	mod *big.Int
}
type system struct {
	n           int
	original    int
	equalities  []int
	checkedRows int // Search has tested equality pairs entirely within this prefix.
	rows        []row
	atoms       []atom
	resolved    [maxConstraints]bool
}

func (s *system) equality(r row) {
	s.equalities = append(s.equalities, len(s.rows))
	s.rows = append(s.rows, r, r.neg())
}
func (s *system) quotient(c atom, rem int) {
	a := make([]*big.Int, s.n+1)
	copy(a, c.a)
	for j := len(c.a); j < s.n; j++ {
		a[j] = new(big.Int)
	}
	a[s.n] = new(big.Int).Neg(c.mod)
	s.n++
	s.equality(row{a, new(big.Int).Sub(big.NewInt(int64(rem)), c.b)})
}

func compile(p spec) (system, error) {
	s := system{n: p.NumVars, original: p.NumVars}
	if s.n < 1 || s.n > maxVars || p.Constraints == nil || len(p.Constraints) > maxConstraints {
		return s, fmt.Errorf("invalid variable count or constraint array")
	}
	for i, c := range p.Constraints {
		a, err := vector(c.Coeffs, p.NumVars, maxBits)
		if err != nil {
			return s, err
		}
		t := atom{kind: c.Kind, row: row{a: a}}
		switch c.Kind {
		case "le", "eq", "ne":
			if c.Modulus != "" || c.Offset != "" {
				return s, fmt.Errorf("unexpected modular fields")
			}
			t.b, err = integer(c.RHS, maxBits)
			if err != nil {
				return s, err
			}
			if c.Kind == "le" {
				s.rows = append(s.rows, t.row)
			}
			if c.Kind == "eq" {
				s.equality(t.row)
			}
		case "divides", "not_divides":
			t.mod, err = integer(c.Modulus, maxBits)
			if err != nil || t.mod.Sign() <= 0 || c.RHS != "" {
				return s, fmt.Errorf("invalid modular constraint %d", i)
			}
			t.b, err = integer(c.Offset, maxBits)
			if err != nil {
				return s, err
			}
			if c.Kind == "divides" {
				s.quotient(t, 0)
			} else if t.mod.Cmp(big.NewInt(maxMod)) > 0 {
				return s, fmt.Errorf("remainder split modulus exceeds limit")
			}
		default:
			return s, fmt.Errorf("invalid kind at constraint %d", i)
		}
		s.atoms = append(s.atoms, t)
	}
	return s, nil
}
func (s system) pending() int {
	for i, c := range s.atoms {
		if !s.resolved[i] && (c.kind == "ne" || c.kind == "not_divides") {
			return i
		}
	}
	return -1
}

// The slack identity gives rank m. Take a single integer square root
// after exponentiation so odd ranks lose no precision.
func (s system) bounds() (*big.Int, *big.Int, error) {
	m := len(s.rows)
	M := big.NewInt(1)
	var abs big.Int
	for _, r := range s.rows {
		for _, v := range r.a {
			if abs.Abs(v).Cmp(M) > 0 {
				M.Set(&abs)
			}
		}
		if abs.Abs(r.b).Cmp(M) > 0 {
			M.Set(&abs)
		}
	}
	rank := big.NewInt(int64(m))
	if m*(rank.BitLen()+2*M.BitLen()) > 2*proofBits {
		return nil, nil, fmt.Errorf("Hadamard radicand exceeds bit budget")
	}
	d := big.NewInt(1)
	if m > 0 {
		d.Mul(M, M).Mul(d, rank)
		d.Exp(d, rank, nil).Sqrt(d)
	}
	b := new(big.Int).Mul(d, big.NewInt(int64(2*s.n+m+1)))
	if b.BitLen() > proofBits {
		return nil, nil, fmt.Errorf("box exceeds bit budget")
	}
	return d, b, nil
}
func unit(n, j int) []*big.Int {
	a := make([]*big.Int, n)
	for i := range a {
		a[i] = new(big.Int)
	}
	a[j] = one
	return a
}
func (s *system) box(b *big.Int) {
	for j := range s.n {
		r := row{unit(s.n, j), b}
		s.rows = append(s.rows, r, row{r.neg().a, b})
	}
}
