package main

import (
	"fmt"
	"math/big"
	"slices"
)

type field struct {
	p   int
	mod []int
}

func prime(n int) bool {
	for d := 2; d*d <= n; d++ {
		if n%d == 0 {
			return false
		}
	}
	return n >= 2
}

// p <= 32749, so reduced residues and their pairwise products fit even on 32-bit hosts.
func (f field) mul(a, b []int) []int {
	r, p := len(f.mod)-1, f.p
	c := make([]int, 2*r-1)
	for i, x := range a {
		for j, y := range b {
			c[i+j] = (c[i+j] + x*y) % p
		}
	}
	for i := len(c) - 1; i >= r; i-- {
		for j, v := range f.mod[:r] {
			c[i-r+j] = (c[i-r+j] + p - c[i]*v%p) % p
		}
	}
	return c[:r]
}

func (f field) pow(a []int, e int) []int {
	v := make([]int, len(a))
	v[0] = 1
	for ; e > 0; e /= 2 {
		if e%2 == 1 {
			v = f.mul(v, a)
		}
		a = f.mul(a, a)
	}
	return v
}

func trim(a []int) []int {
	for len(a) > 0 && a[len(a)-1] == 0 {
		a = a[:len(a)-1]
	}
	return a
}

func (f field) coprime(b []int) bool {
	a, p := slices.Clone(f.mod), f.p
	// Pseudo-remainders differ from ordinary remainders by a nonzero scalar.
	for b = trim(b); len(b) > 0; a, b = b, a {
		for len(a) >= len(b) {
			lead := a[len(a)-1]
			for i := range a {
				a[i] = a[i] * b[len(b)-1] % p
			}
			for j, v := range b {
				i := len(a) - len(b) + j
				a[i] = (a[i] + p - lead*v%p) % p
			}
			a = trim(a)
		}
	}
	return len(a) == 1
}

func (f field) irreducible() bool {
	r := len(f.mod) - 1
	if r == 1 {
		return true
	}
	x := make([]int, r)
	x[1] = 1
	v := x
	for i := 1; i <= r; i++ {
		v = f.pow(v, f.p)
		if r%i == 0 && prime(r/i) {
			d := slices.Clone(v)
			d[1] = (d[1] + f.p - 1) % f.p
			if !f.coprime(d) {
				return false
			}
		}
	}
	return slices.Equal(v, x)
}

func (s spec) extension() error {
	if s.P == nil || s.R == nil || s.Degree == nil || s.Point == nil || s.Poly == nil || s.Terms != nil || s.Max != nil || s.Base != nil || s.Claim != nil || s.Hit != nil {
		return fmt.Errorf("invalid field mode fields")
	}
	p, r, d := *s.P, *s.R, *s.Degree
	if p < 2 || p > 32749 || !prime(p) || r < 1 || r > 16 || d < 0 || d > 1000000 || len(s.Mod) != r+1 || s.Mod[r] != 1 || len(s.Point) != s.N || len(s.Poly) > 256 {
		return fmt.Errorf("invalid field parameters")
	}
	if new(big.Int).Exp(big.NewInt(int64(p)), big.NewInt(int64(r)), nil).Cmp(big.NewInt(int64(d))) <= 0 {
		return fmt.Errorf("field too small")
	}
	for _, v := range s.Mod {
		if v < 0 || v >= p {
			return fmt.Errorf("invalid modulus coefficient")
		}
	}
	for _, a := range s.Point {
		if len(a) != r {
			return fmt.Errorf("wrong point dimension")
		}
		for _, v := range a {
			if v < 0 || v >= p {
				return fmt.Errorf("invalid residue")
			}
		}
	}
	f := field{p, s.Mod}
	if !f.irreducible() {
		return fmt.Errorf("reducible modulus")
	}
	seen := map[string]bool{}
	sum := make([]int, r)
	for _, t := range s.Poly {
		key := fmt.Sprint(t.E)
		if seen[key] || len(t.E) != s.N || t.C < 1 || t.C >= p {
			return fmt.Errorf("invalid or duplicate monomial")
		}
		seen[key] = true
		v := make([]int, r)
		v[0] = t.C
		left := d
		for i, e := range t.E {
			if e < 0 || e > left {
				return fmt.Errorf("degree violation")
			}
			left -= e
			v = f.mul(v, f.pow(s.Point[i], e))
		}
		for i, x := range v {
			sum[i] = (sum[i] + x) % p
		}
	}
	if len(trim(sum)) == 0 {
		return fmt.Errorf("zero evaluation")
	}
	return nil
}
