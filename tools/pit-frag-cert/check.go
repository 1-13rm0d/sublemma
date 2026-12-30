package main

import (
	"fmt"
	"math/big"
	"strings"
)

type term[T any] struct {
	C T     `json:"coeff"`
	E []int `json:"exponents"`
}
type spec struct {
	Mode   string         `json:"mode"`
	N      int            `json:"num_vars"`
	P      *int           `json:"p,omitempty"`
	R      *int           `json:"r,omitempty"`
	Degree *int           `json:"degree_bound,omitempty"`
	Mod    []int          `json:"mod_poly,omitzero"`
	Point  [][]int        `json:"point,omitzero"`
	Poly   []term[int]    `json:"poly,omitzero"`
	Terms  []term[string] `json:"terms,omitzero"`
	Max    *int           `json:"max_terms,omitempty"`
	Base   *int           `json:"kronecker_base,omitempty"`
	Claim  *string        `json:"claim,omitempty"`
	Hit    *int           `json:"hit_index,omitempty"`
}

func (s spec) sparse() error {
	if s.P != nil || s.R != nil || s.Degree != nil || s.Mod != nil || s.Point != nil || s.Poly != nil || s.Terms == nil || s.Max == nil || s.Claim == nil || *s.Max < 1 || *s.Max > 64 || len(s.Terms) > *s.Max {
		return fmt.Errorf("invalid sparse fields or sparsity")
	}
	base := 1
	if s.Base != nil {
		base = *s.Base
		if base < 2 || base > 65536 {
			return fmt.Errorf("invalid base")
		}
	} else if s.N > 1 {
		return fmt.Errorf("missing base")
	}
	coeff := map[int]*big.Rat{}
	for _, t := range s.Terms {
		if len(t.E) != s.N || len(t.C) > 80 || strings.Trim(t.C, "-0123456789/") != "" {
			return fmt.Errorf("invalid term")
		}
		c, ok := new(big.Rat).SetString(t.C)
		if !ok || c.RatString() != t.C || c.Sign() == 0 || c.Num().BitLen() > 128 || c.Denom().BitLen() > 128 {
			return fmt.Errorf("invalid rational")
		}
		degree := 0
		for i := s.N - 1; i >= 0; i-- {
			e := t.E[i]
			if e < 0 || e > 4096 || s.N > 1 && e >= base || degree > (4096-e)/base {
				return fmt.Errorf("invalid Kronecker degree")
			}
			degree = degree*base + e
		}
		if coeff[degree] != nil {
			return fmt.Errorf("duplicate degree")
		}
		coeff[degree] = c
	}
	if *s.Claim == "nonzero" {
		if s.Hit == nil || *s.Hit < 0 || *s.Hit >= *s.Max || evaluate(coeff, *s.Hit).Sign() == 0 {
			return fmt.Errorf("invalid hit")
		}
		return nil
	}
	if *s.Claim != "zero" || s.Hit != nil {
		return fmt.Errorf("invalid claim")
	}
	// Distinct degrees give distinct Vandermonde nodes 2^degree.
	for k := 0; k < *s.Max; k++ {
		if evaluate(coeff, k).Sign() != 0 {
			return fmt.Errorf("nonzero at index %d", k)
		}
	}
	return nil
}

func evaluate(coeff map[int]*big.Rat, k int) *big.Rat {
	sum := new(big.Rat)
	for d, c := range coeff {
		power := new(big.Int).Lsh(big.NewInt(1), uint(k*d))
		sum.Add(sum, new(big.Rat).Mul(c, new(big.Rat).SetInt(power)))
	}
	return sum
}

func verify(s spec) (map[string]any, error) {
	if s.N < 1 || s.N > 12 {
		return nil, fmt.Errorf("invalid variable count")
	}
	var err error
	switch s.Mode {
	case "extension_field":
		err = s.extension()
	case "sparse_hitting_set":
		err = s.sparse()
	default:
		return nil, fmt.Errorf("invalid mode")
	}
	return map[string]any{"mode": s.Mode}, err
}
