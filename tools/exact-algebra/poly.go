package main

import (
	"fmt"
	"math/big"
	"slices"
)

const maxExponent = 256

type term struct {
	powers []int
	coeff  *big.Rat
}

type polynomial map[string]term

type outputTerm struct {
	Powers []int  `json:"powers"`
	Coeff  string `json:"coeff"`
}

func parseTerms(v any, arity int, b *budget) []term {
	rows := array(v)
	if len(rows) > b.terms {
		budgetExceeded("max_terms")
	}
	out := make([]term, 0, len(rows))
	for _, row := range rows {
		m := fields(row, "powers coeff", "")
		raw := array(m["powers"])
		if len(raw) != arity {
			invalid("monomial power count must equal variable count")
		}
		p := make([]int, arity)
		for i, exponent := range raw {
			p[i] = natural(exponent, maxExponent)
		}
		out = append(out, term{p, number(m["coeff"], b)})
	}
	return out
}

// Each exponent uses two bytes in most-significant-byte-first order, so sorting
// the keys gives lexicographic order on the exponent tuples.
func termKey(powers []int) string {
	key := make([]byte, 2*len(powers))
	for i, p := range powers {
		key[2*i], key[2*i+1] = byte(p>>8), byte(p)
	}
	return string(key)
}

func (p polynomial) add(t term, b *budget) {
	b.spend()
	if t.coeff.Sign() == 0 {
		return
	}
	key := termKey(t.powers)
	if old, ok := p[key]; ok {
		t.coeff = b.add(old.coeff, t.coeff)
	}
	if t.coeff.Sign() == 0 {
		delete(p, key)
	} else {
		p[key] = t
	}
	if len(p) > b.terms {
		budgetExceeded("max_terms")
	}
}

func normalize(terms []term, b *budget) polynomial {
	p := make(polynomial)
	for _, t := range terms {
		p.add(t, b)
	}
	return p
}

func (p polynomial) output() []outputTerm {
	result := make([]outputTerm, 0, len(p))
	for _, key := range keys(p) {
		t := p[key]
		result = append(result, outputTerm{t.powers, t.coeff.RatString()})
	}
	return result
}

func integerPower(x int, exponent int, b *budget) *big.Rat {
	return power(new(big.Rat).SetInt64(int64(x)), new(big.Rat).SetInt64(1), exponent, b.mul)
}

// At least one coefficient of a nonzero multivariate polynomial, viewed as a
// polynomial in the other variables, has at most degree roots in this variable.
func counterexample(p polynomial, n int, b *budget) []int {
	point := make([]int, n)
	for variable := range n {
		order := keys(p)
		degree := 0
		for _, key := range order {
			degree = max(degree, p[key].powers[variable])
		}
		found := false
		for k := 0; k <= degree; k++ {
			x := (k + 1) / 2
			if k%2 == 0 {
				x = -x
			}
			cache := make(map[int]*big.Rat)
			next := make(polynomial)
			for _, key := range order {
				t := p[key]
				exp := t.powers[variable]
				if cache[exp] == nil {
					cache[exp] = integerPower(x, exp, b)
				}
				t.coeff = b.mul(t.coeff, cache[exp])
				t.powers = slices.Clone(t.powers)
				t.powers[variable] = 0
				next.add(t, b)
			}
			if len(next) != 0 {
				p, point[variable], found = next, x, true
				break
			}
		}
		if !found {
			executionError(fmt.Sprintf("counterexample search failed at variable %d", variable))
		}
	}
	return point
}

func evaluatePolynomial(p polynomial, point []int, b *budget) *big.Rat {
	sum := new(big.Rat)
	for _, key := range keys(p) {
		t := p[key]
		product := t.coeff
		for j, exponent := range t.powers {
			product = b.mul(product, integerPower(point[j], exponent, b))
		}
		sum = b.add(sum, product)
	}
	return sum
}
