package main

import (
	"errors"
	"math/big"
	"math/rand/v2"
	"slices"
)

type yieldChange struct {
	Baseline  *big.Rat `json:"baseline"`
	Treatment *big.Rat `json:"treatment"`
	Delta     *big.Rat `json:"delta"`
	Relative  *big.Rat `json:"relative_gain_pct"`
}
type comparison struct {
	Gained int64       `json:"discordant_gained"`
	Lost   int64       `json:"discordant_lost"`
	Delta  int64       `json:"certified_delta"`
	P      *big.Rat    `json:"mcnemar_p"`
	Yield  yieldChange `json:"certified_proofs_per_wh"`
	Wh     *pairedWh   `json:"paired_wh,omitempty"`
}

func compareNodes(base, t *node) (*comparison, error) {
	c := &comparison{Delta: t.Certified - base.Certified}
	if base.Tasks != t.Tasks {
		return nil, errors.New("different task counts")
	}
	var deltas []*big.Rat
	for id, a := range base.tasks {
		b, ok := t.tasks[id]
		if !ok {
			return nil, errors.New("different task sets")
		}
		if *a.Certified != *b.Certified {
			if *b.Certified {
				c.Gained++
			} else {
				c.Lost++
			}
		}
		if a.Wh.Rat != nil && b.Wh.Rat != nil {
			deltas = append(deltas, difference(b.Wh.Rat, a.Wh.Rat))
		}
	}
	c.P = signTest(c.Gained, c.Lost)
	c.Yield = yieldChange{Baseline: base.Yield, Treatment: t.Yield}
	if base.Yield != nil && t.Yield != nil {
		c.Yield.Delta = difference(t.Yield, base.Yield)
		if base.Yield.Sign() > 0 {
			c.Yield.Relative = product(big.NewRat(100, 1), quotient(c.Yield.Delta, base.Yield))
		}
	}
	if len(deltas) > 0 && len(deltas) == t.Tasks {
		c.Wh = summarizeWh(deltas)
	}
	return c, nil
}

// Twice the lower binomial tail under equal odds, capped at one.
func signTest(gained, lost int64) *big.Rat {
	if gained == lost {
		return big.NewRat(1, 1)
	}
	n := gained + lost
	term, sum := big.NewInt(1), big.NewInt(1)
	for i := int64(1); i <= min(gained, lost); i++ {
		term.Mul(term, big.NewInt(n-i+1)).Quo(term, big.NewInt(i))
		sum.Add(sum, term)
	}
	return new(big.Rat).SetFrac(sum, new(big.Int).Exp(big.NewInt(2), big.NewInt(n-1), nil))
}

type pairedWh struct {
	Mean     *big.Rat    `json:"mean_delta_wh"`
	Median   *big.Rat    `json:"median_delta_wh"`
	Improved int         `json:"wh_improved"`
	Worsened int         `json:"wh_worsened"`
	Tied     int         `json:"wh_tied"`
	CI       [2]*big.Rat `json:"mean_delta_wh_ci95"`
}

func summarizeWh(d []*big.Rat) *pairedWh {
	slices.SortFunc(d, (*big.Rat).Cmp)
	n := len(d)
	w := &pairedWh{}
	// Go int is at most 64 bits, so this conversion never narrows.
	count := big.NewRat(int64(n), 1)
	sum := new(big.Rat)
	for _, x := range d {
		sum.Add(sum, x)
		switch x.Sign() {
		case -1:
			w.Improved++
		case 1:
			w.Worsened++
		case 0:
			w.Tied++
		}
	}
	w.Mean = quotient(sum, count)
	w.Median = quotient(new(big.Rat).Add(d[(n-1)/2], d[n/2]), big.NewRat(2, 1))
	rng := rand.New(rand.NewPCG(202, 1))
	means := make([]*big.Rat, 2000)
	for i := range means {
		sum.SetInt64(0)
		for range n {
			sum.Add(sum, d[rng.IntN(n)])
		}
		means[i] = quotient(sum, count)
	}
	slices.SortFunc(means, (*big.Rat).Cmp)
	w.CI = [2]*big.Rat{means[49], means[1949]}
	return w
}
