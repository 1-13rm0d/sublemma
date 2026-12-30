package main

import (
	"errors"
	"flag"
	"fmt"
	"math/big"
)

type point struct {
	Budget exact `json:"budget_b"`
	Solves exact `json:"solves_s"`
	Cost   exact `json:"cost_wh"`
}
type curve struct {
	Points []point `json:"points"`
	Shadow exact   `json:"shadow_yield"`
}
type step struct {
	From      *big.Int `json:"from_b"`
	To        *big.Int `json:"to_b"`
	Marginal  string   `json:"marginal_yield"`
	Improves  bool     `json:"improves_yield"`
	Index     string   `json:"gittins_index"`
	Threshold string   `json:"threshold"`
	Continue  bool     `json:"continue"`
}
type stopping struct {
	Best     *big.Int `json:"best_yield_b"`
	Stop     *big.Int `json:"gittins_stop_b"`
	Monotone bool     `json:"monotone_hazard"`
	Steps    []step   `json:"steps"`
}

func slope(a, b point) *big.Rat {
	return quotient(difference(b.Solves.Rat, a.Solves.Rat), difference(b.Cost.Rat, a.Cost.Rat))
}

func (c curve) analyze() (stopping, error) {
	var out stopping
	p := c.Points
	if len(p) == 0 || c.Shadow.Rat != nil && c.Shadow.Sign() <= 0 {
		return out, errors.New("require points and positive shadow_yield if supplied")
	}
	best := new(big.Rat)
	for i, x := range p {
		if x.Budget.Rat == nil || !x.Budget.IsInt() || x.Budget.Sign() <= 0 || x.Solves.Rat == nil || x.Solves.Sign() < 0 || x.Cost.Rat == nil || x.Cost.Sign() <= 0 {
			return out, fmt.Errorf("invalid point %d", i)
		}
		if i > 0 && (x.Budget.Cmp(p[i-1].Budget.Rat) <= 0 || x.Cost.Cmp(p[i-1].Cost.Rat) <= 0) {
			return out, fmt.Errorf("budget and cost must increase at %d", i)
		}
		avg := quotient(x.Solves.Rat, x.Cost.Rat)
		if i == 0 || avg.Cmp(best) > 0 {
			out.Best = x.Budget.Num()
			best = avg
		}
	}
	last := len(p) - 1
	out.Stop = p[last].Budget.Num()
	out.Monotone = true
	out.Steps = make([]step, last)
	// Upper hull of the suffix in (cost, solves) space. Pop a nearer
	// endpoint if a farther one offers at least as steep a slope.
	hull := []point{p[last]}
	var next *big.Rat
	for i := last - 1; i >= 0; i-- {
		a, b := p[i], p[i+1]
		marginal := slope(a, b)
		if next != nil && marginal.Cmp(next) < 0 {
			out.Monotone = false
		}
		next = marginal
		index := marginal
		for len(hull) > 1 {
			farther := slope(a, hull[len(hull)-2])
			if index.Cmp(farther) > 0 {
				break
			}
			hull = hull[:len(hull)-1]
			index = farther
		}
		hull = append(hull, a)
		avg := quotient(a.Solves.Rat, a.Cost.Rat)
		threshold := c.Shadow.Rat
		if threshold == nil {
			threshold = avg
		}
		advance := index.Cmp(threshold) > 0
		if !advance {
			out.Stop = a.Budget.Num()
		}
		// Rat.Cmp cross-multiplies exactly. Both cost denominators are positive.
		out.Steps[i] = step{a.Budget.Num(), b.Budget.Num(), marginal.RatString(), marginal.Cmp(avg) > 0, index.RatString(), threshold.RatString(), advance}
	}
	return out, nil
}

func stop(f *flag.FlagSet, args []string) error {
	path := f.String("in", "-", "budget curve JSON")
	if err := parse(f, args); err != nil {
		return err
	}
	var c curve
	if err := readExact(*path, &c); err != nil {
		return err
	}
	out, err := c.analyze()
	if err != nil {
		return err
	}
	return emit(out)
}
