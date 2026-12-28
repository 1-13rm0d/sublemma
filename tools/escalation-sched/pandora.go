package main

import (
	"errors"
	"sort"
	"strings"
)

type outcome struct {
	Value rat `json:"value"`
	Prob  rat `json:"prob"`
}
type arm struct {
	ID       string    `json:"id"`
	Cost     rat       `json:"cost"`
	Outcomes []outcome `json:"outcomes"`
	z        rat
}
type problem struct {
	Outside rat      `json:"outside_option"`
	Arms    []arm    `json:"arms"`
	Order   []string `json:"order"`
}

func reserve(a *arm) error {
	if !a.Cost.positive() || len(a.Outcomes) == 0 {
		return errors.New("positive cost and outcomes required")
	}
	total := num(0)
	for _, o := range a.Outcomes {
		if o.Value.Rat == nil || !o.Prob.positive() {
			return errors.New("expected value and positive probability")
		}
		total = total.add(o.Prob)
	}
	if total.cmp(num(1)) != 0 {
		return errors.New("probabilities must sum to one")
	}
	xs := a.Outcomes
	sort.Slice(xs, func(i, j int) bool { return xs[i].Value.cmp(xs[j].Value) > 0 })
	// Include the next atom while it lies above the candidate threshold.
	mass, moment := num(0), num(0)
	for i, o := range xs {
		mass = mass.add(o.Prob)
		moment = moment.add(o.Prob.mul(o.Value))
		a.z = moment.sub(a.Cost).div(mass)
		if i+1 == len(xs) || a.z.cmp(xs[i+1].Value) >= 0 {
			break
		}
	}
	gain := num(0)
	for _, o := range xs {
		if o.Value.cmp(a.z) > 0 {
			gain = gain.add(o.Prob.mul(o.Value.sub(a.z)))
		}
	}
	if gain.cmp(a.Cost) != 0 {
		return errors.New("reservation identity failed")
	}
	return nil
}

// Sweep capped atoms downward. The jump in the product of the CDFs
// is the mass of the maximum at this value (ties telescope).
func capped(p problem) rat {
	type atom struct {
		i    int
		v, q rat
	}
	var events []atom
	cdf := make([]rat, len(p.Arms))
	for i, a := range p.Arms {
		cdf[i] = num(1)
		for _, o := range a.Outcomes {
			v := o.Value
			if v.cmp(a.z) > 0 {
				v = a.z
			}
			if v.cmp(p.Outside) > 0 {
				events = append(events, atom{i, v, o.Prob})
			}
		}
	}
	sort.Slice(events, func(i, j int) bool { return events[i].v.cmp(events[j].v) > 0 })
	prod, sum := num(1), num(0)
	for _, e := range events {
		jump := prod.div(cdf[e.i]).mul(e.q)
		sum = sum.add(jump.mul(e.v))
		prod = prod.sub(jump)
		if prod.Sign() == 0 {
			return sum
		}
		cdf[e.i] = cdf[e.i].sub(e.q)
	}
	return sum.add(prod.mul(p.Outside))
}

func policy(arms []arm, outside rat) (rat, error) {
	if len(arms) > 256 {
		return rat{}, errors.New("simulation too large")
	}
	limit := make([]rat, len(arms)+1)
	limit[len(arms)] = outside
	states := 1
	for i := len(arms) - 1; i >= 0; i-- {
		limit[i] = limit[i+1]
		if arms[i].z.cmp(limit[i]) > 0 {
			limit[i] = arms[i].z
		}
		if states > 100000/len(arms[i].Outcomes) {
			return rat{}, errors.New("simulation too large")
		}
		states *= len(arms[i].Outcomes)
	}
	var visit func(int, rat) rat
	visit = func(i int, best rat) rat {
		if best.cmp(limit[i]) >= 0 {
			return best
		}
		u := num(0).sub(arms[i].Cost)
		for _, o := range arms[i].Outcomes {
			next := best
			if o.Value.cmp(best) > 0 {
				next = o.Value
			}
			u = u.add(o.Prob.mul(visit(i+1, next)))
		}
		return u
	}
	return visit(0, outside), nil
}

func solve(p problem, sim bool) (map[string]any, error) {
	if len(p.Arms) == 0 || (!sim && p.Order != nil) {
		return nil, errors.New("expected arms; order allowed only in simulate")
	}
	if p.Outside.Rat == nil {
		p.Outside = num(0)
	}
	byID := map[string]arm{}
	for i := range p.Arms {
		a := &p.Arms[i]
		if _, exists := byID[a.ID]; exists || strings.TrimSpace(a.ID) == "" {
			return nil, errors.New("expected unique nonblank IDs")
		}
		if err := reserve(a); err != nil {
			return nil, err
		}
		byID[a.ID] = *a
	}
	sort.Slice(p.Arms, func(i, j int) bool {
		a, b := p.Arms[i], p.Arms[j]
		c := a.z.cmp(b.z)
		return c > 0 || c == 0 && a.ID < b.ID
	})
	z := map[string]rat{}
	order, skip := []string{}, []string{}
	for _, a := range p.Arms {
		z[a.ID] = a.z
		if a.z.cmp(p.Outside) > 0 {
			order = append(order, a.ID)
		} else {
			skip = append(skip, a.ID)
		}
	}
	bound := capped(p)
	result := map[string]any{"outside_option": p.Outside, "reservation_values": z, "order": order, "skipped": skip, "stop_rule": "best >= max remaining reservation value", "capped_value": bound}
	if sim {
		u, err := policy(p.Arms[:len(order)], p.Outside)
		if err != nil {
			return nil, err
		}
		if u.cmp(bound) != 0 {
			return nil, errors.New("capped identity failed")
		}
		result["expected_utility"] = u
		if p.Order != nil {
			var custom []arm
			for _, id := range p.Order {
				a, ok := byID[id]
				if !ok {
					return nil, errors.New("unknown or repeated ID")
				}
				delete(byID, id)
				if a.z.cmp(p.Outside) > 0 {
					custom = append(custom, a)
				}
			}
			if len(custom) != len(order) {
				return nil, errors.New("order missing eligible arm")
			}
			v, err := policy(custom, p.Outside)
			if err != nil {
				return nil, err
			}
			result["custom_utility"] = v
		}
	}
	return result, nil
}
