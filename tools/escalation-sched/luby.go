package main

import (
	"errors"
	"fmt"
	"math/bits"
	"sort"
)

type runtime struct {
	Steps int64 `json:"steps"`
	Prob  rat   `json:"prob"`
}
type schedule struct {
	Step   *int64    `json:"step"`
	Steps  *int64    `json:"steps"`
	Unit   rat       `json:"unit"`
	Budget rat       `json:"budget"`
	Dist   []runtime `json:"runtime_dist"`
}
type term struct {
	Step       int64 `json:"step"`
	T          int64 `json:"t"`
	Duration   rat   `json:"duration"`
	Cumulative rat   `json:"cumulative"`
}

// A complete block of 2^k-1 terms costs k*2^(k-1) units.
func luby(i int64) (int64, rat) {
	sum := num(0)
	for {
		k := bits.Len64(uint64(i))
		h := int64(1) << (k - 1)
		if i-h == h-1 {
			return h, sum.add(num(int64(k)).mul(num(h)))
		}
		sum = sum.add(num(int64(k - 1)).mul(num(h / 2)))
		i = i - h + 1
	}
}

func generate(s schedule) (map[string]any, error) {
	if (s.Step == nil) == (s.Steps == nil) {
		return nil, errors.New("expected exactly one of step or steps")
	}
	first, last := int64(1), int64(1)
	if s.Step != nil {
		first, last = *s.Step, *s.Step
	} else {
		last = *s.Steps
		if last > 100000 {
			return nil, errors.New("too many steps")
		}
	}
	if s.Unit.Rat == nil {
		s.Unit = num(1)
	}
	if last < 1 || !s.Unit.positive() || s.Budget.Rat != nil && s.Budget.Sign() < 0 {
		return nil, errors.New("invalid index, unit or budget")
	}
	out := map[string]any{}
	if s.Dist != nil {
		stats, err := analyze(s.Dist, nil)
		if err != nil {
			return nil, err
		}
		out["analysis"] = stats
	}
	terms := []term{}
	for i := first; ; i++ {
		t, prefix := luby(i)
		sum := prefix.mul(s.Unit)
		if s.Budget.Rat != nil && sum.cmp(s.Budget) > 0 {
			break
		}
		terms = append(terms, term{i, t, num(t).mul(s.Unit), sum})
		if i == last {
			break
		}
	}
	out["terms"] = terms
	return out, nil
}

// A block incurs expected cost e and fails with probability q.
// Only on failure do we pay for the following independent block.
type block struct{ e, q rat }

func (a block) then(b block) block { return block{a.e.add(a.q.mul(b.e)), a.q.mul(b.q)} }

func attempt(dist []runtime, cut int64) block {
	b := block{num(0), num(0)}
	for _, x := range dist {
		b.e = b.e.add(x.Prob.mul(num(min(cut, x.Steps))))
		if x.Steps > cut {
			b.q = b.q.add(x.Prob)
		}
	}
	return b
}

func bound(l rat, factor, offset int64) string {
	scale := l.mul(num(factor))
	if l.IsInt() && l.Num().TrailingZeroBits() == uint(l.Num().BitLen()-1) {
		return scale.mul(num(int64(l.Num().BitLen()-1) + offset)).RatString()
	}
	return fmt.Sprintf("%s * (log2(%s) + %d)", scale.RatString(), l.RatString(), offset)
}

func analyze(d []runtime, cut *int64) (map[string]any, error) {
	if len(d) == 0 || cut != nil && *cut < 1 {
		return nil, errors.New("expected runtime distribution and positive cutoff")
	}
	total := num(0)
	for _, x := range d {
		if x.Steps < 1 || x.Steps > 100000 || !x.Prob.positive() {
			return nil, errors.New("invalid runtime atom")
		}
		total = total.add(x.Prob)
	}
	if total.cmp(num(1)) != 0 {
		return nil, errors.New("runtime probabilities must sum to one")
	}
	sort.Slice(d, func(i, j int) bool { return d[i].Steps < d[j].Steps })
	// Between support points success probability is constant and
	// truncated cost is nondecreasing, so only support points matter.
	mass, moment := num(0), num(0)
	var best rat
	var optimal int64
	for i, x := range d {
		mass = mass.add(x.Prob)
		moment = moment.add(x.Prob.mul(num(x.Steps)))
		if i+1 < len(d) && d[i+1].Steps == x.Steps {
			continue
		}
		l := moment.add(num(1).sub(mass).mul(num(x.Steps))).div(mass)
		if best.Rat == nil || l.cmp(best) < 0 {
			best, optimal = l, x.Steps
		}
	}
	if cut == nil {
		cut = &optimal
	}
	a := attempt(d, *cut)
	fixed := "infinity"
	if a.q.cmp(num(1)) < 0 {
		fixed = a.e.div(num(1).sub(a.q)).RatString()
	}
	b := block{num(0), num(1)}
	for t := int64(1); b.q.Sign() != 0; t *= 2 {
		b = b.then(b).then(attempt(d, t))
	}
	return map[string]any{"l_star": best, "optimal_cutoff": optimal, "cutoff": *cut, "fixed_expected": fixed, "luby_expected": b.e, "bound_40": bound(best, 40, 7), "bound_192": bound(best, 192, 5)}, nil
}
