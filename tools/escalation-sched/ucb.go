package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"math/bits"
	"regexp"
)

type strRat struct{ rat }

func (x *strRat) UnmarshalJSON(b []byte) error {
	if len(b) == 0 || b[0] != '"' {
		return errors.New("expected quoted rational")
	}
	var s string
	if err := json.Unmarshal(b, &s); err != nil {
		return err
	}
	r, err := parse(s)
	x.rat = r
	return err
}

type ucbSpec struct {
	Budget  strRat        `json:"budget_wh"`
	Arms    *[]ucbArm     `json:"arms"`
	History *[]ucbHistory `json:"history"`
}
type ucbArm struct {
	ID           string `json:"id"`
	Execution    strRat `json:"execution_wh"`
	Verification strRat `json:"verification_wh"`
}
type ucbHistory struct {
	ID     string `json:"id"`
	Reward strRat `json:"reward"`
}

var ucbID = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)

type ucbState struct {
	cost, sum rat
	count     int64
}

func replayUCB(s ucbSpec, maxBits int) (any, error) {
	if s.Arms == nil || len(*s.Arms) < 2 || s.History == nil || s.Budget.Rat == nil {
		return nil, errors.New("expected budget_wh, at least two arms and history")
	}
	arms, history, remaining := *s.Arms, *s.History, s.Budget.rat
	states := make([]ucbState, len(arms))
	seen := map[string]bool{}
	total := num(0)
	for i, arm := range arms {
		if seen[arm.ID] || !ucbID.MatchString(arm.ID) {
			return nil, errors.New("invalid or duplicate arm id")
		}
		seen[arm.ID] = true
		e, v := arm.Execution.rat, arm.Verification.rat
		if e.Rat == nil || v.Rat == nil || e.Sign() < 0 || v.Sign() < 0 || !e.add(v).positive() {
			return nil, errors.New("expected nonnegative execution and verification costs with positive sum")
		}
		states[i] = ucbState{cost: e.add(v), sum: num(0)}
		total = total.add(states[i].cost)
	}
	if remaining.cmp(total) < 0 {
		return nil, errors.New("budget_wh cannot fund initialization")
	}

	for step := 0; ; step++ {
		i := step
		if step >= len(arms) {
			var err error
			i, err = selectUCB(states, step+1, maxBits)
			if err != nil {
				return nil, err
			}
		}
		st, id := &states[i], arms[i].ID
		affordable := st.cost.cmp(remaining) <= 0
		if step == len(history) {
			action := "pull"
			if !affordable {
				action = "stop"
			}
			return map[string]any{"action": action, "id": id, "cost_wh": st.cost.RatString(), "remaining_wh": remaining.RatString()}, nil
		}
		h := history[step]
		if !affordable || h.ID != id {
			return nil, fmt.Errorf("history[%d]: expected affordable pull of %s", step, id)
		}
		if h.Reward.Rat == nil || h.Reward.Sign() < 0 || h.Reward.cmp(num(1)) > 0 {
			return nil, fmt.Errorf("history[%d]: expected reward in [0,1]", step)
		}
		remaining = remaining.sub(st.cost)
		st.count++
		st.sum = st.sum.add(h.Reward.rat)
	}
}

type ucbIndex struct{ a, d, lo, hi rat }

func selectUCB(states []ucbState, t, maxBits int) (int, error) {
	xs := make([]ucbIndex, len(states))
	for i, s := range states {
		spent := num(s.count).mul(s.cost)
		xs[i] = ucbIndex{a: s.sum.div(spent), d: spent.mul(s.cost)}
	}
	for p := 64; p <= maxBits; p *= 2 {
		lo, hi := logBounds(t, p)
		best := 0
		for i := range xs {
			x := &xs[i]
			factor := num(2).div(x.d)
			x.lo = x.a.add(gridSqrt(lo.mul(factor), uint(p), false))
			x.hi = x.a.add(gridSqrt(hi.mul(factor), uint(p), true))
			// Any certified winner must maximize the lower bound. Equal d
			// gives identical rounded bonuses, so retain the earliest tie.
			if x.lo.cmp(xs[best].lo) > 0 {
				best = i
			}
		}
		b := xs[best]
		separated := true
		for j, x := range xs {
			if j == best {
				continue
			}
			if b.d.cmp(x.d) == 0 {
				if c := b.a.cmp(x.a); c > 0 || c == 0 && best < j {
					continue
				}
			} else if b.lo.cmp(x.hi) > 0 {
				continue
			}
			separated = false
			break
		}
		if separated {
			return best, nil
		}
	}
	return -1, fmt.Errorf("UCB precision insufficient at %d bits for step %d", maxBits, t)
}

// For 1 <= w <= 2, return the truncated log series and a geometric
// bound on its tail, starting with the first omitted odd power.
func logSeries(w rat, m int64) (rat, rat) {
	z := w.sub(num(1)).div(w.add(num(1)))
	if z.Sign() == 0 {
		return num(0), num(0)
	}
	square, term, sum := z.mul(z), num(2).mul(z), num(0)
	for j := int64(0); j < m; j++ {
		sum = sum.add(term.div(num(2*j + 1)))
		term = term.mul(square)
	}
	return sum, term.div(num(2*m + 1).mul(num(1).sub(square)))
}

func logBounds(t, p int) (rat, rat) {
	k := bits.Len(uint(t)) - 1
	y := num(int64(t)).div(num(1 << k))
	// z <= 1/3 implies each tail <= (3/4)*9^(-m).
	// Since k+1 <= 64, 3m >= p+6 makes the combined width < 2^(-p).
	m := int64((p + 8) / 3)
	l, r := logSeries(num(2), m)
	u, v := logSeries(y, m)
	scale := num(int64(k))
	lo := scale.mul(l).add(u)
	return lo, lo.add(scale.mul(r)).add(v)
}

// Round both the scaled radicand and the integer square root outward.
func gridSqrt(x rat, p uint, upper bool) rat {
	q := new(big.Int).Lsh(x.Num(), 2*p)
	one := big.NewInt(1)
	if upper {
		q.Add(q, x.Denom()).Sub(q, one)
	}
	q.Quo(q, x.Denom())
	n := new(big.Int).Sqrt(q)
	if upper && new(big.Int).Mul(n, n).Cmp(q) < 0 {
		n.Add(n, one)
	}
	return rat{new(big.Rat).SetFrac(n, new(big.Int).Lsh(one, p))}
}
