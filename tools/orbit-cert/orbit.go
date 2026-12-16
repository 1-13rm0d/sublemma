package main

import (
	"fmt"
	"math/big"
	"strings"
)

const (
	hit        = "hit"
	cycle      = "cycle_avoiding_target"
	fixed      = "fixed_evaluated"
	unresolved = "unresolved_budget"
	allHit     = "all_hit"
)

type outcome struct {
	Seed   string `json:"seed"`
	Status string `json:"status"`
	Step   *int   `json:"step,omitempty"`
	Value  any    `json:"value,omitempty"`
	Prefix *int   `json:"prefix_len,omitempty"`
	Period int    `json:"period,omitempty"`
	Trace  []any  `json:"trace,omitempty"`
	Budget string `json:"budget,omitempty"`
	start  *node
}

type report struct {
	ID          string       `json:"id"`
	Mode        string       `json:"mode"`
	Domain      string       `json:"domain"`
	SpecSHA256  string       `json:"spec_sha256"`
	Status      string       `json:"status"`
	States      int          `json:"states"`
	Transitions int          `json:"transitions"`
	MemoHits    int          `json:"memo_hits"`
	Results     []outcome    `json:"results,omitempty"`
	Sieve       *sieveReport `json:"sieve,omitempty"`
}

type proof struct {
	status   string
	distance int // distance to first hit or first cycle entry
	period   int
	end      *node
}

type node struct {
	value state
	next  *node
	proof proof
}

type engine struct {
	spec                  *spec
	nodes                 map[string]*node
	transitions, memoHits int
}

func replay(s *spec, digest string, includeTrace bool) report {
	if s.mode == modeModularSieve {
		return runModularSieve(s, digest)
	}
	e := engine{spec: s, nodes: make(map[string]*node)}
	r := report{ID: s.id, Mode: s.mode, Domain: s.domain, SpecSHA256: digest, Status: hit}
	var hadCycle, hadUnresolved bool
	scan := func(seed *big.Int) bool {
		result := e.orbit(seed, includeTrace)
		r.Results = append(r.Results, result)
		hadCycle = hadCycle || result.Status == cycle
		hadUnresolved = hadUnresolved || result.Status == unresolved
		return s.mode != "cycle_avoid" || result.Status != cycle
	}
	if s.minSeed != nil {
		seed, one := new(big.Int).Set(s.minSeed), big.NewInt(1)
		for ; seed.Cmp(s.maxSeed) <= 0; seed.Add(seed, one) {
			// The range cursor is mutable, while interned states are immutable.
			if !scan(new(big.Int).Set(seed)) {
				break
			}
		}
	} else {
		for _, seed := range s.seeds {
			if !scan(seed) {
				break
			}
		}
	}
	switch {
	case s.mode == "cycle_avoid" && hadCycle:
		r.Status = cycle
	case hadUnresolved:
		r.Status = unresolved
	case s.mode == "fixed_steps":
		r.Status = fixed
	case hadCycle:
		r.Status = cycle
	case len(r.Results) > 1 || s.mode == "cycle_avoid":
		r.Status = allHit
	}
	r.States, r.Transitions, r.MemoHits = len(e.nodes), e.transitions, e.memoHits
	return r
}

func (e *engine) intern(x state) (*node, error) {
	var key strings.Builder
	for _, value := range x {
		if _, err := e.spec.checkBits(value); err != nil {
			return nil, err
		}
		key.WriteString(value.String())
		key.WriteByte(',')
	}
	encoded := key.String()
	if existing := e.nodes[encoded]; existing != nil {
		return existing, nil
	}
	if len(e.nodes) >= e.spec.maxStates {
		return nil, fmt.Errorf("max_states")
	}
	n := &node{value: x}
	e.nodes[encoded] = n
	return n, nil
}

func (e *engine) next(n *node) (*node, error) {
	if n.next != nil {
		return n.next, nil
	}
	a, err := e.spec.eval(e.spec.step, n.value)
	if err != nil {
		return nil, err
	}
	x := make(state, len(n.value))
	x[0] = a
	copy(x[1:], n.value)
	n.next, err = e.intern(x)
	if err == nil {
		e.transitions++
	}
	return n.next, err
}

func (e *engine) orbit(seed *big.Int, includeTrace bool) outcome {
	initial := make(state, len(e.spec.initial)+1)
	initial[0] = seed
	for i, x := range e.spec.initial {
		initial[len(initial)-1-i] = x
	}
	start, err := e.intern(initial)
	r := outcome{Seed: seed.String(), start: start}
	if err != nil {
		return r.withBudget(err.Error())
	}
	var path []*node
	seen := make(map[*node]int)
	for n, k := start, 0; ; k++ {
		if e.spec.mode == "fixed_steps" {
			if k == e.spec.steps {
				return r.complete(proof{status: fixed, distance: k, end: n}, e.spec.maxTrace, includeTrace)
			}
			if k >= e.spec.maxSteps {
				return r.withBudget("max_steps")
			}
		} else {
			if summary := n.proof; summary.status != "" {
				e.memoHits++
				if summary.distance+summary.period > e.spec.maxSteps-k {
					return r.withBudget("max_steps")
				}
				return r.complete(remember(path, summary), e.spec.maxTrace, includeTrace)
			}
			if prefix, repeated := seen[n]; repeated {
				summary := proof{status: cycle, period: k - prefix, end: n}
				for _, member := range path[prefix:] {
					member.proof = proof{status: cycle, period: summary.period, end: member}
				}
				return r.complete(remember(path[:prefix], summary), e.spec.maxTrace, includeTrace)
			}
			matched, err := e.spec.test(e.spec.target, n.value)
			if err != nil {
				return r.withBudget(err.Error())
			}
			if matched {
				n.proof = proof{status: hit, end: n}
				return r.complete(remember(path, n.proof), e.spec.maxTrace, includeTrace)
			}
			seen[n] = k
			path = append(path, n)
		}
		if k == e.spec.maxSteps {
			return r.withBudget("max_steps")
		}
		n, err = e.next(n)
		if err != nil {
			return r.withBudget(err.Error())
		}
	}
}

func remember(path []*node, summary proof) proof {
	for i := len(path) - 1; i >= 0; i-- {
		summary.distance++
		path[i].proof = summary
	}
	return summary
}

func (r outcome) withBudget(reason string) outcome {
	r.Status, r.Budget = unresolved, reason
	return r
}

func stateValue(x state) any {
	if len(x) == 1 {
		return x[0].String()
	}
	values := make([]string, len(x))
	for i, v := range x {
		values[i] = v.String()
	}
	return values
}

func (r outcome) complete(p proof, maxTrace int, includeTrace bool) outcome {
	r.Status = p.status
	k := p.distance + p.period
	r.Step = &k
	if p.status == cycle {
		r.Prefix, r.Period = &p.distance, p.period
	}
	if includeTrace && k <= maxTrace {
		for n, i := r.start, 0; i <= k; n, i = n.next, i+1 {
			value := stateValue(n.value)
			r.Trace = append(r.Trace, value)
			if i == k {
				r.Value = value
			}
		}
	} else {
		r.Value = stateValue(p.end.value)
	}
	return r
}
