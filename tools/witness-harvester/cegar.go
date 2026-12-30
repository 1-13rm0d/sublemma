package main

import "fmt"

type spec struct {
	Family     string   `json:"family"`
	Init       []int64  `json:"init"`
	StepX      string   `json:"step_x"`
	StepY      string   `json:"step_y"`
	Safe       string   `json:"safe"`
	Candidates []string `json:"candidates,omitempty"`
}
type point [2]int64

// Use the initial state to propose bounds, accumulator offsets or a
// companion recurrence. Generated guards go through the same verifier.
func (c spec) propose() []string {
	x, y := c.Init[0], c.Init[1]
	var guards []string
	switch c.Family {
	case "transition_sys":
		guards = []string{"x ≥ 0", "x ≤ 0", "y ≥ 0", "y ≤ 0", fmt.Sprintf("x ≥ %d", x), fmt.Sprintf("y ≥ %d", y)}
	case "tail_sum":
		guards = []string{fmt.Sprintf("x ≥ %d", x), fmt.Sprintf("x ≤ %d", x), "x ≥ y"}
	case "accumulator":
		guards = []string{fmt.Sprintf("y - x = %d", y-x), fmt.Sprintf("x + y = %d", x+y), fmt.Sprintf("y = %d", y)}
	case "paired_rec":
		guards = []string{"y ≥ 0", "x ≥ 0", "x ≤ y", "y ≤ x", fmt.Sprintf("y ≤ %d", y)}
	case "prod_bound":
		guards = []string{fmt.Sprintf("y ≥ %d", y), fmt.Sprintf("x ≥ %d", x), "y ≤ x", "y ≥ 0"}
	}
	var candidates []string
	for _, guard := range guards {
		candidates = append(candidates, "("+c.Safe+") ∧ ("+guard+")")
	}
	return candidates
}

func parseState(s string, prop bool) *expr {
	p := lex(s)
	if p == nil {
		return nil
	}
	p.names = []string{"x", "y"}
	p.signed = true
	return p.finish(prop)
}
func strengthen(c spec) (any, error) {
	switch c.Family {
	case "transition_sys", "tail_sum", "accumulator", "paired_rec", "prod_bound":
	default:
		return nil, invalid
	}
	if len(c.Init) != 2 || !bounded(c.Init[0]) || !bounded(c.Init[1]) || len(c.Candidates) > 16 {
		return nil, invalid
	}
	if c.Candidates == nil {
		c.Candidates = c.propose()
	}
	if len(c.Candidates) == 0 {
		return nil, invalid
	}
	var step [2]row
	for i, s := range []string{c.StepX, c.StepY} {
		e := parseState(s, false)
		if e == nil {
			return nil, invalid
		}
		r, ok := linear(e)
		if !ok {
			return nil, invalid
		}
		step[i] = r
	}
	var tests []predicate
	for _, s := range append([]string{c.Safe}, c.Candidates...) {
		e := parseState(s, true)
		if e == nil {
			return nil, invalid
		}
		q, ok := constraints(e)
		if !ok || len(q) > 16 {
			return nil, invalid
		}
		tests = append(tests, q)
	}
	p := tests[0]
	next := func(s point) point { return point{step[0].at(s), step[1].at(s)} }
	var trace [4]point
	trace[0] = point(c.Init)
	for i := range trace {
		if i > 0 {
			trace[i] = next(trace[i-1])
		}
		s := trace[i]
		if !bounded(s[0]) || !bounded(s[1]) {
			return nil, invalid
		}
		if !p.holds(s) {
			return map[string]any{"status": "unsafe", "reachable": s}, nil
		}
	}
	var witness *point
	for x := int64(-6); x <= 8 && witness == nil; x++ {
		for y := int64(-6); y <= 8; y++ {
			s := point{x, y}
			if p.holds(s) && !p.holds(next(s)) {
				witness = &s
				break
			}
		}
	}
	if witness == nil {
		return map[string]string{"status": "no_counterexample"}, nil
	}
	result := map[string]any{"status": "not_strengthened", "witness": *witness, "next": next(*witness), "reachable": trace}
	for i, q := range tests[1:] {
		if q.holds(*witness) || !q.holds(trace[0]) || !q.holds(trace[1]) || !q.holds(trace[2]) || !q.holds(trace[3]) {
			continue
		}
		if !q.inductive(p, step[0], step[1]) {
			continue
		}
		result["status"] = "strengthened"
		result["invariant"] = c.Candidates[i]
		inv := "fun (x y : Int) => (" + c.Candidates[i] + ")"
		result["lean"] = inv
		result["replay"] = c.replay(inv)
		result["tactic"] = "omega"
		result["checks"] = map[string]bool{"base": true, "excluded": true, "reachable": true, "implies_safe": true, "preserved": true}
		break
	}
	return result, nil
}

// Emit separate obligations so callers can replay the actual model and
// candidate independently of the affine certificate search.
func (c spec) replay(inv string) string {
	return fmt.Sprintf(`example : (%[1]s) (%[2]d) (%[3]d) := by decide
example (x y : Int) (h : (%[1]s) x y) : (%[4]s) := by
  omega
example (x y : Int) (h : (%[1]s) x y) : (%[1]s) (%[5]s) (%[6]s) := by
  omega`, inv, c.Init[0], c.Init[1], c.Safe, c.StepX, c.StepY)
}
