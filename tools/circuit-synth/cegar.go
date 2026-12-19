package main

import (
	"context"
	"fmt"
)

type solveFunc func(context.Context, *formula) ([]int8, bool, error)

type result struct {
	c             circuit
	sat           bool
	method        string
	calls, rows   int
	rowOrder      []int
	vars, clauses int
}

type searchOptions struct {
	graph               bool
	pruneReapplications bool
	hasMaxNot           bool
	maxNot              int
}

func (c circuit) notCount() int {
	n := 0
	for _, g := range c.gates {
		if g.op == "not" {
			n++
		}
	}
	return n
}

func synthesize(ctx context.Context, spec specification, k int, options searchOptions, solve solveFunc) (result, error) {
	n, truth := spec.n, spec.labels
	// Establish the zero-gate cases before restricting the SAT topology
	// to a connected nonconstant circuit whose last active gate is output.
	trivial := []circuit{{output: n}}
	for i := 0; i < n; i++ {
		trivial = append(trivial, circuit{output: i})
	}
	if k > 0 {
		trivial = append(trivial, circuit{[]gate{{"and", -1, -1}}, n})
	}
	for _, c := range trivial {
		if options.hasMaxNot && c.notCount() > options.maxNot {
			continue
		}
		x, err := spec.counterexample(ctx, k, c)
		if err != nil {
			return result{}, err
		}
		if x < 0 {
			return result{c: c, sat: true, method: "direct"}, nil
		}
	}
	if k == 0 {
		return result{method: "zero-gate"}, nil
	}
	if options.graph && spec.inputs == nil {
		if c, ok := graphCircuit(n, truth, k); ok && (!options.hasMaxNot || c.notCount() <= options.maxNot) {
			x, err := spec.counterexample(ctx, k, c)
			if err != nil {
				return result{}, err
			}
			if x >= 0 {
				return result{}, fmt.Errorf("graph candidate disagrees on row %d", x)
			}
			return result{c: c, sat: true, method: "graph"}, nil
		}
	}
	words, err := spec.packedInputs(ctx)
	if err != nil {
		return result{}, err
	}
	support, err := spec.sparseSupport(ctx, words)
	if err != nil {
		return result{}, err
	}
	for i := 0; spec.inputs == nil && i < n; i++ {
		if err := ctx.Err(); err != nil {
			return result{}, err
		}
		for x, v := range truth {
			if v != truth[x^(1<<i)] {
				support++
				break
			}
		}
	}
	minimum := max(1, support-1)
	if minimum > k {
		return result{method: "support"}, nil
	}

	e, err := topology(ctx, n, k, minimum, options.pruneReapplications)
	r := result{method: "cegar"}
	if err != nil {
		return r, err
	}
	if options.hasMaxNot {
		e.capNot(options.maxNot)
	}
	order, err := spec.inputOrder(ctx)
	if err != nil {
		return r, err
	}
	e.orderInputs(order)
	if e.err != nil {
		return r, e.err
	}
	seen := make([]bool, len(truth))
	add := func(x int) error {
		if seen[x] {
			return nil
		}
		seen[x] = true
		r.rows++
		r.rowOrder = append(r.rowOrder, x)
		return e.addRow(spec, x)
	}
	// Start with both endpoint rows and one example of the opposite label.
	for _, x := range []int{0, len(truth) - 1} {
		if err := add(x); err != nil {
			return r, err
		}
	}
	for x, v := range truth {
		if v != truth[0] {
			if err := add(x); err != nil {
				return r, err
			}
			break
		}
	}
	for {
		if err := ctx.Err(); err != nil {
			return r, err
		}
		r.calls++
		model, sat, err := solve(ctx, &e.formula)
		if err != nil {
			return r, err
		}
		if err := ctx.Err(); err != nil {
			return r, err
		}
		if !sat {
			r.vars, r.clauses = e.vars, e.clauses
			return r, nil
		}
		if err := e.validate(model); err != nil {
			return r, err
		}
		c := e.decode(model)
		if options.hasMaxNot && c.notCount() > options.maxNot {
			return r, fmt.Errorf("SAT model exceeds max-not cap (%d > %d)", c.notCount(), options.maxNot)
		}
		x, err := spec.counterexample(ctx, k, c)
		if err != nil {
			return r, err
		}
		if x < 0 {
			r.c, r.sat = c, true
			return r, nil
		}
		if seen[x] {
			return r, fmt.Errorf("SAT model fails an encoded row (%d)", x)
		}
		if err := add(x); err != nil {
			return r, err
		}
	}
}
