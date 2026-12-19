package main

import (
	"context"
	"fmt"
)

// Each clause ends in zero. Bound storage before the encoder or solver can
// turn an oversized request into an accidental UNSAT answer.
const maxCNFEntries = 8 << 20

type formula struct {
	vars, clauses int
	data          []int
	err           error
	pruning       []clauseSpan
	omitPruning   bool
}

type clauseSpan struct {
	start, end int
}

// Required clauses always retain the full storage budget. Each optional clause
// contains three literals and a terminator. Compact once if storage runs low.
func (f *formula) discardPruning() {
	dst, src := 0, 0
	for _, span := range f.pruning {
		dst += copy(f.data[dst:], f.data[src:span.start])
		f.clauses -= (span.end - span.start) / 4
		src = span.end
	}
	dst += copy(f.data[dst:], f.data[src:])
	f.data = f.data[:dst]
	f.pruning = nil
	f.omitPruning = true
}

func (f *formula) variable() int { f.vars++; return f.vars }

func (f *formula) add(lits ...int) {
	if f.err != nil {
		return
	}
	if len(lits)+1 > maxCNFEntries-len(f.data) && len(f.pruning) != 0 {
		f.discardPruning()
	}
	if len(lits)+1 > maxCNFEntries-len(f.data) {
		f.err = fmt.Errorf("CNF storage limit reached (%d entries)", maxCNFEntries)
		return
	}
	f.data = append(f.data, lits...)
	f.data = append(f.data, 0)
	f.clauses++
}

// A choice is one-hot when its gate is active and all false otherwise.
// Prefix indicators give a linear-size at-most-one encoding.
func (f *formula) choice(active, count int) []int {
	xs := make([]int, count)
	prev := 0
	for i := range xs {
		x := f.variable()
		xs[i] = x
		f.add(-x, active)
		if prev != 0 {
			f.add(-prev, -x)
		}
		if i+1 < count {
			next := f.variable()
			f.add(-x, next)
			if prev != 0 {
				f.add(-prev, next)
			}
			prev = next
		}
	}
	f.add(append([]int{-active}, xs...)...)
	return xs
}

func (f *formula) validate(model []int8) error {
	if len(model) != f.vars+1 {
		return fmt.Errorf("solver model has wrong length")
	}
	for _, v := range model[1:] {
		if v != 1 && v != -1 {
			return fmt.Errorf("incomplete SAT model")
		}
	}
	satisfied := false
	for _, lit := range f.data {
		switch {
		case lit == 0:
			if !satisfied {
				return fmt.Errorf("solver model violates a CNF clause")
			}
			satisfied = false
		case lit > 0:
			satisfied = satisfied || model[lit] > 0
		default:
			satisfied = satisfied || model[-lit] < 0
		}
	}
	return nil
}

type layer struct {
	active   int
	op, a, b []int
}

type encoding struct {
	formula
	n, one int
	gates  []layer
}

// Force a comparison guard when two one-hot selectors agree. Every consumer
// uses the guard negatively, so other assignments need no converse clauses.
func (f *formula) equalChoice(earlier, later []int) int {
	same := f.variable()
	for i, x := range earlier {
		f.add(-x, -later[i], same)
	}
	return same
}

// If guard holds, the chosen later index is at least the earlier index.
// A zero guard denotes an unconditional comparison.
func (f *formula) ordered(earlier, later []int, guard int) {
	for i := 0; i+1 < len(earlier); i++ {
		clause := []int{-later[i]}
		if guard != 0 {
			clause = append(clause, -guard)
		}
		f.add(append(clause, earlier[:i+1]...)...)
	}
}

// Combining a gate with one of its own operands yields an existing signal
// or a constant. Removing the redundant gate preserves the requested budget.
func (f *formula) excludeReapplications(later, earlier layer, wire int) {
	if f.omitPruning || f.err != nil {
		return
	}
	if len(earlier.a) > (maxCNFEntries-len(f.data))/8 {
		f.discardPruning()
		return
	}
	start := len(f.data)
	for w, a := range earlier.a {
		f.add(-later.b[wire], -later.a[w], -a)
		f.add(-later.b[wire], -later.a[w], -earlier.b[w])
	}
	f.pruning = append(f.pruning, clauseSpan{start, len(f.data)})
}

// atMost constrains at most limit of vars to be true using a Sinz sequential
// counter (or unit clauses when limit == 0). Negative or non-binding limits
// add no clauses.
func (f *formula) atMost(vars []int, limit int) {
	n := len(vars)
	if limit < 0 || limit >= n {
		return
	}
	if limit == 0 {
		for _, v := range vars {
			f.add(-v)
		}
		return
	}
	s := make([][]int, n-1)
	for i := range s {
		s[i] = make([]int, limit)
		for j := range s[i] {
			s[i][j] = f.variable()
		}
	}
	f.add(-vars[0], s[0][0])
	for j := 1; j < limit; j++ {
		f.add(-s[0][j])
	}
	for i := 1; i < n-1; i++ {
		f.add(-vars[i], s[i][0])
		f.add(-s[i-1][0], s[i][0])
		for j := 1; j < limit; j++ {
			f.add(-vars[i], -s[i-1][j-1], s[i][j])
			f.add(-s[i-1][j], s[i][j])
		}
		f.add(-vars[i], -s[i-1][limit-1])
	}
	f.add(-vars[n-1], -s[n-2][limit-1])
}

func (e *encoding) capNot(limit int) {
	notVars := make([]int, len(e.gates))
	for i, g := range e.gates {
		notVars[i] = g.op[2]
	}
	e.atMost(notVars, limit)
}

func topology(ctx context.Context, n, k, minimum int, pruneReapplications bool) (*encoding, error) {
	if k > maxCNFEntries/12 {
		return nil, fmt.Errorf("gate bound exceeds CNF storage budget")
	}
	e := &encoding{n: n, formula: formula{omitPruning: !pruneReapplications}}
	e.one = e.variable()
	e.add(e.one)
	for i := 0; i < k; i++ {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		g := layer{active: e.variable()}
		if i < minimum {
			e.add(g.active)
		}
		if i > 0 {
			e.add(-g.active, e.gates[i-1].active)
		}
		g.op = e.choice(g.active, 3) // AND, OR, NOT
		g.a = e.choice(g.active, n+i)
		g.b = e.choice(g.active, n+i)
		e.ordered(g.a, g.b, 0)
		for w := range g.a {
			// A binary gate reads two distinct ordered operands. A NOT
			// selects the same operand twice internally and emits just one.
			e.add(-g.op[2], -g.a[w], g.b[w])
			e.add(-g.a[w], -g.b[w], g.op[2])
		}
		for j, h := range e.gates {
			e.add(-g.op[2], -g.a[n+j], -h.op[2])
			e.excludeReapplications(g, h, n+j)
			a := e.equalChoice(h.a, g.a)
			b := e.equalChoice(h.b, g.b)
			for op := range g.op {
				e.add(-a, -b, -h.op[op], -g.op[op])
			}
			if j+1 == i {
				// In a lexicographically least topological order, keys
				// (larger operand, smaller operand, operation) increase.
				// A dependent next gate already has a larger operand.
				e.ordered(h.b, g.b, 0)
				e.ordered(h.a, g.a, b)
				for prev := range h.op {
					for next := 0; next < prev; next++ {
						e.add(-a, -b, -h.op[prev], -g.op[next])
					}
				}
			}
		}
		e.gates = append(e.gates, g)
		if e.err != nil {
			return nil, e.err
		}
	}
	for i := 0; i+1 < len(e.gates); i++ {
		used := []int{-e.gates[i+1].active}
		for _, later := range e.gates[i+1:] {
			used = append(used, later.a[n+i], later.b[n+i])
		}
		e.add(used...)
	}
	return e, e.err
}

func (e *encoding) addRow(spec specification, x int) error {
	want := spec.labels[x]
	w := make([]int, e.n, e.n+len(e.gates))
	for i := range w {
		w[i] = -e.one
		if spec.bit(x, i) {
			w[i] = e.one
		}
	}
	for i, g := range e.gates {
		a, b, o := e.variable(), e.variable(), e.variable()
		for j, v := range w {
			e.add(-g.a[j], -a, v)
			e.add(-g.a[j], a, -v)
			e.add(-g.b[j], -b, v)
			e.add(-g.b[j], b, -v)
		}
		e.add(-g.op[0], -o, a)
		e.add(-g.op[0], -o, b)
		e.add(-g.op[0], o, -a, -b)
		e.add(-g.op[1], o, -a)
		e.add(-g.op[1], o, -b)
		e.add(-g.op[1], -o, a, b)
		e.add(-g.op[2], -o, -a)
		e.add(-g.op[2], o, a)
		w = append(w, o)
		if !want {
			o = -o
		}
		if i+1 == len(e.gates) {
			e.add(-g.active, o)
		} else {
			e.add(-g.active, e.gates[i+1].active, o)
		}
	}
	return e.err
}

func (e *encoding) decode(model []int8) circuit {
	selected := func(bits []int) int {
		for i, v := range bits {
			if model[v] > 0 {
				return i
			}
		}
		panic("invalid selection in validated active gate")
	}
	var c circuit
	for _, g := range e.gates {
		if model[g.active] < 0 {
			break
		}
		op := [...]string{"and", "or", "not"}[selected(g.op)]
		c.gates = append(c.gates, gate{op, selected(g.a), selected(g.b)})
	}
	c.output = e.n + len(c.gates) - 1
	return c
}
