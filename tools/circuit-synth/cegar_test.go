package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

// A small, independent DPLL solver lets CI exercise the actual encoder and
// CEGAR loop without installing CaDiCaL. No circuit rules enter this solver.
func smallSAT(ctx context.Context, f *formula) ([]int8, bool, error) {
	clauses := make([][]int, 0, f.clauses)
	start := 0
	for i, x := range f.data {
		if x == 0 {
			clauses = append(clauses, f.data[start:i])
			start = i + 1
		}
	}
	var search func([]int8) []int8
	search = func(values []int8) []int8 {
		for {
			changed, choice, shortest := false, 0, f.vars+1
			for _, c := range clauses {
				sat, open, last := false, 0, 0
				for _, lit := range c {
					index := lit
					polarity := int8(1)
					if index < 0 {
						index, polarity = -index, -1
					}
					switch values[index] {
					case polarity:
						sat = true
					case 0:
						open++
						last = lit
					}
				}
				if sat {
					continue
				}
				switch open {
				case 0:
					return nil
				case 1:
					if last > 0 {
						values[last] = 1
					} else {
						values[-last] = -1
					}
					changed = true
				default:
					if open < shortest {
						choice, shortest = last, open
					}
				}
			}
			if changed {
				continue
			}
			if choice == 0 {
				for i, v := range values {
					if v == 0 {
						values[i] = -1
					}
				}
				return values
			}
			if choice < 0 {
				choice = -choice
			}
			other := append([]int8(nil), values...)
			values[choice], other[choice] = 1, -1
			if m := search(values); m != nil {
				return m
			}
			return search(other)
		}
	}
	model := search(make([]int8, f.vars+1))
	return model, model != nil, ctx.Err()
}

// Compute minimum sizes by raw enumeration of scalar gate semantics,
// including nullary gates, copies, ignored NOT operands and old outputs.
// Coalesce identical next truth values, which leave identical continuations.
func rawMinima(n, bound int) map[int]int {
	rows := 1 << n
	all := 1<<rows - 1
	wires := make([]int, n)
	minimum := map[int]int{0: 0}
	for i := range wires {
		for x := 0; x < rows; x++ {
			wires[i] |= (x >> i & 1) << x
		}
		minimum[wires[i]] = 0
	}
	var visit func([]int, int)
	visit = func(ws []int, depth int) {
		if depth > bound {
			return
		}
		values := map[int]bool{0: true, all: true}
		for _, a := range ws {
			values[a], values[all^a] = true, true
			for _, b := range ws {
				values[a&b], values[a|b] = true, true
			}
		}
		for v := range values {
			if old, ok := minimum[v]; !ok || depth < old {
				minimum[v] = depth
			}
			visit(append(ws, v), depth+1)
		}
	}
	visit(wires, 1)
	return minimum
}

func asTable(mask, n int) []bool {
	truth := make([]bool, 1<<n)
	for x := range truth {
		truth[x] = mask>>x&1 != 0
	}
	return truth
}

func TestCEGARAgainstRawCircuitEnumeration(t *testing.T) {
	for _, tc := range []struct{ n, bound int }{{0, 1}, {1, 2}, {2, 4}, {3, 2}} {
		minimum := rawMinima(tc.n, tc.bound)
		for mask := 0; mask < 1<<(1<<tc.n); mask++ {
			truth := asTable(mask, tc.n)
			size, known := minimum[mask]
			for k := 0; k <= tc.bound; k++ {
				r, err := synthesize(context.Background(), specification{n: tc.n, labels: truth}, k, searchOptions{}, smallSAT)
				if err != nil || r.sat != (known && size <= k) {
					t.Fatalf("n=%d mask=%d k=%d: %+v, %v; oracle size=%d known=%t", tc.n, mask, k, r, err, size, known)
				}
				if r.sat {
					x, err := (specification{n: tc.n, labels: truth}).counterexample(context.Background(), k, r.c)
					if err != nil || x >= 0 {
						t.Fatal("invalid circuit", r.c, x, err)
					}
				}
			}
		}
	}
}

func TestCEGARRefinesAndRejectsBrokenSolvers(t *testing.T) {
	// A too-small circuit can fit the initial subset for XOR, so
	// this run forces refinement on an unseen input.
	truth := asTable(6, 2)
	r, err := synthesize(context.Background(), specification{n: 2, labels: truth}, 3, searchOptions{}, smallSAT)
	if err != nil || r.sat || r.calls < 2 || r.rows != 4 {
		t.Fatalf("unexpected refinement: %+v, %v", r, err)
	}
	for _, bad := range []solveFunc{
		func(context.Context, *formula) ([]int8, bool, error) { return nil, false, errors.New("timeout") },
		func(context.Context, *formula) ([]int8, bool, error) { return []int8{0}, true, nil },
		func(_ context.Context, f *formula) ([]int8, bool, error) {
			m := make([]int8, f.vars+1)
			for i := range m {
				m[i] = -1
			}
			return m, true, nil
		},
	} {
		if r, err := synthesize(context.Background(), specification{n: 2, labels: truth}, 4, searchOptions{}, bad); err == nil || r.sat {
			t.Fatalf("bad solver was conclusive: %+v %v", r, err)
		}
	}
}

func TestBoundMayHaveInactiveSuffix(t *testing.T) {
	// Force all slots after the first inactive. Padding with compulsory
	// distinct/live gates can incorrectly reject a smaller valid circuit.
	e, err := topology(context.Background(), 2, 5, 1, false)
	if err != nil {
		t.Fatal(err)
	}
	e.add(-e.gates[1].active)
	spec := specification{n: 2, labels: asTable(8, 2)}
	for x := range spec.labels {
		if err := e.addRow(spec, x); err != nil {
			t.Fatal(err)
		}
	}
	model, sat, err := smallSAT(context.Background(), &e.formula)
	if err != nil || !sat || e.validate(model) != nil {
		t.Fatalf("one-gate AND with five slots: %v %v", sat, err)
	}
	if got := e.decode(model).lean(); got != "⟨[⟨.and, [0, 1]⟩], 2⟩" {
		t.Fatal(got)
	}
}

func TestSolverProtocol(t *testing.T) {
	for _, tc := range []struct {
		exit       int
		text       string
		sat, valid bool
	}{
		{10, "s SATISFIABLE\nv 1 -2\nv 3 0\n", true, true},
		{20, "s UNSATISFIABLE\n", false, true},
		{0, "s UNKNOWN\n", false, false}, {20, "s SATISFIABLE\n", false, false},
		{10, "s SATISFIABLE\nv 1 -1 0\n", false, false},
		{10, "s SATISFIABLE\nv 4 0\n", false, false},
		{10, "s SATISFIABLE\nv 1\n", false, false},
		{20, "s UNSATISFIABLE\ns SATISFIABLE\n", false, false},
		{20, "s UNSATISFIABLE\nv 1 0\n", false, false},
	} {
		_, sat, err := readAnswer(strings.NewReader(tc.text), tc.exit, 3)
		if (err == nil) != tc.valid || sat != tc.sat {
			t.Error(tc, sat, err)
		}
	}
}

func TestCommand(t *testing.T) {
	for _, tc := range []struct {
		text            string
		k, code         int
		literal, status string
	}{
		{"0", 0, 0, "⟨[], 0⟩", "SAT"}, {"1", 0, 1, "", "UNSAT"},
		{"11", 1, 0, "⟨[⟨.and, []⟩], 1⟩", "SAT"}, {"0\n1\n", 0, 0, "⟨[], 0⟩", "SAT"},
		{"0001", 1, 0, "⟨[⟨.and, [0, 1]⟩], 2⟩", "SAT"},
		{"0110", 4, 2, "", "UNKNOWN"}, {"001", 2, 2, "", "power of two"},
		{"00X1", 1, 2, "", "invalid byte"},
	} {
		var out, log strings.Builder
		code := run([]string{"-k", fmt.Sprint(tc.k), "-solver", "/missing-cadical-fixture", "-"}, strings.NewReader(tc.text), &out, &log)
		if code != tc.code || strings.TrimSpace(out.String()) != tc.literal || !strings.Contains(log.String(), tc.status) {
			t.Errorf("%q k=%d: code=%d out=%q stderr=%q", tc.text, tc.k, code, out.String(), log.String())
		}
	}
}

func TestLimitsRemainUnknown(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	xor := asTable(6, 2)
	if _, err := synthesize(ctx, specification{n: 2, labels: xor}, 4, searchOptions{}, smallSAT); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled search: %v", err)
	}
	if _, err := synthesize(context.Background(), specification{n: 2, labels: xor}, maxCNFEntries, searchOptions{}, smallSAT); err == nil {
		t.Fatal("oversized encoding produced a decision")
	}
}

func TestBundledCadicalAgainstRawOracle(t *testing.T) {
	path, err := exec.LookPath("cadical")
	if err != nil {
		t.Skip("CaDiCaL is optional for the portable test suite")
	}
	minimum := rawMinima(2, 4)
	for mask := 0; mask < 16; mask++ {
		k := minimum[mask]
		for bound := max(0, k-1); bound <= k; bound++ {
			r, err := synthesize(context.Background(), specification{n: 2, labels: asTable(mask, 2)}, bound, searchOptions{pruneReapplications: true}, cadical(path))
			if err != nil || r.sat != (bound == k) {
				t.Fatalf("mask %d bound %d: %+v, %v", mask, bound, r, err)
			}
		}
	}
}

func TestDelayedContradictorySolverOutput(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("fixture uses a POSIX shell wrapper")
	}
	path := filepath.Join(t.TempDir(), "solver")
	script := "#!/bin/sh\necho 's UNSATISFIABLE'\n(sleep 0.75; echo 's SATISFIABLE') &\nexit 20\n"
	if err := os.WriteFile(path, []byte(script), 0755); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ timeout, want string }{{"5s", "ambiguous"}, {"100ms", "deadline exceeded"}} {
		var out, log strings.Builder
		code := run([]string{"-no-graph", "-k", "4", "-solver", path, "-timeout", tc.timeout, "-"}, strings.NewReader("0110"), &out, &log)
		if code != 2 || out.Len() != 0 || !strings.Contains(log.String(), "UNKNOWN") || !strings.Contains(log.String(), tc.want) {
			t.Fatalf("timeout=%s code=%d out=%q stderr=%q", tc.timeout, code, out.String(), log.String())
		}
	}
}
func TestReapplicationPruningAndReclaim(t *testing.T) {
	var f formula
	f.add(1)
	early := layer{a: []int{2, 3}, b: []int{4, 5}}
	late := layer{a: []int{6, 7, 8}, b: []int{9, 10, 11}}
	f.excludeReapplications(late, early, 2)
	want := []int{1, 0, -11, -6, -2, 0, -11, -6, -4, 0, -11, -7, -3, 0, -11, -7, -5, 0}
	if !slices.Equal(f.data, want) || f.clauses != 5 {
		t.Fatalf("pruned CNF %v, %d clauses", f.data, f.clauses)
	}
	f.add(12, -2)
	f.excludeReapplications(late, early, 2)
	f.add(-10)
	f.discardPruning()
	f.excludeReapplications(late, early, 2)
	if !slices.Equal(f.data, []int{1, 0, 12, -2, 0, -10, 0}) || f.clauses != 3 || f.err != nil {
		t.Fatalf("mandatory clauses changed after reclaim: %v, count %d, error %v", f.data, f.clauses, f.err)
	}
}

func TestRequiredClauseCanUsePruningStorage(t *testing.T) {
	f := formula{data: make([]int, maxCNFEntries), clauses: maxCNFEntries - 3,
		pruning: []clauseSpan{{0, 4}}}
	copy(f.data, []int{-1, -2, -3, 0})
	f.add(3, -4, 5)
	if f.err != nil || !f.omitPruning || len(f.data) != maxCNFEntries || f.clauses != maxCNFEntries-3 {
		t.Fatalf("could not recover optional space at the limit: entries=%d clauses=%d error=%v", len(f.data), f.clauses, f.err)
	}
	if !slices.Equal(f.data[len(f.data)-4:], []int{3, -4, 5, 0}) {
		t.Fatal("required clause missing")
	}
	f.add(6)
	if f.err == nil {
		t.Fatal("mandatory clauses exceeded the global limit")
	}
}
