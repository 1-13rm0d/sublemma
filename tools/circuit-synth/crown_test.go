package main

import (
	"context"
	"os/exec"
	"strings"
	"testing"
)

// crown6Rows builds the 16-row six-selector crown control from Issue #404:
// row r and column c range over 0..3; r < 3 sets wire r, c < 3 sets wire 3+c,
// index 3 sets no bit in that half, and output is (869 >> (4*r + c)) & 1
// (active row masks [5, 6, 3] with dummy zero row and column).
func crown6Rows() string {
	var b strings.Builder
	const mask = 869
	for r := 0; r < 4; r++ {
		for c := 0; c < 4; c++ {
			for i := 0; i < 3; i++ {
				if i == r {
					b.WriteByte('1')
				} else {
					b.WriteByte('0')
				}
			}
			for i := 0; i < 3; i++ {
				if i == c {
					b.WriteByte('1')
				} else {
					b.WriteByte('0')
				}
			}
			b.WriteByte(' ')
			if (mask>>(4*r+c))&1 == 1 {
				b.WriteByte('1')
			} else {
				b.WriteByte('0')
			}
			b.WriteByte('\n')
		}
	}
	return b.String()
}

func TestCrown6MonotoneControl(t *testing.T) {
	rows := crown6Rows()
	spec, err := readExamples(strings.NewReader(rows))
	if err != nil {
		t.Fatalf("readExamples: %v", err)
	}
	if spec.n != 6 || len(spec.labels) != 16 {
		t.Fatalf("got n=%d rows=%d, want n=6 rows=16", spec.n, len(spec.labels))
	}

	// Positive control: 7-gate monotone AND/OR DAG with gate sharing on wires 6 and 7.
	witness := circuit{
		gates: []gate{
			{"or", 0, 4},  // wire 6
			{"or", 2, 5},  // wire 7
			{"and", 6, 7}, // wire 8 (shares wires 6, 7)
			{"or", 6, 7},  // wire 9 (shares wires 6, 7)
			{"or", 1, 8},  // wire 10
			{"or", 3, 10}, // wire 11
			{"and", 9, 11},
		},
		output: 12,
	}
	if witness.notCount() != 0 {
		t.Fatalf("expected monotone witness (0 NOT gates), got %d", witness.notCount())
	}
	ctx := context.Background()
	if bad, err := spec.counterexample(ctx, 7, witness); err != nil || bad >= 0 {
		t.Fatalf("7-gate crown witness failed replay: bad=%d err=%v", bad, err)
	}

	// Negative control: truncating the witness to 6 gates (output wire 11) must disagree.
	truncated := circuit{
		gates:  witness.gates[:6],
		output: 11,
	}
	if bad, err := spec.counterexample(ctx, 6, truncated); err != nil || bad < 0 {
		t.Fatalf("expected truncated 6-gate circuit to fail on crown table, got bad=%d err=%v", bad, err)
	}

	// Pre-solver support bound: all 6 selectors are essential, so k=4 is excluded pre-solver
	// (support=6 => minimum 5 gates).
	var out, log strings.Builder
	code := run([]string{"-examples", "-no-graph", "-k", "4", "-max-not", "0", "-"}, strings.NewReader(rows), &out, &log)
	if code != 1 || !strings.Contains(log.String(), "UNSAT bound=4 max_not=0 method=support") {
		t.Fatalf("k=4 support bound: code=%d out=%q log=%q", code, out.String(), log.String())
	}
}

func TestCrown6MonotoneControlWithCadical(t *testing.T) {
	path, err := exec.LookPath("cadical")
	if err != nil {
		t.Skip("CaDiCaL is optional for the portable test suite")
	}
	rows := crown6Rows()

	var out, log strings.Builder
	code := run([]string{"-examples", "-no-graph", "-k", "7", "-max-not", "0", "-timeout", "70s", "-solver", path, "-"}, strings.NewReader(rows), &out, &log)
	if code != 0 || !strings.Contains(log.String(), "SAT gates=7 max_not=0 method=cegar") || !strings.Contains(log.String(), "verified=16") {
		t.Fatalf("crown k=7 max-not=0: code=%d out=%q log=%q", code, out.String(), log.String())
	}

	out.Reset()
	log.Reset()
	code = run([]string{"-examples", "-no-graph", "-k", "6", "-max-not", "0", "-timeout", "70s", "-solver", path, "-"}, strings.NewReader(rows), &out, &log)
	if code != 1 || !strings.Contains(log.String(), "UNSAT bound=6 max_not=0 method=cegar") {
		t.Fatalf("crown k=6 max-not=0: code=%d out=%q log=%q", code, out.String(), log.String())
	}
}
