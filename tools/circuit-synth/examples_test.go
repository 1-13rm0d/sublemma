package main

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

func TestPromiseMatchesMinimalDenseCompletion(t *testing.T) {
	const n = 2
	mins := rawMinima(n, 4)
	// The independent raw enumerator covers all 16 total two-input functions.
	// Every nonempty partial specification is one of their restrictions.
	for partial := 1; partial < 81; partial++ {
		var s specification
		s.n = n
		var care, ones int
		for row, digits := 0, partial; row < 4; row, digits = row+1, digits/3 {
			label := digits % 3
			if label == 0 {
				continue
			}
			care |= 1 << row
			if label == 2 {
				ones |= 1 << row
			}
			s.inputs = append(s.inputs, fmt.Sprintf("%d%d", row&1, row>>1))
			s.labels = append(s.labels, label == 2)
		}
		want := 5
		for mask, size := range mins {
			if mask&care == ones {
				want = min(want, size)
			}
		}
		for k := 0; k <= 4; k++ {
			r, err := synthesize(context.Background(), s, k, searchOptions{graph: true}, smallSAT)
			if err != nil || r.sat != (want <= k) {
				t.Fatalf("partial=%d k=%d min=%d result=%+v err=%v", partial, k, want, r, err)
			}
			if r.sat {
				if x, e := s.counterexample(context.Background(), k, r.c); x >= 0 || e != nil {
					t.Fatalf("witness failed row %d: %v", x, e)
				}
			}
		}
	}
}
func TestExamplesCommandReadsWireZeroFirst(t *testing.T) {
	input := "10 1\n01 0\n10 1\n"
	var out, log strings.Builder
	if code := run([]string{"-examples", "-k", "0", "-"}, strings.NewReader(input), &out, &log); code != 0 || out.String() != "⟨[], 0⟩\n" || !strings.Contains(log.String(), "verified=2") {
		t.Fatalf("%d %s %s", code, out.String(), log.String())
	}
}
func TestWidePromiseAndInputErrors(t *testing.T) {
	var s strings.Builder
	for x := 0; x < 4; x++ {
		w := []byte(strings.Repeat("0", 256))
		if x&1 != 0 {
			w[130] = '1'
		}
		if x&2 != 0 {
			w[150] = '1'
		}
		fmt.Fprintf(&s, "%s %d\n", w, (x&1)*(x>>1))
	}
	spec, err := readExamples(strings.NewReader(s.String()))
	if err != nil {
		t.Fatal(err)
	}
	if !spec.bit(1, 130) || spec.bit(1, 150) || !spec.bit(2, 150) {
		t.Fatal("wide wire order")
	}
	// Replay an explicit witness and a one-wire mutation on the same assignments.
	c := circuit{[]gate{{"and", 130, 150}}, 256}
	if x, e := spec.counterexample(context.Background(), 1, c); e != nil || x >= 0 {
		t.Fatalf("correct witness: %d %v", x, e)
	}
	c.gates[0].b = 149
	if x, e := spec.counterexample(context.Background(), 1, c); e != nil || x != 3 {
		t.Fatalf("mutant: %d %v", x, e)
	}
	for _, raw := range []string{"", "10 2", "01 1\n1 0", "xx 1", "01 1\n01 0", "10 1 0", strings.Repeat("1", maxExampleWidth+1) + " 0"} {
		if _, e := readExamples(strings.NewReader(raw)); e == nil {
			t.Fatalf("accepted malformed input %q", raw)
		}
	}
}

func TestExamplePhysicalLineLimit(t *testing.T) {
	input := strings.Repeat(" ", maxExampleLineBytes-1) + "\n10 1\n"
	if _, err := readExamples(strings.NewReader(input)); err != nil {
		t.Fatal(err)
	}
	input = " " + input
	if _, err := readExamples(strings.NewReader(input)); err == nil {
		t.Fatal("accepted an overlong physical line")
	}
}
