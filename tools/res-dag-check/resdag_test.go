package main

import (
	"bytes"
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestPHP43Abstract12LiftPositiveAndNegativeControls(t *testing.T) {
	if err := VerifyPHP43BoxWitness(PHP43Abstract12); err != nil {
		t.Fatalf("VerifyPHP43BoxWitness(PHP43Abstract12) failed: %v", err)
	}

	// Positive replay: PHP(4,3) Abstract12 lifts to a verified ordinary-resolution refutation.
	spec, err := LiftPHP43BoxToResolution(PHP43Abstract12, 0)
	if err != nil {
		t.Fatalf("LiftPHP43BoxToResolution failed: %v", err)
	}
	rep, err := VerifyResolutionDAG(spec)
	if err != nil {
		t.Fatalf("VerifyResolutionDAG failed on PHP(4,3) lift: %v", err)
	}
	if !rep.Refutation || !rep.WithinCap || rep.Axioms != 22 || rep.Inferences != 36 || rep.TotalLines != 58 {
		t.Fatalf("unexpected PHP(4,3) report (want 22 axioms + 36 inferences = 58 lines): %+v", rep)
	}

	// Positive replay: exact cap 58 passes with exit 0.
	var stdout, stderr bytes.Buffer
	if code := run([]string{"-php43", "-max-lines", "58", "-format", "json"}, &stdout, &stderr); code != 0 {
		t.Fatalf("expected exit 0 for exact cap 58, got %d (out=%s err=%s)", code, stdout.String(), stderr.String())
	}

	// Negative control: cap 55 must fail closed with exit 1.
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-php43", "-max-lines", "55"}, &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 for negative control cap 55, got %d (out=%s err=%s)", code, stdout.String(), stderr.String())
	}

	// Uncapped -php43 passes with exit 0 and valid JSON.
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-php43", "-format", "json"}, &stdout, &stderr); code != 0 {
		t.Fatalf("uncapped -php43 failed with %d: %s", code, stderr.String())
	}
	var got ResReport
	if err := json.Unmarshal(stdout.Bytes(), &got); err != nil {
		t.Fatalf("invalid JSON: %v", err)
	}
	if !got.Refutation || !got.WithinCap || got.TotalLines != rep.TotalLines {
		t.Fatalf("unexpected JSON report: %+v", got)
	}
}

func TestResolutionDAGSmallPositiveAndFailClosedControls(t *testing.T) {
	// Small 7-line refutation of (x1 ∨ x2), (¬x1 ∨ x2), (x1 ∨ ¬x2), (¬x1 ∨ ¬x2).
	small := ResSpec{
		Name: "small-unsat-2var",
		Axioms: [][]int{
			{1, 2},
			{-1, 2},
			{1, -2},
			{-1, -2},
		},
		Steps: []ResStep{
			{PosParent: 0, NegParent: 1, Pivot: 1, Clause: []int{2}},
			{PosParent: 2, NegParent: 3, Pivot: 1, Clause: []int{-2}},
			{PosParent: 4, NegParent: 5, Pivot: 2, Clause: []int{}},
		},
		MaxLines: 7,
	}
	rep, err := VerifyResolutionDAG(small)
	if err != nil || !rep.Refutation || !rep.WithinCap || rep.TotalLines != 7 || rep.Inferences != 3 {
		t.Fatalf("small positive refutation failed: rep=%+v err=%v", rep, err)
	}

	// File CLI check + symlink refusal.
	dir := t.TempDir()
	specPath := filepath.Join(dir, "small.json")
	raw, _ := json.Marshal(small)
	if err := os.WriteFile(specPath, raw, 0o644); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if code := run([]string{"-file", specPath, "-max-lines", "7"}, &stdout, &stderr); code != 0 {
		t.Fatalf("expected exit 0 on small.json, got %d (%s)", code, stderr.String())
	}
	// Exceeding -max-inferences fails closed with exit 1.
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-file", specPath, "-max-inferences", "2"}, &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 on exceeded -max-inferences, got %d", code)
	}
	// Symlink input fails closed with exit 2.
	symPath := filepath.Join(dir, "sym.json")
	if err := os.Symlink(specPath, symPath); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-file", symPath}, &stdout, &stderr); code != 2 {
		t.Fatalf("expected exit 2 on symlink -file, got %d (%s)", code, stderr.String())
	}

	// Negative DAG controls: cyclic/forward parent, wrong resolvent, missing empty clause, invalid box step.
	badSpecs := []ResSpec{
		{Axioms: [][]int{{1}, {-1}}, Steps: []ResStep{{PosParent: 0, NegParent: 2, Pivot: 1, Clause: []int{}}}},
		{Axioms: [][]int{{1, 2}, {-1}}, Steps: []ResStep{{PosParent: 0, NegParent: 1, Pivot: 1, Clause: []int{}}}},
		{Axioms: [][]int{{1, 2}, {-1}}, Steps: []ResStep{{PosParent: 0, NegParent: 1, Pivot: 1, Clause: []int{2}}}},
	}
	for i, bs := range badSpecs {
		if _, err := VerifyResolutionDAG(bs); err == nil {
			t.Fatalf("badSpec[%d] expected error, got nil", i)
		}
	}
	badBox := append([]BoxStep(nil), PHP43Abstract12...)
	badBox[0].Out = 999
	if err := VerifyPHP43BoxWitness(badBox); err == nil || !strings.Contains(err.Error(), "!= expected") {
		t.Fatalf("expected mutated box witness error, got %v", err)
	}

	// math.MinInt literal and negative LiftPHP43BoxToResolution maxLines fail closed.
	if _, err := VerifyResolutionDAG(ResSpec{Axioms: [][]int{{math.MinInt}, {1}}}); err == nil {
		t.Fatal("expected math.MinInt literal to fail closed")
	}
	if _, err := LiftPHP43BoxToResolution(PHP43Abstract12, -1); err == nil {
		t.Fatal("expected negative maxLines in LiftPHP43BoxToResolution to fail closed")
	}

	// Unknown JSON fields, trailing garbage, negative JSON caps (even with CLI -max-lines), and directory input exit 2.
	unknownPath := filepath.Join(dir, "unknown.json")
	if err := os.WriteFile(unknownPath, []byte(`{"axioms":[[1],[-1]],"steps":[{"pos_parent":0,"neg_parent":1,"pivot":1,"clause":[]}],"maxLines":1}`), 0o644); err != nil {
		t.Fatal(err)
	}
	trailingPath := filepath.Join(dir, "trailing.json")
	if err := os.WriteFile(trailingPath, append(append([]byte(nil), raw...), []byte(` {"extra":1}`)...), 0o644); err != nil {
		t.Fatal(err)
	}
	negCapPath := filepath.Join(dir, "negcap.json")
	if err := os.WriteFile(negCapPath, []byte(`{"axioms":[[1],[-1]],"steps":[{"pos_parent":0,"neg_parent":1,"pivot":1,"clause":[]}],"max_lines":-1}`), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, badFileArgs := range [][]string{
		{"-file", unknownPath},
		{"-file", trailingPath},
		{"-file", negCapPath},
		{"-file", negCapPath, "-max-lines", "10"},
		{"-file", dir},
	} {
		stdout.Reset()
		stderr.Reset()
		if c := run(badFileArgs, &stdout, &stderr); c != 2 {
			t.Fatalf("expected exit 2 for %v, got %d (%s)", badFileArgs, c, stderr.String())
		}
	}

	// Invalid CLI flags fail closed with exit 2.
	for _, badArgs := range [][]string{
		{},
		{"-php43", "-file", specPath},
		{"-php43", "-max-lines", "-1"},
		{"-php43", "-max-inferences", "-1"},
		{"-php43", "-format", "yaml"},
	} {
		stdout.Reset()
		stderr.Reset()
		if c := run(badArgs, &stdout, &stderr); c != 2 {
			t.Fatalf("expected exit 2 for %v, got %d (%s)", badArgs, c, stderr.String())
		}
	}
}

func TestRejectNullClausesAndDuplicateKeysExit2(t *testing.T) {
	dir := t.TempDir()
	cases := []struct {
		name string
		body string
	}{
		{
			name: "null axiom element",
			body: `{"axioms":[null]}`,
		},
		{
			name: "null axioms field",
			body: `{"axioms":null,"steps":[]}`,
		},
		{
			name: "null step clause",
			body: `{"axioms":[[1],[-1]],"steps":[{"pos_parent":0,"neg_parent":1,"pivot":1,"clause":null}]}`,
		},
		{
			name: "missing step clause",
			body: `{"axioms":[[1],[-1]],"steps":[{"pos_parent":0,"neg_parent":1,"pivot":1}]}`,
		},
		{
			name: "null step element",
			body: `{"axioms":[[1],[-1]],"steps":[null]}`,
		},
		{
			name: "duplicate top-level key",
			body: `{"axioms":[[1],[-1]],"axioms":[[1],[-1]],"steps":[{"pos_parent":0,"neg_parent":1,"pivot":1,"clause":[]}]}`,
		},
		{
			name: "duplicate nested step key",
			body: `{"axioms":[[1],[-1]],"steps":[{"pos_parent":0,"neg_parent":1,"pivot":1,"clause":[2],"clause":[]}]}`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(dir, strings.ReplaceAll(tc.name, " ", "_")+".json")
			if err := os.WriteFile(p, []byte(tc.body), 0o644); err != nil {
				t.Fatal(err)
			}
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-file", p}, &stdout, &stderr); code != 2 {
				t.Fatalf("case %q: expected exit 2, got %d (stdout=%q stderr=%q)", tc.name, code, stdout.String(), stderr.String())
			}
		})
	}

	// Direct API calls with nil clauses also fail closed.
	if _, err := VerifyResolutionDAG(ResSpec{Axioms: [][]int{nil}}); err == nil {
		t.Fatal("expected VerifyResolutionDAG to reject nil axiom clause")
	}
	if _, err := VerifyResolutionDAG(ResSpec{
		Axioms: [][]int{{1}, {-1}},
		Steps:  []ResStep{{PosParent: 0, NegParent: 1, Pivot: 1, Clause: nil}},
	}); err == nil {
		t.Fatal("expected VerifyResolutionDAG to reject nil step clause")
	}
}
