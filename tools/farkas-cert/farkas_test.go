package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestParseStrictRat(t *testing.T) {
	for _, good := range []string{"0", "1", "-1", "42", "-3/7", "100/3"} {
		if _, err := parseStrictRat(good); err != nil {
			t.Errorf("parseStrictRat(%q) failed: %v", good, err)
		}
	}
	for _, bad := range []string{"", "01", "+1", "1.5", "1e3", "1/0", "1/-2", " 1", "1 ", "1/02", "abc"} {
		if _, err := parseStrictRat(bad); err == nil {
			t.Errorf("parseStrictRat(%q) should have failed", bad)
		}
	}
}

func TestVerifyInfeasibleExact(t *testing.T) {
	// x0 + x1 <= 1 and x0 + x1 >= 2 is infeasible with y = [1, -1].
	spec := Spec{
		Mode:    "infeasible",
		NumVars: 2,
		Constraints: []Constraint{
			{Kind: "le", Coeffs: []string{"1", "1"}, RHS: "1"},
			{Kind: "ge", Coeffs: []string{"1", "1"}, RHS: "2"},
		},
		Multipliers: []string{"1", "-1"},
	}
	vc, err := Verify(spec)
	if err != nil {
		t.Fatalf("Verify: %v", err)
	}
	if vc.Result.CombinedRHS != "-1" || vc.Result.ActiveRows != 2 {
		t.Fatalf("unexpected result: %+v", vc.Result)
	}
	lean := vc.EmitLean()
	for _, want := range []string{"import Mathlib", "namespace FarkasCert", "theorem infeasible_cert", ": False := by"} {
		if !strings.Contains(lean, want) {
			t.Errorf("emitted Lean missing %q", want)
		}
	}
	for _, forbid := range []string{"sorry", "native_decide", "axiom ", "admit"} {
		if strings.Contains(lean, forbid) {
			t.Errorf("emitted Lean contains forbidden token %q", forbid)
		}
	}
}

func TestVerifyInfeasibleNonnegVars(t *testing.T) {
	// With x0, x1 >= 0: 2*x0 + x1 <= -1/3 is infeasible with y = [1/2].
	spec := Spec{
		Mode:       "infeasible",
		NumVars:    2,
		NonnegVars: true,
		Constraints: []Constraint{
			{Kind: "le", Coeffs: []string{"2", "1"}, RHS: "-1/3"},
		},
		Multipliers: []string{"1/2"},
	}
	vc, err := Verify(spec)
	if err != nil {
		t.Fatalf("Verify: %v", err)
	}
	if vc.Result.CombinedRHS != "-1/6" {
		t.Fatalf("CombinedRHS = %s, want -1/6", vc.Result.CombinedRHS)
	}
	if !strings.Contains(vc.EmitLean(), "mul_nonneg") {
		t.Errorf("expected mul_nonneg in nonneg_vars Lean output")
	}
}

func TestVerifyBoundUBAndLB(t *testing.T) {
	// x0 + x1 = 3, x0 <= 2 -> x0 + 2*x1 >= 4 (lb) and 2*x0 + x1 <= 5 (ub).
	ub := Spec{
		Mode:    "bound",
		NumVars: 2,
		Constraints: []Constraint{
			{Kind: "eq", Coeffs: []string{"1", "1"}, RHS: "3"},
			{Kind: "le", Coeffs: []string{"1", "0"}, RHS: "2"},
		},
		Multipliers: []string{"1", "1"},
		Objective:   []string{"2", "1"},
		Sense:       "ub",
		Bound:       "5",
	}
	if _, err := Verify(ub); err != nil {
		t.Fatalf("Verify ub: %v", err)
	}

	lb := Spec{
		Mode:    "bound",
		NumVars: 2,
		Constraints: []Constraint{
			{Kind: "eq", Coeffs: []string{"1", "1"}, RHS: "3"},
			{Kind: "le", Coeffs: []string{"1", "0"}, RHS: "2"},
		},
		Multipliers: []string{"-2", "1"}, // (-2x0 - 2x1 <= -6) + (x0 <= 2) => -x0 - 2x1 <= -4 => x0 + 2x1 >= 4
		Objective:   []string{"1", "2"},
		Sense:       "lb",
		Bound:       "4",
	}
	vc, err := Verify(lb)
	if err != nil {
		t.Fatalf("Verify lb: %v", err)
	}
	if !strings.Contains(vc.EmitLean(), "≥ (4 : ℚ)") {
		t.Errorf("expected ≥ (4 : ℚ) in emitted Lean:\n%s", vc.EmitLean())
	}
}

func TestVerifyNegativeControls(t *testing.T) {
	cases := []struct {
		name string
		spec Spec
	}{
		{
			"bad_mode",
			Spec{Mode: "bogus", NumVars: 1, Constraints: []Constraint{{Kind: "le", Coeffs: []string{"1"}, RHS: "0"}}, Multipliers: []string{"1"}},
		},
		{
			"wrong_sign_le",
			Spec{Mode: "infeasible", NumVars: 1, Constraints: []Constraint{{Kind: "le", Coeffs: []string{"1"}, RHS: "1"}}, Multipliers: []string{"-1"}},
		},
		{
			"wrong_sign_ge",
			Spec{Mode: "infeasible", NumVars: 1, Constraints: []Constraint{{Kind: "ge", Coeffs: []string{"1"}, RHS: "1"}}, Multipliers: []string{"1"}},
		},
		{
			"zero_multipliers",
			Spec{Mode: "infeasible", NumVars: 1, Constraints: []Constraint{{Kind: "le", Coeffs: []string{"0"}, RHS: "-1"}}, Multipliers: []string{"0"}},
		},
		{
			"nonnegative_rhs",
			Spec{Mode: "infeasible", NumVars: 1, Constraints: []Constraint{{Kind: "le", Coeffs: []string{"0"}, RHS: "0"}}, Multipliers: []string{"1"}},
		},
		{
			"nonzero_residual_free_vars",
			Spec{Mode: "infeasible", NumVars: 1, Constraints: []Constraint{{Kind: "le", Coeffs: []string{"1"}, RHS: "-1"}}, Multipliers: []string{"1"}},
		},
		{
			"neg_residual_nonneg_vars",
			Spec{Mode: "infeasible", NumVars: 1, NonnegVars: true, Constraints: []Constraint{{Kind: "le", Coeffs: []string{"-1"}, RHS: "-1"}}, Multipliers: []string{"1"}},
		},
		{
			"ub_too_tight",
			Spec{
				Mode:        "bound",
				NumVars:     1,
				Constraints: []Constraint{{Kind: "le", Coeffs: []string{"1"}, RHS: "5"}},
				Multipliers: []string{"1"},
				Objective:   []string{"1"},
				Sense:       "ub",
				Bound:       "4",
			},
		},
		{
			"lb_too_tight",
			Spec{
				Mode:        "bound",
				NumVars:     1,
				Constraints: []Constraint{{Kind: "ge", Coeffs: []string{"1"}, RHS: "5"}},
				Multipliers: []string{"-1"},
				Objective:   []string{"1"},
				Sense:       "lb",
				Bound:       "6",
			},
		},
		{
			"bad_theorem_name",
			Spec{Mode: "infeasible", NumVars: 1, Constraints: []Constraint{{Kind: "le", Coeffs: []string{"0"}, RHS: "-1"}}, Multipliers: []string{"1"}, Theorem: "a.b"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := Verify(tc.spec); err == nil {
				t.Fatalf("expected Verify error for %s", tc.name)
			}
		})
	}
}

func TestCLINoClobberAndStrictJSON(t *testing.T) {
	dir := t.TempDir()
	emit := filepath.Join(dir, "cert.lean")
	specJSON := `{
		"mode": "infeasible",
		"num_vars": 2,
		"constraints": [
			{"kind": "le", "coeffs": ["1", "1"], "rhs": "1"},
			{"kind": "ge", "coeffs": ["1", "1"], "rhs": "2"}
		],
		"multipliers": ["1", "-1"]
	}`
	var out, errBuf bytes.Buffer
	if code := run([]string{"-spec", "-", "-emit", emit}, strings.NewReader(specJSON), &out, &errBuf); code != 0 {
		t.Fatalf("expected exit 0, got %d: %s", code, errBuf.String())
	}
	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatalf("decode JSON: %v", err)
	}
	if !res.OK || res.EmittedBytes == 0 {
		t.Fatalf("unexpected result: %+v", res)
	}
	if _, err := os.Stat(emit); err != nil {
		t.Fatalf("missing emitted file: %v", err)
	}
	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-spec", "-", "-emit", emit}, strings.NewReader(specJSON), &out, &errBuf); code != 2 {
		t.Fatalf("expected no-clobber exit 2, got %d", code)
	}
	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-spec", "-"}, strings.NewReader(`{"mode":"infeasible","bogus":1}`), &out, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 on unknown field, got %d", code)
	}
	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-spec", "-"}, strings.NewReader(specJSON+" {}"), &out, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 on trailing token, got %d", code)
	}
}
