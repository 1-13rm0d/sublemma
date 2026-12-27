package main

import (
	"bytes"
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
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

func exampleOptimal() Spec {
	return Spec{Mode: "optimal", NumVars: 1, Primal: []string{"3/2"}, Objective: []string{"1"},
		Constraints: []Constraint{{Kind: "le", Coeffs: []string{"2"}, RHS: "3"}}, Multipliers: []string{"1/2"}}
}

func TestOptimalLean(t *testing.T) {
	v, err := Verify(exampleOptimal())
	if err != nil {
		t.Fatal(err)
	}
	src := v.EmitLean()
	if src == "" {
		t.Fatal("empty Lean artifact")
	}
	if err := leanlex.LintArtifact(src, leanlex.LintOptions{RequireASCII: true, AllowDataDecls: true}); err != nil {
		t.Fatal(err)
	}
	leancore.Verify(t, "Optimal.lean", src)
	g := leancore.NewTamperGroup(src)
	for _, change := range [][2]string{
		{"primal : List Int := [3]", "primal : List Int := [2]"},
		{"dual : List Int := [1]", "dual : List Int := [0]"},
		{"[[2]]", "[[3]]"},
		{"rhs : List Int := [3]", "rhs : List Int := [2]"},
		{"obj : List Int := [1]", "obj : List Int := [2]"},
		{"integral : Bool := false", "integral : Bool := true"},
		{"scale : Int := 1", "scale : Int := 0"},
	} {
		g.AssertRejected(t, change[0], change[1])
	}
}

func TestReduction2764(t *testing.T) {
	s := Spec{Mode: "optimal", NumVars: 2, Primal: []string{"0", "0"}, Objective: []string{"1", "0"}, Multipliers: []string{"2", "1", "3"}}
	for _, row := range [][]string{{"2", "1"}, {"-3", "1"}, {"0", "-1"}} {
		s.Constraints = append(s.Constraints, Constraint{Kind: "le", Coeffs: row, RHS: "0"})
	}
	for _, tc := range []struct {
		mode             string
		active           int
		integral, revert bool
		want             string
	}{
		{"optimal", 2, false, false, "1/2 0 1/2"},
		{"optimal", 3, true, true, "2 1 3"},
		{"tdi", 3, false, true, "2 1 3"},
	} {
		s.Mode = tc.mode
		v, err := verify(s, tc.integral, true)
		if err != nil {
			t.Fatal(err)
		}
		if strings.Join(v.Result.Multipliers, " ") != tc.want || v.Result.ReductionReverted != tc.revert || v.Result.ActiveRows != tc.active {
			t.Fatalf("%+v", v.Result)
		}
		if src := v.EmitLean(); src == "" {
			t.Fatal("empty certificate")
		} else if tc.mode == "tdi" {
			leancore.Verify(t, "TDI.lean", src)
		}
	}
	s.Multipliers = []string{"1/2", "0", "1/2"}
	if _, err := verify(s, false, true); err == nil {
		t.Fatal("fractional tdi accepted")
	}
}

func TestOptimalControls(t *testing.T) {
	for name, change := range map[string]func(*Spec){
		"missing primal":    func(s *Spec) { s.Primal = nil },
		"missing objective": func(s *Spec) { s.Objective = nil },
		"nonrational":       func(s *Spec) { s.Primal[0] = "1.5" },
		"gap":               func(s *Spec) { s.Primal[0] = "1" },
		"infeasible":        func(s *Spec) { s.Primal[0] = "2" },
		"sign":              func(s *Spec) { s.Constraints[0].Kind = "ge" },
		"free column":       func(s *Spec) { s.Objective[0] = "0"; s.Primal[0] = "0"; s.Constraints[0].RHS = "0" },
		"dominance": func(s *Spec) {
			s.NonnegVars = true
			s.Objective[0] = "2"
			s.Primal[0] = "0"
			s.Constraints[0].RHS = "0"
		},
		"negative primal": func(s *Spec) { s.NonnegVars = true; s.Primal[0] = "-1"; s.Constraints[0].RHS = "-2" },
		"inactive equality": func(s *Spec) {
			s.Constraints[0].Kind = "eq"
			s.Multipliers[0] = "0"
			s.Objective[0] = "0"
			s.Primal[0] = "1"
		},
	} {
		s := exampleOptimal()
		change(&s)
		if _, err := Verify(s); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	s := exampleOptimal()
	if _, err := verify(s, true, false); err == nil {
		t.Fatal("fractional integral dual")
	}
	s.Objective[0] = "0"
	s.Multipliers[0] = "0"
	if _, err := verify(s, true, true); err != nil {
		t.Fatal(err)
	}
}

func TestReduceSlackAndSignedRows(t *testing.T) {
	s := Spec{Mode: "tdi", NumVars: 2, Primal: []string{"1", "0"}, NonnegVars: true, Objective: []string{"-32", "-1"}}
	for i := 0; i < 64; i++ {
		s.Constraints = append(s.Constraints, Constraint{Kind: []string{"ge", "eq"}[i%2], Coeffs: []string{"1", "0"}, RHS: "1"})
		s.Multipliers = append(s.Multipliers, "-1/2")
	}
	v, err := verify(s, false, true)
	if err != nil {
		t.Fatal(err)
	}
	if v.Result.ActiveRows != 1 || v.Result.ReductionReverted || v.Result.Multipliers[0] != "-32" {
		t.Fatal(v.Result)
	}
	data, _ := json.Marshal(s)
	var out, stderr bytes.Buffer
	if run([]string{"-spec", "-", "-integral-dual", "-caratheodory"}, bytes.NewReader(data), &out, &stderr) != 0 || !strings.Contains(out.String(), `"active_constraints": 1`) {
		t.Fatal(stderr.String(), out.String())
	}
	if src := v.EmitLean(); src == "" {
		t.Fatal("empty reduced artifact")
	} else {
		leancore.Verify(t, "Reduced.lean", src)
	}
	s.Constraints = s.Constraints[:2]
	s.Multipliers = []string{"-16", "-16"}
	v, err = Verify(s)
	if err != nil {
		t.Fatal(err)
	}
	leancore.Verify(t, "Signed.lean", v.EmitLean())
}

func TestOptimalBoundaries(t *testing.T) {
	for _, input := range []string{
		`{"mode":"bound","primal":null}`,
		`{"mode":"optimal","primal":[1]}`,
		`{"mode":"tdi","primal":["0"],"unknown":true}`,
		`{"mode":"tdi"}` + strings.Repeat(" ", (8<<20)-14) + "!",
	} {
		if _, err := decodeSpec(strings.NewReader(input)); err == nil {
			t.Fatal("invalid schema accepted")
		}
	}
	for _, bits := range []uint{maxScaleBits - 1, maxScaleBits} {
		r := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), bits))
		if (commonScale([]*big.Rat{r}) == nil) != (bits == maxScaleBits) {
			t.Fatal(bits)
		}
	}
	s := exampleOptimal()
	s.Theorem = "optimal_upper_bound"
	if _, err := Verify(s); err == nil {
		t.Fatal("duplicate Lean theorem")
	}
	s = exampleOptimal()
	data, _ := json.Marshal(s)
	var out, stderr bytes.Buffer
	if code := run([]string{"-spec", "-", "-integral-dual"}, bytes.NewReader(data), &out, &stderr); code != 1 || out.Len() != 0 {
		t.Fatal(code, stderr.String())
	}
}

func TestZeroNormalAndCancellation(t *testing.T) {
	s := Spec{Mode: "tdi", NumVars: 1, Primal: []string{"0"}, Objective: []string{"0"}}
	for _, x := range []string{"0", "1", "-1"} {
		s.Constraints = append(s.Constraints, Constraint{Kind: "le", Coeffs: []string{x}, RHS: "0"})
		s.Multipliers = append(s.Multipliers, "1")
	}
	v, err := verify(s, true, true)
	if err != nil || v.Result.ActiveRows != 0 {
		t.Fatalf("zero support: %v, %v", v, err)
	}
}
