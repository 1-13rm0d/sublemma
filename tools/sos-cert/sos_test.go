package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const motzkinSpec = `{
  "mode": "real_sos",
  "theorem_name": "motzkin_nonneg",
  "variables": ["x", "y"],
  "target": [
    {"c": 1, "e": {"x": 4, "y": 2}},
    {"c": 1, "e": {"x": 2, "y": 4}},
    {"c": -3, "e": {"x": 2, "y": 2}},
    {"c": 1}
  ],
  "multiplier": [
    {"c": 1, "e": {"x": 2}},
    {"c": 1, "e": {"y": 2}}
  ],
  "multiplier_squares": [
    {"w": 1, "p": [{"c": 1, "e": {"x": 1}}]},
    {"w": 1, "p": [{"c": 1, "e": {"y": 1}}]}
  ],
  "zero_set_points": [{"x": 0, "y": 0}],
  "squares": [
    {"w": 1, "p": [{"c": 1, "e": {"x": 3, "y": 1}}, {"c": 1, "e": {"x": 1, "y": 3}}, {"c": -2, "e": {"x": 1, "y": 1}}]},
    {"w": 1, "p": [{"c": 1, "e": {"x": 2, "y": 1}}, {"c": -1, "e": {"y": 1}}]},
    {"w": 1, "p": [{"c": 1, "e": {"x": 1, "y": 2}}, {"c": -1, "e": {"x": 1}}]}
  ]
}`

func TestMotzkinRealSOSAndLeanEmit(t *testing.T) {
	dir := t.TempDir()
	emitPath := filepath.Join(dir, "Motzkin.lean")

	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, strings.NewReader(motzkinSpec), &out, &errBuf)
	if code != exitOK {
		t.Fatalf("expected exit 0, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}

	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatalf("unmarshal result: %v", err)
	}
	if !res.OK || res.Mode != "real_sos" || res.SquareCount != 3 || res.TheoremName != "motzkin_nonneg" {
		t.Fatalf("unexpected result: %+v", res)
	}

	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatalf("read emitted lean: %v", err)
	}
	lean := string(leanBytes)
	for _, want := range []string{
		"theorem motzkin_nonneg_mult_identity",
		"theorem motzkin_nonneg_identity",
		"theorem motzkin_nonneg (x y : ℝ)",
		"by_cases _sos_hm :",
		"nlinarith [sq_nonneg",
		"norm_num [_sos_h_x, _sos_h_y]",
		"nonneg_of_mul_nonneg_right",
	} {
		if !strings.Contains(lean, want) {
			t.Fatalf("emitted Lean missing %q:\n%s", want, lean)
		}
	}
	for _, forbidden := range []string{"native_decide", "#eval", "sorry", "axiom "} {
		if strings.Contains(lean, forbidden) {
			t.Fatalf("emitted Lean contains forbidden token %q", forbidden)
		}
	}
}

func TestRealSOSNoMultiplierAndConstMultiplier(t *testing.T) {
	// 2*(x^2 - xy + y^2) = (x - y)^2 + x^2 + y^2
	specJSON := `{
	  "mode": "real_sos",
	  "theorem_name": "quad_form_nonneg",
	  "variables": ["x", "y"],
	  "target": [
	    {"c": 1, "e": {"x": 2}},
	    {"c": -1, "e": {"x": 1, "y": 1}},
	    {"c": 1, "e": {"y": 2}}
	  ],
	  "multiplier": [{"c": 2}],
	  "squares": [
	    {"w": 1, "p": [{"c": 1, "e": {"x": 1}}, {"c": -1, "e": {"y": 1}}]},
	    {"w": 1, "p": [{"c": 1, "e": {"x": 1}}]},
	    {"w": 1, "p": [{"c": 1, "e": {"y": 1}}]}
	  ]
	}`
	emitPath := filepath.Join(t.TempDir(), "Quad.lean")
	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "markdown", "-emit", emitPath}, strings.NewReader(specJSON), &out, &errBuf)
	if code != exitOK {
		t.Fatalf("expected exit 0, got %d stderr=%s", code, errBuf.String())
	}
	if !strings.Contains(out.String(), "VERIFIED") {
		t.Fatalf("expected markdown VERIFIED, got:\n%s", out.String())
	}
	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(leanBytes), "have _sos_hc : (0 : ℝ) < (2 : ℝ) := by norm_num") {
		t.Fatalf("expected constant multiplier positivity proof, got:\n%s", string(leanBytes))
	}
}

func TestBooleanSOSSymmetryOrbitAndIntegerRounding(t *testing.T) {
	// Cyclic C_4 Boolean identity with fractional bound 3/2 -> ceil 2:
	// f(x) - 3/2 = (1/2) * sum_{i in Z_4} (x_i + x_{i+1} - 3/2)^2 + 2 * g  (mod <x_i^2 - x_i>).
	specJSON := `{
	  "mode": "boolean_sos",
	  "theorem_name": "c4_subset3_edges",
	  "variables": ["x0", "x1", "x2", "x3"],
	  "target": [
	    {"c": 1, "e": {"x0": 1, "x1": 1}},
	    {"c": 1, "e": {"x1": 1, "x2": 1}},
	    {"c": 1, "e": {"x2": 1, "x3": 1}},
	    {"c": 1, "e": {"x3": 1, "x0": 1}}
	  ],
	  "bound": "3/2",
	  "integer_target": true,
	  "group_generators": [
	    ["x1", "x2", "x3", "x0"]
	  ],
	  "orbit_squares": [
	    {"w": "1/2", "p": [{"c": 1, "e": {"x0": 1}}, {"c": 1, "e": {"x1": 1}}, {"c": "-3/2"}]}
	  ],
	  "constraints": [
	    [{"c": 1, "e": {"x0": 1}}, {"c": 1, "e": {"x1": 1}}, {"c": 1, "e": {"x2": 1}}, {"c": 1, "e": {"x3": 1}}, {"c": -3}]
	  ],
	  "constraint_multipliers": [
	    [{"c": 2}]
	  ]
	}`

	emitPath := filepath.Join(t.TempDir(), "C4Bool.lean")
	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, strings.NewReader(specJSON), &out, &errBuf)
	if code != exitOK {
		t.Fatalf("expected exit 0, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}
	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatal(err)
	}
	if !res.OK || res.GroupSize != 4 || res.ExpandedSquares != 4 || res.Bound != "3/2" || res.CeilBound != "2" {
		t.Fatalf("unexpected boolean_sos result: %+v", res)
	}
	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatal(err)
	}
	lean := string(leanBytes)
	for _, want := range []string{
		"theorem c4_subset3_edges",
		"(_sos_hb_x0 : x0 * x0 = x0)",
		"(_sos_hc_0 :",
		"sub_eq_zero.mpr _sos_hb_x0",
		"theorem c4_subset3_edges_int",
		"(2 : ℤ) ≤ val",
	} {
		if !strings.Contains(lean, want) {
			t.Fatalf("boolean Lean missing %q:\n%s", want, lean)
		}
	}
}

func TestNegativeControlsFailClosed(t *testing.T) {
	cases := []struct {
		name       string
		spec       string
		wantReason string
	}{
		{
			name:       "negative_weight_real",
			spec:       strings.Replace(motzkinSpec, `"squares": [`+"\n"+`    {"w": 1`, `"squares": [`+"\n"+`    {"w": -1`, 1),
			wantReason: "negative_weight",
		},
		{
			name:       "poly_mismatch_real",
			spec:       strings.Replace(motzkinSpec, `"c": -3`, `"c": -2`, 1),
			wantReason: "poly_mismatch",
		},
		{
			name: "multiplier_not_sos",
			spec: `{
			  "mode": "real_sos",
			  "variables": ["x"],
			  "target": [{"c": 1, "e": {"x": 2}}],
			  "multiplier": [{"c": 1, "e": {"x": 2}}],
			  "squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 2}}]}]
			}`,
			wantReason: "multiplier_not_sos",
		},
		{
			name: "nonpositive_multiplier_weight",
			spec: `{
			  "mode": "real_sos",
			  "variables": ["x"],
			  "target": [{"c": 1, "e": {"x": 2}}],
			  "multiplier": [{"c": 1, "e": {"x": 2}}],
			  "multiplier_squares": [{"w": 0, "p": [{"c": 1, "e": {"x": 1}}]}],
			  "squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 2}}]}]
			}`,
			wantReason: "nonpositive_multiplier_weight",
		},
		{
			name: "zero_set_negative",
			spec: `{
			  "mode": "real_sos",
			  "variables": ["x"],
			  "target": [{"c": -1}],
			  "multiplier": [{"c": 1, "e": {"x": 2}}],
			  "multiplier_squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}]}],
			  "squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}]}]
			}`,
			wantReason: "zero_set_negative",
		},
		{
			name: "zero_set_nonzero_multiplier",
			spec: `{
			  "mode": "real_sos",
			  "variables": ["x"],
			  "target": [{"c": 1}],
			  "multiplier": [{"c": 1, "e": {"x": 2}}],
			  "multiplier_squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}]}],
			  "zero_set_points": [{"x": 1}],
			  "squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}]}]
			}`,
			wantReason: "zero_set_nonzero_multiplier",
		},
		{
			name: "unsupported_multiplier_zero_set",
			spec: `{
			  "mode": "real_sos",
			  "variables": ["x", "y"],
			  "target": [{"c": 1}],
			  "multiplier": [{"c": 1, "e": {"x": 2}}, {"c": -2, "e": {"x": 1, "y": 1}}, {"c": 1, "e": {"y": 2}}],
			  "multiplier_squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}, {"c": -1, "e": {"y": 1}}]}],
			  "zero_set_points": [{"x": 0, "y": 0}],
			  "squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}, {"c": -1, "e": {"y": 1}}]}]
			}`,
			wantReason: "unsupported_multiplier_zero_set",
		},
		{
			name: "non_invariant_orbit",
			spec: `{
			  "mode": "boolean_sos",
			  "variables": ["x0", "x1"],
			  "target": [{"c": 1, "e": {"x0": 1}}],
			  "bound": 0,
			  "group_generators": [["x1", "x0"]],
			  "orbit_squares": [{"w": 1, "p": [{"c": 1, "e": {"x0": 1}}]}]
			}`,
			wantReason: "non_invariant_orbit",
		},
		{
			name: "non_integer_target",
			spec: `{
			  "mode": "boolean_sos",
			  "variables": ["x0"],
			  "target": [{"c": "1/2", "e": {"x0": 1}}],
			  "bound": 0,
			  "integer_target": true,
			  "squares": [{"w": "1/2", "p": [{"c": 1, "e": {"x0": 1}}]}]
			}`,
			wantReason: "non_integer_target",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			emitPath := filepath.Join(t.TempDir(), "should_not_exist.lean")
			var out, errBuf bytes.Buffer
			code := run([]string{"-spec", "-", "-emit", emitPath}, strings.NewReader(tc.spec), &out, &errBuf)
			if code != exitRejected {
				t.Fatalf("expected exit 1, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
			}
			var res Result
			if err := json.Unmarshal(out.Bytes(), &res); err != nil {
				t.Fatalf("unmarshal: %v", err)
			}
			if res.OK || res.Reason != tc.wantReason {
				t.Fatalf("got ok=%v reason=%q, want ok=false reason=%q (detail=%s)", res.OK, res.Reason, tc.wantReason, res.Detail)
			}
			if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
				t.Fatalf("emit file must not be created on rejected certificate")
			}
		})
	}
}

func TestStrictJSONAndCLISecurity(t *testing.T) {
	badSpecs := []struct {
		name string
		body string
	}{
		{"dup_top_key", `{"mode":"real_sos","mode":"real_sos","variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"dup_case_variant_key", `{"mode":"real_sos","Mode":"real_sos","variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"dup_nested_key", `{"mode":"real_sos","variables":["x"],"target":[{"c":1,"e":{"x":2,"x":2}}],"squares":[{"w":1,"p":[{"c":1,"e":{"x":1}}]}]}`},
		{"null_exponent", `{"mode":"real_sos","variables":["x"],"target":[{"c":1,"e":{"x":null}}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"null_square_poly", `{"mode":"real_sos","variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":null}]}`},
		{"degree_overflow", `{"mode":"real_sos","variables":["x","y"],"target":[{"c":1,"e":{"x":4611686018427387904,"y":4611686018427387904}}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"integer_target_in_real_sos", `{"mode":"real_sos","integer_target":true,"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"trailing_data", `{"mode":"real_sos","variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]} {"extra":1}`},
		{"unknown_field", `{"mode":"real_sos","unknown":1,"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"float_coeff", `{"mode":"real_sos","variables":["x"],"target":[{"c":1.5}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"keyword_var", `{"mode":"real_sos","variables":["theorem"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"keyword_type_thm", `{"mode":"real_sos","theorem_name":"Type","variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
		{"keyword_nat_thm", `{"mode":"real_sos","theorem_name":"Nat","variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`},
	}
	for _, tc := range badSpecs {
		t.Run(tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			code := run([]string{"-spec", "-"}, strings.NewReader(tc.body), &out, &errBuf)
			if code != exitUsage {
				t.Fatalf("%s: expected exit 2, got %d stdout=%s stderr=%s", tc.name, code, out.String(), errBuf.String())
			}
		})
	}

	// Symlink spec rejected.
	dir := t.TempDir()
	realFile := filepath.Join(dir, "real.json")
	if err := os.WriteFile(realFile, []byte(motzkinSpec), 0o600); err != nil {
		t.Fatal(err)
	}
	linkFile := filepath.Join(dir, "link.json")
	if err := os.Symlink(realFile, linkFile); err != nil {
		t.Fatal(err)
	}
	var out, errBuf bytes.Buffer
	if code := run([]string{"-spec", linkFile}, strings.NewReader(""), &out, &errBuf); code != exitUsage {
		t.Fatalf("expected symlink spec to exit 2, got %d", code)
	}

	// Sanitized flag-parse stderr strips ANSI/bidi controls.
	out.Reset()
	errBuf.Reset()
	code := run([]string{"-bogus-\x1b[31m\u202eflag"}, strings.NewReader(""), &out, &errBuf)
	if code != exitUsage {
		t.Fatalf("expected exit 2 on unknown flag, got %d", code)
	}
	if strings.Contains(errBuf.String(), "\x1b") || strings.Contains(errBuf.String(), "\u202e") {
		t.Fatalf("unsanitized control/bidi rune in stderr: %q", errBuf.String())
	}
}

func TestStrictRatAndJSONRegressions(t *testing.T) {
	t.Parallel()

	// Unbounded rationals and non-canonical rational syntax rejected.
	ratBad := []struct {
		name string
		raw  string
	}{
		{"neg_zero", "-0"},
		{"neg_zero_frac", "-0/3"},
		{"plus_sign", "+5"},
		{"leading_zero", "007"},
		{"den_leading_zero", "1/02"},
		{"digit_dos", "1" + strings.Repeat("0", 2000)},
		{"den_digit_dos", "1/" + "1" + strings.Repeat("0", 2000)},
	}
	for _, tc := range ratBad {
		tc := tc
		t.Run("ParseRat/"+tc.name, func(t *testing.T) {
			t.Parallel()
			if _, err := ParseRat(tc.raw); err == nil {
				t.Fatalf("ParseRat(%q) succeeded, want error", tc.raw)
			}
		})
	}

	// Invalid UTF-8, null fields, empty cross-mode arrays,
	// extended Lean keywords, Mathlib lemma shadowing, and helper-theorem shadowing.
	badSpecs := []struct {
		name string
		body []byte
	}{
		{"invalid_utf8", []byte("{\"mode\":\"real_sos\",\"variables\":[\"x\"],\"target\":[{\"c\":1}],\"squares\":[{\"w\":1,\"p\":[{\"c\":1}]}]}\xff")},
		{"bound_null_real_sos", []byte(`{"mode":"real_sos","bound":null,"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"multiplier_null_real_sos", []byte(`{"mode":"real_sos","multiplier":null,"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"multiplier_null_boolean_sos", []byte(`{"mode":"boolean_sos","multiplier":null,"bound":0,"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"empty_group_generators_real_sos", []byte(`{"mode":"real_sos","group_generators":[],"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"empty_orbit_squares_real_sos", []byte(`{"mode":"real_sos","orbit_squares":[],"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"empty_constraints_real_sos", []byte(`{"mode":"real_sos","constraints":[],"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"empty_constraint_multipliers_real_sos", []byte(`{"mode":"real_sos","constraint_multipliers":[],"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"empty_multiplier_squares_boolean_sos", []byte(`{"mode":"boolean_sos","multiplier_squares":[],"bound":0,"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"empty_zero_set_points_boolean_sos", []byte(`{"mode":"boolean_sos","zero_set_points":[],"bound":0,"variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"non_canonical_coeff_neg_zero", []byte(`{"mode":"real_sos","variables":["x"],"target":[{"c":"-0"}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"non_canonical_coeff_plus", []byte(`{"mode":"real_sos","variables":["x"],"target":[{"c":"+5"}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"non_canonical_coeff_leading_zero", []byte(`{"mode":"real_sos","variables":["x"],"target":[{"c":"007"}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_admit", []byte(`{"mode":"real_sos","theorem_name":"admit","variables":["x"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_abbrev", []byte(`{"mode":"real_sos","variables":["abbrev"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_opaque", []byte(`{"mode":"real_sos","variables":["opaque"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_partial", []byte(`{"mode":"real_sos","variables":["partial"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_unsafe", []byte(`{"mode":"real_sos","variables":["unsafe"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_macro", []byte(`{"mode":"real_sos","variables":["macro"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_syntax", []byte(`{"mode":"real_sos","variables":["syntax"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_elab", []byte(`{"mode":"real_sos","variables":["elab"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"kw_notation", []byte(`{"mode":"real_sos","variables":["notation"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"shadow_theorem_name", []byte(`{"mode":"real_sos","theorem_name":"my_thm","variables":["my_thm"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"shadow_identity_helper", []byte(`{"mode":"real_sos","theorem_name":"my_thm","variables":["my_thm_identity"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"shadow_mult_identity_helper", []byte(`{"mode":"real_sos","theorem_name":"my_thm","variables":["my_thm_mult_identity"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"shadow_int_helper", []byte(`{"mode":"boolean_sos","theorem_name":"my_thm","bound":0,"variables":["my_thm_int"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"shadow_mathlib_sq_nonneg", []byte(`{"mode":"real_sos","variables":["sq_nonneg"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"shadow_mathlib_mul_zero", []byte(`{"mode":"real_sos","variables":["mul_zero"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"shadow_mathlib_sub_eq_zero", []byte(`{"mode":"real_sos","variables":["sub_eq_zero"],"target":[{"c":1}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
		{"dup_case_colliding_term_coeff", []byte(`{"mode":"real_sos","variables":["x"],"target":[{"c":1,"C":2}],"squares":[{"w":1,"p":[{"c":1}]}]}`)},
	}
	for _, tc := range badSpecs {
		tc := tc
		t.Run("spec/"+tc.name, func(t *testing.T) {
			t.Parallel()
			var out, errBuf bytes.Buffer
			code := run([]string{"-spec", "-"}, bytes.NewReader(tc.body), &out, &errBuf)
			if code != exitUsage {
				t.Fatalf("%s: expected exit 2, got %d stdout=%s stderr=%s", tc.name, code, out.String(), errBuf.String())
			}
		})
	}

	// Preserve encoding/json case-insensitive schema key matching (e.g. "MODE", "C", "E")
	// while keeping variable names inside "E" case-sensitive ("x" and "X" distinct).
	t.Run("case_insensitive_schema_keys_compat", func(t *testing.T) {
		t.Parallel()
		specJSON := `{
		  "MODE": "real_sos",
		  "Theorem_Name": "upper_keys_nonneg",
		  "Variables": ["x", "X"],
		  "TARGET": [{"C": 1, "E": {"x": 2}}, {"C": 1, "E": {"X": 2}}],
		  "Squares": [
		    {"W": 1, "P": [{"C": 1, "E": {"x": 1}}]},
		    {"W": 1, "P": [{"C": 1, "E": {"X": 1}}]}
		  ]
		}`
		var out, errBuf bytes.Buffer
		code := run([]string{"-spec", "-"}, strings.NewReader(specJSON), &out, &errBuf)
		if code != exitOK {
			t.Fatalf("expected exit 0 for uppercase/mixed-case schema keys, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
		}
	})
}

func TestConstMultiplierRejectsMultiplierSquaresAndZeroSetPoints(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name       string
		specJSON   string
		wantReason string
	}{
		{
			name: "omitted_multiplier_with_multiplier_squares",
			specJSON: `{
				"mode": "real_sos",
				"variables": ["x"],
				"target": [{"c": 1, "e": {"x": 2}}],
				"squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}]}],
				"multiplier_squares": [{"w": -1, "p": [{"c": 1}]}]
			}`,
			wantReason: "multiplier_not_sos",
		},
		{
			name: "const_multiplier_with_multiplier_squares",
			specJSON: `{
				"mode": "real_sos",
				"variables": ["x"],
				"multiplier": [{"c": 2}],
				"target": [{"c": 1, "e": {"x": 2}}],
				"squares": [{"w": 2, "p": [{"c": 1, "e": {"x": 1}}]}],
				"multiplier_squares": [{"w": 1, "p": [{"c": 1}]}]
			}`,
			wantReason: "multiplier_not_sos",
		},
		{
			name: "omitted_multiplier_with_zero_set_points",
			specJSON: `{
				"mode": "real_sos",
				"variables": ["x"],
				"target": [{"c": 1, "e": {"x": 2}}],
				"squares": [{"w": 1, "p": [{"c": 1, "e": {"x": 1}}]}],
				"zero_set_points": [{"x": 1}]
			}`,
			wantReason: "zero_set_nonzero_multiplier",
		},
		{
			name: "const_multiplier_with_zero_set_points",
			specJSON: `{
				"mode": "real_sos",
				"variables": ["x"],
				"multiplier": [{"c": 2}],
				"target": [{"c": 1, "e": {"x": 2}}],
				"squares": [{"w": 2, "p": [{"c": 1, "e": {"x": 1}}]}],
				"zero_set_points": [{"x": 0}]
			}`,
			wantReason: "zero_set_nonzero_multiplier",
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			spec, err := ParseSpec([]byte(tc.specJSON))
			if err != nil {
				t.Fatalf("ParseSpec failed unexpectedly: %v", err)
			}
			res := Verify(spec, []byte(tc.specJSON), "testsha")
			if res.OK || res.Reason != tc.wantReason {
				t.Fatalf("got OK=%v reason=%q, want OK=false reason=%q", res.OK, res.Reason, tc.wantReason)
			}
		})
	}
}

func TestBooleanSOSConstraintIsolationInLean(t *testing.T) {
	t.Parallel()
	// Constraint x + y = 0 and square (x + y + z)^2 = z + ...; ensure Lean isolates _sos_h_con
	// rather than rewriting _sos_hc_0 inside _sos_h_alg.
	specJSON := `{
		"mode": "boolean_sos",
		"theorem_name": "bool_con_iso",
		"variables": ["x", "y", "z"],
		"bound": 0,
		"target": [
			{"c": 1, "e": {"x": 1}},
			{"c": 1, "e": {"y": 1}},
			{"c": 1, "e": {"z": 1}},
			{"c": 2, "e": {"x": 1, "y": 1}},
			{"c": 2, "e": {"x": 1, "z": 1}},
			{"c": 2, "e": {"y": 1, "z": 1}}
		],
		"squares": [
			{"w": 1, "p": [{"c": 1, "e": {"x": 1}}, {"c": 1, "e": {"y": 1}}, {"c": 1, "e": {"z": 1}}]}
		],
		"constraints": [
			[{"c": 1, "e": {"x": 1}}, {"c": 1, "e": {"y": 1}}]
		],
		"constraint_multipliers": [
			[{"c": 0}]
		]
	}`
	spec, err := ParseSpec([]byte(specJSON))
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	res := Verify(spec, []byte(specJSON), "testsha")
	if !res.OK {
		t.Fatalf("Verify failed: %s (%s)", res.Reason, res.Detail)
	}
	lean, err := EmitLean(spec, res)
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	if !strings.Contains(lean, "have _sos_h_con :") || strings.Contains(lean, "simp only [_sos_hc_0, mul_zero, add_zero] at _sos_h_alg") {
		t.Fatalf("expected isolated _sos_h_con without rewriting _sos_h_alg:\n%s", lean)
	}
}
