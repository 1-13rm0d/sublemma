package main

import (
	"bytes"
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func assertNoForbiddenLeanTokens(t *testing.T, lean string) {
	t.Helper()
	// Strip comment lines before checking for forbidden Lean tokens so header
	// comments documenting "no native_decide, no sorry..." do not false-positive.
	var code strings.Builder
	for _, line := range strings.Split(lean, "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "--") {
			continue
		}
		code.WriteString(line)
		code.WriteByte('\n')
	}
	body := code.String()
	for _, tok := range []string{"native_decide", "#eval", "sorry", "axiom", "admit", "unsafe", "import Mathlib"} {
		if strings.Contains(body, tok) {
			t.Fatalf("emitted Lean code contains forbidden token %q:\n%s", tok, lean)
		}
	}
}

func TestGoldBenchmarkCapSetF3_2(t *testing.T) {
	t.Parallel()
	specJSON := `{
		"id": "cap-set-f3-2",
		"mode": "cap_bound",
		"group": {"kind": "fp_vec", "prime": 3, "dim": 2},
		"claimed_bound": 4
	}`

	dir := t.TempDir()
	specPath := filepath.Join(dir, "cap.json")
	emitPath := filepath.Join(dir, "CapF3_2.lean")
	if err := os.WriteFile(specPath, []byte(specJSON), 0o600); err != nil {
		t.Fatal(err)
	}

	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", specPath, "-emit", emitPath}, strings.NewReader(""), &stdout, &stderr)
	if code != 0 {
		t.Fatalf("expected exit 0, got %d; stderr=%s", code, stderr.String())
	}

	var rep Report
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("decode report: %v\n%s", err, stdout.String())
	}
	if rep.Status != statusVerified || !rep.OrthogonalityOK || rep.ParsevalOK == nil || !*rep.ParsevalOK {
		t.Fatalf("unexpected report: %+v", rep)
	}
	if len(rep.CapChecks) != 5 {
		t.Fatalf("expected 5 cap checks (sizes 5..9), got %d", len(rep.CapChecks))
	}
	// Size 5: Parseval sum = 45 != forced fiber weight 33.
	c5 := rep.CapChecks[0]
	if c5.Size != 5 || c5.ParsevalSum != 45 || c5.MinFiberTotal == nil || *c5.MinFiberTotal != 33 || *c5.MaxFiberTotal != 33 || !c5.Contradicted {
		t.Fatalf("unexpected size-5 check: %+v", c5)
	}
	// Size 6: Parseval sum = 54 != forced fiber weight 36.
	c6 := rep.CapChecks[1]
	if c6.Size != 6 || c6.ParsevalSum != 54 || c6.MinFiberTotal == nil || *c6.MinFiberTotal != 36 || *c6.MaxFiberTotal != 36 || !c6.Contradicted {
		t.Fatalf("unexpected size-6 check: %+v", c6)
	}
	// Sizes 7..9: no valid fiber triple.
	for i := 2; i < 5; i++ {
		if !rep.CapChecks[i].Contradicted || rep.CapChecks[i].MinFiberTotal != nil {
			t.Fatalf("expected pigeonhole contradiction at size %d: %+v", rep.CapChecks[i].Size, rep.CapChecks[i])
		}
	}

	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatalf("read emitted Lean: %v", err)
	}
	lean := string(leanBytes)
	assertNoForbiddenLeanTokens(t, lean)
	for _, want := range []string{
		"structure Z3 where",
		"private theorem parseval_f3_2",
		"private theorem char_row_orthogonality_f3_2",
		"private theorem char_col_orthogonality_f3_2",
		"theorem fourier_cap_bound_certificate : ∀ (A : Fin 9 → Bool), IsCapSetF3_2 A → capSizeF3_2 A ≤ 4",
	} {
		if !strings.Contains(lean, want) {
			t.Fatalf("emitted Lean missing %q", want)
		}
	}
	leancore.Verify(t, "CapF3_2.lean", lean)
}

func TestGoldBenchmarkWalshHadamardF2_3(t *testing.T) {
	t.Parallel()
	// Boolean function on F_2^3 with exact rational values and coset restriction on (1,0,1).
	specJSON := `{
		"id": "walsh-hadamard-f2-3",
		"mode": "parseval",
		"group": {"kind": "f2_vec", "dim": 3},
		"function": ["1/2", 1, -1, "3/2", 0, 2, "-1/2", 1],
		"coset_character": [1, 0, 1],
		"expected_parseval": 78
	}`

	dir := t.TempDir()
	emitPath := filepath.Join(dir, "WalshF2_3.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-emit", emitPath}, strings.NewReader(specJSON), &stdout, &stderr)
	if code != 0 {
		t.Fatalf("expected exit 0, got %d; stderr=%s", code, stderr.String())
	}

	var rep Report
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("decode report: %v", err)
	}
	if rep.Status != statusVerified || !rep.OrthogonalityOK ||
		rep.ParsevalOK == nil || !*rep.ParsevalOK ||
		rep.InversionOK == nil || !*rep.InversionOK ||
		rep.CosetOK == nil || !*rep.CosetOK {
		t.Fatalf("unexpected report: %+v", rep)
	}
	if rep.ParsevalLHS != "78" || rep.ParsevalRHS != "78" {
		t.Fatalf("expected Parseval 78 = 78, got %s vs %s", rep.ParsevalLHS, rep.ParsevalRHS)
	}
	if len(rep.CosetFibers) != 2 {
		t.Fatalf("expected 2 coset fibers for F_2^3, got %v", rep.CosetFibers)
	}

	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatalf("read emitted Lean: %v", err)
	}
	lean := string(leanBytes)
	assertNoForbiddenLeanTokens(t, lean)
	for _, want := range []string{
		"private def fnScale : Int := 2",
		"private theorem char_row_orthogonality",
		"private theorem parseval_identity",
		"private theorem fourier_inversion",
		"private theorem coset_restriction",
		"theorem fourier_parseval_certificate",
	} {
		if !strings.Contains(lean, want) {
			t.Fatalf("emitted Lean missing %q", want)
		}
	}
	leancore.Verify(t, "WalshF2_3.lean", lean)
}

func TestNegativeControlCorruptedFourierMatrixZeta3To1(t *testing.T) {
	t.Parallel()
	// Z/3Z canonical character matrix has zeta_3 = [0, 1] at entry (1,1).
	// Corrupt (1,1) from [0, 1] (zeta_3) to [1, 0] (1), breaking orthogonality.
	specJSON := `{
		"id": "corrupted-z3-matrix",
		"mode": "parseval",
		"group": {"kind": "cyclic", "order": 3},
		"character_matrix": [
			[[1, 0], [1, 0], [1, 0]],
			[[1, 0], [1, 0], [-1, -1]],
			[[1, 0], [-1, -1], [0, 1]]
		],
		"function": [1, 0, 1]
	}`

	dir := t.TempDir()
	emitPath := filepath.Join(dir, "ShouldNotExist.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-emit", emitPath}, strings.NewReader(specJSON), &stdout, &stderr)
	if code != 1 {
		t.Fatalf("expected exit 1 for corrupted Fourier matrix, got %d; stdout=%s stderr=%s", code, stdout.String(), stderr.String())
	}

	var rep Report
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("decode report: %v", err)
	}
	if rep.Status != statusRejected || rep.OrthogonalityOK {
		t.Fatalf("expected rejected with orthogonality_ok=false, got %+v", rep)
	}
	if !strings.Contains(rep.Reason, "orthogonality failed") {
		t.Fatalf("expected orthogonality failure reason, got %q", rep.Reason)
	}
	if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
		t.Fatalf("expected no Lean file emitted on rejection, stat err=%v", err)
	}
}

func TestNegativeControlClaimedCapBound3InF3_2(t *testing.T) {
	t.Parallel()
	specJSON := `{
		"id": "false-cap-bound-3",
		"mode": "cap_bound",
		"group": {"kind": "fp_vec", "prime": 3, "dim": 2},
		"claimed_bound": 3
	}`

	dir := t.TempDir()
	emitPath := filepath.Join(dir, "FalseBound.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-emit", emitPath}, strings.NewReader(specJSON), &stdout, &stderr)
	if code != 1 {
		t.Fatalf("expected exit 1 for false cap bound <= 3, got %d; stdout=%s", code, stdout.String())
	}

	var rep Report
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("decode report: %v", err)
	}
	if rep.Status != statusRejected {
		t.Fatalf("expected rejected, got %+v", rep)
	}
	if len(rep.CapChecks) == 0 || rep.CapChecks[0].Size != 4 || rep.CapChecks[0].Contradicted {
		t.Fatalf("expected size-4 check to be non-contradicted: %+v", rep.CapChecks)
	}
	if rep.CounterexampleValid == nil || !*rep.CounterexampleValid || len(rep.CounterexamplePoints) != 4 {
		t.Fatalf("expected valid 4-point counterexample witness, got valid=%v pts=%v", rep.CounterexampleValid, rep.CounterexamplePoints)
	}
	if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
		t.Fatalf("expected no Lean file emitted on rejection, stat err=%v", err)
	}

	// Also test with explicit 4-point cap counterexample supplied in spec.
	specWithCE := `{
		"id": "false-cap-bound-3-explicit",
		"mode": "cap_bound",
		"group": {"kind": "fp_vec", "prime": 3, "dim": 2},
		"claimed_bound": 3,
		"counterexample": [[0, 0], [0, 1], [1, 0], [1, 1]]
	}`
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", "-"}, strings.NewReader(specWithCE), &stdout, &stderr)
	if code != 1 {
		t.Fatalf("expected exit 1, got %d", code)
	}
	if !strings.Contains(stdout.String(), "explicit 4-point cap set counterexample") {
		t.Fatalf("expected explicit counterexample refutation message, got %s", stdout.String())
	}
}

func TestConvolutionAndProductGroup(t *testing.T) {
	t.Parallel()
	// Z/2Z x Z/3Z (order 6, exponent 6, phi(6)=2) convolution theorem + coset restriction.
	specJSON := `{
		"id": "product-z2-z3-conv",
		"mode": "convolution",
		"theorem_name": "ProductConv.verified",
		"group": {"kind": "product", "moduli": [2, 3]},
		"function": [1, 0, -1, 2, 1, 0],
		"function_g": [0, 1, 1, -1, 0, 2],
		"coset_character": [1, 1]
	}`

	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "lean"}, strings.NewReader(specJSON), &stdout, &stderr)
	if code != 0 {
		t.Fatalf("expected exit 0, got %d; stderr=%s", code, stderr.String())
	}
	lean := stdout.String()
	assertNoForbiddenLeanTokens(t, lean)
	for _, want := range []string{
		"private def cycloDegree : Nat := 2",
		"private theorem convolution_theorem",
		"private theorem parseval_conv",
		"private theorem fourier_inversion_conv",
		"private theorem coset_restriction",
		"theorem ProductConv.verified",
	} {
		if !strings.Contains(lean, want) {
			t.Fatalf("emitted Lean missing %q", want)
		}
	}
	leancore.Verify(t, "ProductConv.lean", lean)
}

func TestCapBoundF3_1(t *testing.T) {
	t.Parallel()
	specOK := `{
		"id": "cap-f3-1-ok",
		"mode": "cap_bound",
		"group": {"kind": "fp_vec", "prime": 3, "dim": 1},
		"claimed_bound": 2
	}`
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "lean"}, strings.NewReader(specOK), &stdout, &stderr)
	if code != 0 {
		t.Fatalf("expected exit 0, got %d; stderr=%s", code, stderr.String())
	}
	lean := stdout.String()
	assertNoForbiddenLeanTokens(t, lean)
	if !strings.Contains(lean, "theorem fourier_cap_bound_certificate : ∀ (A : Fin 3 → Bool), IsCapSetF3_1 A → capSizeF3_1 A ≤ 2") {
		t.Fatalf("unexpected F_3^1 Lean output:\n%s", lean)
	}
	leancore.Verify(t, "CapF3_1.lean", lean)

	specBad := `{
		"id": "cap-f3-1-bad",
		"mode": "cap_bound",
		"group": {"kind": "fp_vec", "prime": 3, "dim": 1},
		"claimed_bound": 1
	}`
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", "-", "-format", "markdown"}, strings.NewReader(specBad), &stdout, &stderr)
	if code != 1 {
		t.Fatalf("expected exit 1 for F_3^1 claimed_bound=1, got %d", code)
	}
	if !strings.Contains(stdout.String(), "status **rejected**") {
		t.Fatalf("expected markdown rejected status, got %s", stdout.String())
	}
}

func TestStrictJSONParsingAndValidation(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		raw  string
		want string
	}{
		{
			name: "case_insensitive_duplicate_key",
			raw:  `{"id":"a","ID":"b","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "duplicate key",
		},
		{
			name: "trailing_token",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":[1,0]} {}`,
			want: "trailing data",
		},
		{
			name: "unknown_field",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":[1,0],"extra":1}`,
			want: "unknown field",
		},
		{
			name: "null_function",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":null}`,
			want: "must be a JSON array",
		},
		{
			name: "float_literal",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":[1.5,0]}`,
			want: "exact integers",
		},
		{
			name: "scientific_notation",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":[1e2,0]}`,
			want: "exact integers",
		},
		{
			name: "zero_denominator",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":["1/0",0]}`,
			want: "rational string",
		},
		{
			name: "nan_string",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":["NaN",0]}`,
			want: "rational string",
		},
		{
			name: "negative_zero",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":[-0,0]}`,
			want: "exact integers",
		},
		{
			name: "group_order_overflow",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"product","moduli":[8,9]},"function":[1]}`,
			want: "exceeds maximum",
		},
		{
			name: "group_conductor_overflow",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"cyclic","order":33},"function":[1]}`,
			want: "exponent exceeds limit",
		},
		{
			name: "non_prime_fp_vec",
			raw:  `{"id":"a","mode":"parseval","group":{"kind":"fp_vec","prime":4,"dim":1},"function":[1,0,0,0]}`,
			want: "must be a prime",
		},
		{
			name: "lean_keyword_theorem_name",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"sorry","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "reserved Lean keyword",
		},
		{
			name: "lean_keyword_type",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"Foo.Type","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "reserved Lean keyword",
		},
		{
			name: "lean_keyword_macro",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"macro","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "reserved Lean keyword",
		},
		{
			name: "lean_keyword_notation",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"notation","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "reserved Lean keyword",
		},
		{
			name: "generated_decl_collision_iscapsetf3_2",
			raw:  `{"id":"a","mode":"cap_bound","theorem_name":"IsCapSetF3_2","group":{"kind":"fp_vec","prime":3,"dim":2},"claimed_bound":4}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "generated_decl_collision_z3_namespace",
			raw:  `{"id":"a","mode":"cap_bound","theorem_name":"Z3.add","group":{"kind":"fp_vec","prime":3,"dim":2},"claimed_bound":4}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "generated_decl_collision_parseval_identity",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"parseval_identity","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "prelude_collision_nat",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"Nat","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "prelude_collision_int",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"Int","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "prelude_collision_bool",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"Bool","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "prelude_collision_list",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"List","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "prelude_collision_eq",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"Eq","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "prelude_collision_nat_namespace",
			raw:  `{"id":"a","mode":"parseval","theorem_name":"Nat.add","group":{"kind":"f2_vec","dim":1},"function":[1,0]}`,
			want: "collides with a generated Lean declaration",
		},
		{
			name: "cap_bound_dim_3_unsupported",
			raw:  `{"id":"a","mode":"cap_bound","group":{"kind":"fp_vec","prime":3,"dim":3},"claimed_bound":9}`,
			want: "dim in {1, 2}",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			var stdout, stderr bytes.Buffer
			code := run([]string{"-spec", "-"}, strings.NewReader(tc.raw), &stdout, &stderr)
			if code != 2 {
				t.Fatalf("expected exit 2, got %d; stdout=%s stderr=%s", code, stdout.String(), stderr.String())
			}
			if !strings.Contains(stderr.String(), tc.want) {
				t.Fatalf("expected stderr containing %q, got %q", tc.want, stderr.String())
			}
		})
	}
}

func TestCLIFlagsAndSafeFileIO(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	specPath := filepath.Join(dir, "spec.json")
	specJSON := `{"id":"ok","mode":"parseval","group":{"kind":"f2_vec","dim":1},"function":[1,2]}`
	if err := os.WriteFile(specPath, []byte(specJSON), 0o600); err != nil {
		t.Fatal(err)
	}

	// Flag validation cases (all exit 2).
	badArgSets := [][]string{
		{},
		{"-spec", specPath, "extra"},
		{"-spec", specPath, "-max-bytes", "0"},
		{"-spec", specPath, "-max-bytes", "9223372036854775807"},
		{"-spec", specPath, "-force"},
		{"-spec", specPath, "-emit", ""},
		{"-spec", specPath, "-format", "yaml"},
		{"-spec", specPath, "-wrapper", "other"},
	}
	for _, args := range badArgSets {
		var stdout, stderr bytes.Buffer
		if code := run(args, strings.NewReader(""), &stdout, &stderr); code != 2 {
			t.Fatalf("args %v: expected exit 2, got %d", args, code)
		}
	}

	// -help returns 0.
	var helpOut, helpErr bytes.Buffer
	if code := run([]string{"-help"}, strings.NewReader(""), &helpOut, &helpErr); code != 0 {
		t.Fatalf("expected -help exit 0, got %d", code)
	}

	// Symlinked -spec is rejected (O_NOFOLLOW).
	linkPath := filepath.Join(dir, "link.json")
	if err := os.Symlink(specPath, linkPath); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if code := run([]string{"-spec", linkPath}, strings.NewReader(""), &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 for symlinked spec, got %d", code)
	}

	// -emit aliasing -spec is rejected.
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", specPath, "-emit", specPath, "-force"}, strings.NewReader(""), &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 for emit aliasing spec, got %d", code)
	}

	// -emit no-clobber without -force, succeeds with -force.
	emitPath := filepath.Join(dir, "out.lean")
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", specPath, "-emit", emitPath}, strings.NewReader(""), &stdout, &stderr); code != 0 {
		t.Fatalf("initial emit failed: code=%d stderr=%s", code, stderr.String())
	}
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", specPath, "-emit", emitPath}, strings.NewReader(""), &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 when clobbering without -force, got %d", code)
	}
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", specPath, "-emit", emitPath, "-force"}, strings.NewReader(""), &stdout, &stderr); code != 0 {
		t.Fatalf("expected exit 0 with -force, got %d stderr=%s", code, stderr.String())
	}

	// -max-bytes enforcement.
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", specPath, "-max-bytes", "10"}, strings.NewReader(""), &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 when spec exceeds max-bytes, got %d", code)
	}

	// Verify math.MaxInt boundary doesn't slip through.
	if int64(math.MaxInt) <= 0 {
		t.Fatal("unexpected MaxInt")
	}
}

func TestCyclotomicZ5ParsevalAndMismatches(t *testing.T) {
	t.Parallel()
	// Z/5Z has cyclotomic order 5, phi(5) = 4 (Phi_5(x) = x^4 + x^3 + x^2 + x + 1).
	specJSON := `{
		"id": "z5-cyclo-parseval",
		"mode": "parseval",
		"group": {"kind": "cyclic", "order": 5},
		"function": [[1, "1/2", 0, -1], 0, [0, 1, 0, 0], "-1/2", [1, 0, 0, 1]]
	}`
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "lean"}, strings.NewReader(specJSON), &stdout, &stderr)
	if code != 0 {
		t.Fatalf("expected exit 0 for Z/5Z cyclotomic parseval, got %d; stderr=%s", code, stderr.String())
	}
	lean := stdout.String()
	assertNoForbiddenLeanTokens(t, lean)
	if !strings.Contains(lean, "private def cycloDegree : Nat := 4") ||
		!strings.Contains(lean, "private def cycloPolyTail : List Int := [1, 1, 1, 1]") {
		t.Fatalf("unexpected Z/5Z cyclotomic header:\n%s", lean)
	}
	leancore.Verify(t, "Z5Parseval.lean", lean)

	// Mismatched expected_parseval must fail closed.
	badParseval := `{
		"id": "bad-parseval",
		"mode": "parseval",
		"group": {"kind": "f2_vec", "dim": 2},
		"function": [1, 1, 1, 0],
		"expected_parseval": 999
	}`
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", "-"}, strings.NewReader(badParseval), &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 for mismatched expected_parseval, got %d", code)
	}

	// Mismatched expected_convolution must fail closed.
	badConv := `{
		"id": "bad-conv",
		"mode": "convolution",
		"group": {"kind": "f2_vec", "dim": 2},
		"function": [1, 0, 1, 0],
		"function_g": [1, 1, 0, 0],
		"expected_convolution": [0, 0, 0, 0]
	}`
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", "-"}, strings.NewReader(badConv), &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 for mismatched expected_convolution, got %d", code)
	}
}

func TestAllGeneratedLeanDeclsAreReserved(t *testing.T) {
	t.Parallel()
	// Emit Lean for every mode (parseval+coset, convolution+coset, cap_bound F_3^1 and F_3^2)
	// and verify every top-level emitted declaration name (other than the exported theorem)
	// is rejected by validateLeanIdent so no future drift can reintroduce a collision.
	specs := []struct {
		name     string
		raw      string
		exported string
	}{
		{
			name:     "parseval_coset",
			raw:      `{"id":"p","mode":"parseval","group":{"kind":"f2_vec","dim":2},"function":[1,0,1,0],"coset_character":[1,0]}`,
			exported: "fourier_parseval_certificate",
		},
		{
			name:     "convolution_coset",
			raw:      `{"id":"c","mode":"convolution","group":{"kind":"f2_vec","dim":2},"function":[1,0,1,0],"function_g":[0,1,1,0],"coset_character":[1,0]}`,
			exported: "fourier_convolution_certificate",
		},
		{
			name:     "cap_bound_f3_1",
			raw:      `{"id":"b1","mode":"cap_bound","group":{"kind":"fp_vec","prime":3,"dim":1},"claimed_bound":2}`,
			exported: "fourier_cap_bound_certificate",
		},
		{
			name:     "cap_bound_f3_2",
			raw:      `{"id":"b2","mode":"cap_bound","group":{"kind":"fp_vec","prime":3,"dim":2},"claimed_bound":4}`,
			exported: "fourier_cap_bound_certificate",
		},
	}

	for _, sc := range specs {
		sc := sc
		t.Run(sc.name, func(t *testing.T) {
			t.Parallel()
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-", "-format", "lean"}, strings.NewReader(sc.raw), &stdout, &stderr); code != 0 {
				t.Fatalf("emit failed: code=%d stderr=%s", code, stderr.String())
			}
			inNamespace := false
			for _, line := range strings.Split(stdout.String(), "\n") {
				trimmed := strings.TrimSpace(line)
				if strings.HasPrefix(trimmed, "namespace ") {
					ns := strings.Fields(trimmed)[1]
					if err := validateLeanIdent(ns); err == nil {
						t.Errorf("emitted namespace %q is not rejected by validateLeanIdent", ns)
					}
					inNamespace = true
					continue
				}
				if strings.HasPrefix(trimmed, "end ") {
					inNamespace = false
					continue
				}
				if inNamespace {
					continue
				}
				fields := strings.Fields(trimmed)
				if len(fields) < 2 {
					continue
				}
				idx := 0
				if fields[0] == "private" {
					idx = 1
				}
				if idx+1 >= len(fields) {
					continue
				}
				kw := fields[idx]
				if kw == "def" || kw == "theorem" || kw == "structure" || kw == "abbrev" {
					decl := strings.TrimRight(fields[idx+1], ":")
					if decl == sc.exported {
						continue
					}
					if err := validateLeanIdent(decl); err == nil {
						t.Errorf("emitted declaration %q is not rejected by validateLeanIdent", decl)
					}
				}
			}
		})
	}
}

func TestMaxGroupOrderAndConductorPerformance(t *testing.T) {
	t.Parallel()

	t.Run("F2_6", func(t *testing.T) {
		t.Parallel()
		// Max group order: F_2^6 (order 64, exponent 2).
		vals64 := make([]string, 64)
		for i := range vals64 {
			if i%3 == 0 {
				vals64[i] = "1"
			} else {
				vals64[i] = "0"
			}
		}
		specF2_6 := `{"id":"max-f2-6","mode":"parseval","group":{"kind":"f2_vec","dim":6},"function":[` + strings.Join(vals64, ",") + `]}`
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-"}, strings.NewReader(specF2_6), &stdout, &stderr); code != 0 {
			t.Fatalf("F_2^6 failed: code=%d stderr=%s", code, stderr.String())
		}
	})

	t.Run("Z32", func(t *testing.T) {
		t.Parallel()
		// Max cyclotomic conductor: Z/32Z (order 32, conductor 32, phi(32)=16).
		vals32 := make([]string, 32)
		for i := range vals32 {
			if i == 0 || i == 7 {
				vals32[i] = "1"
			} else {
				vals32[i] = "0"
			}
		}
		specZ32 := `{"id":"max-z32","mode":"parseval","group":{"kind":"cyclic","order":32},"function":[` + strings.Join(vals32, ",") + `]}`
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-"}, strings.NewReader(specZ32), &stdout, &stderr); code != 0 {
			t.Fatalf("Z/32Z failed: code=%d stderr=%s", code, stderr.String())
		}
	})
}
