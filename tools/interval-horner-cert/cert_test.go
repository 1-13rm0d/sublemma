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
)

func TestHornerAdaptiveCertAndEmit(t *testing.T) {
	// P(x) = 1 - 0.5 x + 0.25 x^2 on x in [0, 1] (scaled by 1000).
	// True minimum on [0, 1] is at x=1 -> 0.75 (750).
	// Certify P(x) >= 700 with adaptive k_deg in [1, 3].
	spec := Spec{
		ID:           "horner-ge-demo",
		Scale:        "1000",
		Domain:       DomainSpec{Q: []string{"0", "1000"}},
		HornerCoeffs: []string{"1000", "-500", "250"},
		Seed:         "0",
		Sense:        "ge",
		Strict:       false,
		Target:       "700",
		MinKDeg:      1,
		KDeg:         3,
		MaxDepth:     16,
		MaxLeaves:    500,
	}
	vc, err := Certify(spec)
	if err != nil {
		t.Fatalf("Certify failed: %v", err)
	}
	if !vc.Result.OK || vc.Result.TotalLeaves < 1 || vc.Result.Hierarchical {
		t.Fatalf("unexpected result: %+v", vc.Result)
	}
	lean, err := vc.EmitLean()
	if err != nil {
		t.Fatalf("EmitLean failed: %v", err)
	}
	if !strings.Contains(lean, "theorem certified_bound : Exists") || !strings.Contains(lean, "decide +kernel") {
		t.Fatalf("emitted Lean missing expected theorem/decide:\n%s", lean)
	}
	if strings.Contains(lean, "sorry") || strings.Contains(lean, "native_decide") || strings.Contains(lean, "import ") {
		t.Fatalf("emitted Lean contains forbidden token")
	}
	leancore.Verify(t, "HornerGE.lean", lean)

	// Negative-domain upper bound: P(x) = -x^2 + 0.5x + 1 on x in [-1, 1], P(x) <= 1.1 (1100) with strict=true.
	specLE := Spec{
		ID:           "horner-le-neg",
		Scale:        "1000",
		Domain:       DomainSpec{Q: []string{"-1000", "1000"}},
		HornerCoeffs: []string{"1000", "500", "-1000"},
		Sense:        "le",
		Strict:       true,
		Target:       "1200",
		MinKDeg:      2,
		KDeg:         3,
		MaxDepth:     16,
		MaxLeaves:    1000,
	}
	vcLE, err := Certify(specLE)
	if err != nil {
		t.Fatalf("Certify LE failed: %v", err)
	}
	leanLE, err := vcLE.EmitLean()
	if err != nil {
		t.Fatalf("EmitLean LE failed: %v", err)
	}
	leancore.Verify(t, "HornerLENeg.lean", leanLE)
}

func TestMultivariate3DBoxSplitAndEmit(t *testing.T) {
	// f(q, r, h) = 1000 + (q/S)^2 + (r/S)^2 + (h/S)^2 - (q/S)*(r/S) - (r/S)*(h/S) on [0,1]^3.
	// Minimum is >= 500; with coarse boxes, interval arithmetic needs splits along q, r, h.
	spec := Spec{
		ID:    "box3d-demo",
		Scale: "1000",
		Domain: DomainSpec{
			Q: []string{"0", "1000"},
			R: []string{"0", "1000"},
			H: []string{"0", "1000"},
		},
		Terms: []TermSpec{
			{Coeff: "1000", EQ: 0, ER: 0, EH: 0},
			{Coeff: "1000", EQ: 2, ER: 0, EH: 0},
			{Coeff: "1000", EQ: 0, ER: 2, EH: 0},
			{Coeff: "1000", EQ: 0, ER: 0, EH: 2},
			{Coeff: "-1000", EQ: 1, ER: 1, EH: 0},
			{Coeff: "-1000", EQ: 0, ER: 1, EH: 1},
		},
		Sense:     "ge",
		Target:    "400",
		MaxDepth:  15,
		MaxLeaves: 2000,
	}
	vc, err := Certify(spec)
	if err != nil {
		t.Fatalf("3D Certify failed: %v", err)
	}
	lean, err := vc.EmitLean()
	if err != nil {
		t.Fatalf("3D EmitLean failed: %v", err)
	}
	if !strings.Contains(lean, "BoxTree.splitQ") || !strings.Contains(lean, "BoxTree.splitR") || !strings.Contains(lean, "BoxTree.splitH") {
		t.Fatalf("expected 3-axis splits in 3D BoxTree, got leaves=%d", vc.Result.TotalLeaves)
	}
	leancore.Verify(t, "Box3D.lean", lean)
}

func TestHierarchicalTwoLevelStitch(t *testing.T) {
	// Tight lower bound on P(x) = 1 - x + x^2 (min = 0.75 at x = 0.5) on [0, 1] scaled by 1000.
	// Requiring P(x) >= 735 forces many dyadic splits, triggering 2-level hierarchical stitching
	// with max_leaves_per_chunk=4 and max_chunks_per_band=2.
	spec := Spec{
		ID:                "hier-stitch",
		Scale:             "1000",
		Domain:            DomainSpec{Q: []string{"0", "1000"}},
		HornerCoeffs:      []string{"1000", "-1000", "1000"},
		Sense:             "ge",
		Target:            "735",
		KDeg:              3,
		MaxDepth:          16,
		MaxLeaves:         2000,
		MaxLeavesPerChunk: 4,
		MaxChunksPerBand:  2,
	}
	vc, err := Certify(spec)
	if err != nil {
		t.Fatalf("Certify failed: %v", err)
	}
	if !vc.Result.Hierarchical || vc.Result.NumChunks < 3 || vc.Result.NumBands < 2 || vc.Result.MaxChunkLeaves > 4 {
		t.Fatalf("expected multi-band hierarchical stitch, got %+v", vc.Result)
	}
	lean, err := vc.EmitLean()
	if err != nil {
		t.Fatalf("EmitLean failed: %v", err)
	}
	for _, want := range []string{"namespace Band_0", "namespace Band_1", "Internal.exists_splitQ", "Internal.Band_0.chunk_0"} {
		if !strings.Contains(lean, want) {
			t.Fatalf("hierarchical Lean missing %q", want)
		}
	}
	leancore.Verify(t, "HierStitch.lean", lean)
}

func TestTamperAndSoundnessNegativeControls(t *testing.T) {
	base := Spec{
		ID:           "tamper-base",
		Scale:        "1000",
		Domain:       DomainSpec{Q: []string{"0", "1000"}},
		HornerCoeffs: []string{"1000", "-1000", "1000"},
		Sense:        "ge",
		Target:       "700",
		KDeg:         3,
		MaxDepth:     12,
		MaxLeaves:    500,
	}
	vc, err := Certify(base)
	if err != nil {
		t.Fatalf("base Certify failed: %v", err)
	}

	t.Run("mutated_target_bound_rejected", func(t *testing.T) {
		bad := base
		bad.Target = "760" // > true min 750
		if _, err := Certify(bad); err == nil {
			t.Fatal("expected Certify to reject false target bound 760 > 750")
		}
		badPS, err := validateSpec(bad)
		if err != nil {
			t.Fatal(err)
		}
		if err := VerifyTree(badPS, vc.Root, badPS.Q, badPS.R, badPS.H); err == nil {
			t.Fatal("expected VerifyTree to reject certified tree against mutated target")
		}
	})

	t.Run("mutated_horner_coeff_rejected", func(t *testing.T) {
		bad := base
		bad.HornerCoeffs = []string{"900", "-1000", "1000"} // lowers min to 650 < 700
		badPS, err := validateSpec(bad)
		if err != nil {
			t.Fatal(err)
		}
		if err := VerifyTree(badPS, vc.Root, badPS.Q, badPS.R, badPS.H); err == nil {
			t.Fatal("expected VerifyTree to reject mutated Horner coefficient")
		}
	})

	t.Run("mutated_split_midpoint_rejected", func(t *testing.T) {
		badNode := &BoxNode{
			Axis:  AxisQ,
			Mid:   big.NewInt(1500), // outside [0, 1000]
			Left:  &BoxNode{Axis: AxisLeaf, KDeg: 3, Leaves: 1},
			Right: &BoxNode{Axis: AxisLeaf, KDeg: 3, Leaves: 1},
		}
		if err := VerifyTree(vc.Spec, badNode, vc.Spec.Q, vc.Spec.R, vc.Spec.H); err == nil {
			t.Fatal("expected VerifyTree to reject out-of-bounds midpoint")
		}
	})

	t.Run("mutated_leaf_kdeg_rejected", func(t *testing.T) {
		for _, badK := range []int{0, 4} {
			badNode := &BoxNode{Axis: AxisLeaf, KDeg: badK, Leaves: 1}
			if err := VerifyTree(vc.Spec, badNode, vc.Spec.Q, vc.Spec.R, vc.Spec.H); err == nil {
				t.Fatalf("expected VerifyTree to reject invalid leaf kDeg=%d", badK)
			}
		}
	})

	t.Run("linter_rejects_tampered_lean", func(t *testing.T) {
		good, err := vc.EmitLean()
		if err != nil {
			t.Fatal(err)
		}
		for _, tc := range []struct{ name, src string }{
			{"sorry", good + "\ntheorem cheat : False := by sorry\n"},
			{"native_decide", strings.ReplaceAll(good, "decide +kernel", "native_decide")},
			{"qualified_ofReduceBool", good + "\ndef x := Lean.ofReduceBool\n"},
			{"qualified_sorryAx", good + "\ndef x := _root_.sorryAx\n"},
			{"import", "import Mathlib\n" + good},
			{"axiom", "axiom evil : False\n" + good},
			{"eval_cmd", good + "\n#eval 1\n"},
			{"infix", good + "\ninfix:50 " + `" ~ " => Eq`},
			{"export", good + "\nexport Nat (add)\n"},
			{"attribute", good + "\n@[simp] def sneaky := 1\n"},
			{"non_ascii", good + "\n-- non-ascii: ≤\n"},
			{"unbalanced", good + "\n(\n"},
		} {
			if err := lintLeanSource(tc.src); err == nil {
				t.Fatalf("expected lintLeanSource to reject tampered Lean (%s)", tc.name)
			}
		}
	})

	t.Run("kernel_tamper_rejected", func(t *testing.T) {
		good, err := vc.EmitLean()
		if err != nil {
			t.Fatal(err)
		}
		leancore.AssertTamperRejected(t, good, "def target : Int := 700", "def target : Int := 760")
		leancore.AssertTamperRejected(t, good, "def hornerCoeffs : List Int := [1000, (-1000), 1000]", "def hornerCoeffs : List Int := [900, (-1000), 1000]")
	})
}

func TestStrictSpecAndCLI(t *testing.T) {
	t.Run("strict_json_and_spec_limits", func(t *testing.T) {
		for _, raw := range []string{
			`{"scale":"1000","domain":{"q":["0","1000"]},"horner_coeffs":["1000"],"sense":"ge","target":"0","unknown":1}`,
			`{"scale":"1000","scale":"1000","domain":{"q":["0","1000"]},"horner_coeffs":["1000"],"sense":"ge","target":"0"}`,
			`{"scale":"1000","domain":{"q":["0","1000"]},"horner_coeffs":[null],"sense":"ge","target":"0"}`,
			`{"scale":"1000","domain":{"q":["0","1000"]},"horner_coeffs":["1000"],"sense":"ge","target":"0"}{}`,
		} {
			if _, err := decodeSpec(strings.NewReader(raw)); err == nil {
				t.Fatalf("expected decodeSpec to reject %s", raw)
			}
		}
		for _, bad := range []Spec{
			{Scale: "0", Domain: DomainSpec{Q: []string{"0", "10"}}, HornerCoeffs: []string{"1"}, Sense: "ge", Target: "0"},
			{Scale: "10", Domain: DomainSpec{Q: []string{"10", "0"}}, HornerCoeffs: []string{"1"}, Sense: "ge", Target: "0"},
			{Scale: "10", Domain: DomainSpec{Q: []string{"0", "10"}}, HornerCoeffs: []string{"1"}, Sense: "ge", Target: "0", MaxLeavesPerChunk: 131},
			{Scale: "10", Domain: DomainSpec{Q: []string{"0", "10"}}, HornerCoeffs: []string{"1"}, Terms: []TermSpec{{Coeff: "1"}}, Sense: "ge", Target: "0"},
			{Scale: "10", Domain: DomainSpec{Q: []string{"0", "10"}}, Sense: "ge", Target: "0"},
			{Scale: "10", Domain: DomainSpec{Q: []string{"0", "10"}}, HornerCoeffs: []string{"1"}, Sense: "eq", Target: "0"},
			{Scale: "10", Domain: DomainSpec{Q: []string{"0", "10"}}, HornerCoeffs: []string{"1"}, Sense: "ge", Target: "0", Theorem: "sorry"},
			{Scale: "10", Domain: DomainSpec{Q: []string{"0", "10"}}, HornerCoeffs: []string{"1"}, Sense: "ge", Target: "0", Namespace: "A.sorryAx"},
			{Scale: "10", Domain: DomainSpec{Q: []string{"0", "10"}}, HornerCoeffs: []string{"1"}, Sense: "ge", Target: "0", Namespace: "Lean.ofReduceBool"},
		} {
			if _, err := validateSpec(bad); err == nil {
				t.Fatalf("expected validateSpec to reject %+v", bad)
			}
		}
	})

	t.Run("cli_stdin_file_emit_and_noclobber", func(t *testing.T) {
		dir := t.TempDir()
		specFile := filepath.Join(dir, "spec.json")
		emitFile := filepath.Join(dir, "proof.lean")
		specJSON := `{"id":"cli-test","scale":"1000","domain":{"q":["0","1000"]},"horner_coeffs":["1000","-500","250"],"sense":"ge","target":"700"}`
		if err := os.WriteFile(specFile, []byte(specJSON), 0o600); err != nil {
			t.Fatal(err)
		}

		// File -spec + -emit + -format json
		var out, errBuf bytes.Buffer
		if code := run([]string{"-spec", specFile, "-emit", emitFile, "-format", "json"}, strings.NewReader(""), &out, &errBuf); code != 0 {
			t.Fatalf("run failed code=%d stderr=%s", code, errBuf.String())
		}
		var res CertResult
		if err := json.Unmarshal(out.Bytes(), &res); err != nil || !res.OK || res.EmittedPath != emitFile || res.EmittedBytes == 0 {
			t.Fatalf("bad json output: %v %s", err, out.String())
		}

		// No-clobber: second write to same emitFile must fail with exit 2.
		out.Reset()
		errBuf.Reset()
		if code := run([]string{"-spec", specFile, "-emit", emitFile}, strings.NewReader(""), &out, &errBuf); code != 2 {
			t.Fatalf("expected no-clobber exit 2, got %d", code)
		}

		// Alias rejection: -emit == -spec must fail with exit 2.
		out.Reset()
		errBuf.Reset()
		if code := run([]string{"-spec", specFile, "-emit", specFile}, strings.NewReader(""), &out, &errBuf); code != 2 {
			t.Fatalf("expected alias exit 2, got %d", code)
		}

		// Stdin -spec - + -format text
		out.Reset()
		errBuf.Reset()
		if code := run([]string{"-spec", "-", "-format", "text"}, strings.NewReader(specJSON), &out, &errBuf); code != 0 {
			t.Fatalf("stdin text run failed code=%d stderr=%s", code, errBuf.String())
		}
		if !strings.Contains(out.String(), "interval-horner-cert cli-test") {
			t.Fatalf("unexpected text output: %s", out.String())
		}
	})
}
