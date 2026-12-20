package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestIsqrt(t *testing.T) {
	cases := []struct {
		n, want uint64
	}{
		{0, 0},
		{1, 1},
		{2, 1},
		{3, 1},
		{4, 2},
		{15, 3},
		{16, 4},
		{17, 4},
		{20_000_000, 4472},
		{100_000_000, 10_000},
		{100_000_001, 10_000},
		{99_999_999, 9999},
	}
	for _, tc := range cases {
		if got := isqrt(tc.n); got != tc.want {
			t.Errorf("isqrt(%d) = %d, want %d", tc.n, got, tc.want)
		}
	}
}

func TestCeilLogScaledMatchesMath(t *testing.T) {
	for _, m := range []uint64{2, 3, 5, 17, 4463, 10_000_000, 16_777_215, 16_777_216, 20_000_000, 100_000_000} {
		const scale = 1_000_000
		e, c, err := ceilLogScaled(m, scale)
		if err != nil {
			t.Fatalf("ceilLogScaled(%d): %v", m, err)
		}
		if (uint64(1)<<uint(e)) > m || m >= (uint64(2)<<uint(e)) {
			t.Fatalf("bad exponent e=%d for m=%d", e, m)
		}
		want := float64(scale) * math.Log(float64(m))
		if float64(c) < want {
			t.Errorf("m=%d: c=%d < scale*log(m)=%.4f", m, c, want)
		}
		if float64(c)-want > 5.0 {
			t.Errorf("m=%d: c=%d unexpectedly loose vs %.4f", m, c, want)
		}
	}
}

func TestSpecValidationRejections(t *testing.T) {
	cases := []struct {
		name string
		spec Spec
	}{
		{"zero_lo", Spec{Lo: 0, Hi: 1000}},
		{"lo_ge_hi", Spec{Lo: 1000, Hi: 1000}},
		{"hi_over_cap", Spec{Lo: 1000, Hi: maxSupportedHi + 1}},
		{"subw_not_mult64", Spec{Lo: 1000, Hi: 5000, SubW: 100}},
		{"subw_too_big", Spec{Lo: 1000, Hi: 5000, SubW: 131072}},
		{"bad_namespace", Spec{Lo: 1000, Hi: 5000, Namespace: "Bad..Name"}},
		{"bad_theorem_dot", Spec{Lo: 1000, Hi: 5000, Theorem: "Ns.thm"}},
		{"bad_theorem_space", Spec{Lo: 1000, Hi: 5000, Theorem: "a b"}},
		{"reserved_theorem_internal", Spec{Lo: 1000, Hi: 5000, Theorem: "Internal"}},
		{"lo_le_sqrt_hi", Spec{Lo: 10, Hi: 1000}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			s := tc.spec
			if err := s.NormalizeAndValidate(); err == nil {
				t.Fatalf("expected validation error for %+v", tc.spec)
			}
		})
	}
}

func TestGenerateAndEmitSmallRange(t *testing.T) {
	spec := Spec{
		Lo:           100_000,
		Hi:           102_000,
		SubW:         64,
		SubsPerBlock: 4,
		Scale:        1_000_000,
		Namespace:    "ChebTestNs",
		Theorem:      "theta_100k_102k",
	}
	cert, err := Generate(spec)
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}
	if cert.SmallBound != isqrt(102_000) {
		t.Fatalf("SmallBound=%d, want %d", cert.SmallBound, isqrt(102_000))
	}
	if cert.MinMarginNum.Sign() <= 0 {
		t.Fatalf("expected positive min margin, got %s", cert.MinMarginNum.String())
	}
	lean := cert.EmitLean()
	for _, want := range []string{
		"import Mathlib",
		"namespace ChebTestNs",
		"namespace Internal",
		"def logTanNat",
		"def checkChunkSumTan",
		"def checkChunkBoundTan",
		"private lemma smallPrimes_complete_chunk",
		"end Internal",
		"theorem theta_100k_102k (x : ℝ) (hx : (100000 : ℝ) < x)\n    (hx' : x ≤ 102000) : Chebyshev.theta x < x :=\n  Internal.main_proof x hx hx'",
		"end ChebTestNs",
	} {
		if !strings.Contains(lean, want) {
			t.Errorf("emitted Lean missing %q", want)
		}
	}
	for _, forbid := range []string{"sorry", "native_decide", "maxHeartbeats", "admit", "axiom "} {
		if strings.Contains(lean, forbid) {
			t.Errorf("emitted Lean contains forbidden token %q", forbid)
		}
	}
}

func TestGenerateRejectsTooWideSubBlock(t *testing.T) {
	spec := Spec{
		Lo:           500,
		Hi:           2000,
		SubW:         64,
		SubsPerBlock: 4,
		Scale:        1_000_000,
	}
	if _, err := Generate(spec); err == nil || !strings.Contains(err.Error(), "bound_failed") {
		t.Fatalf("expected bound_failed for too-wide sub-block, got %v", err)
	}
}

func TestGenerateTailOnlyPhase2(t *testing.T) {
	spec := Spec{
		Lo:           100_000,
		Hi:           100_050,
		SubW:         64,
		SubsPerBlock: 4,
		Scale:        1_000_000,
		Namespace:    "TailNs",
		Theorem:      "tail_only",
	}
	cert, err := Generate(spec)
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}
	if len(cert.P2Blocks) != 0 || cert.P2Tail == nil {
		t.Fatalf("expected tail-only phase 2, got blocks=%d tail=%v", len(cert.P2Blocks), cert.P2Tail)
	}
	lean := cert.EmitLean()
	if !strings.Contains(lean, "theorem tail_only") || strings.Contains(lean, "sorry") {
		t.Fatalf("bad tail-only Lean output")
	}
}

func TestRegressionTwentyMillionNumbers(t *testing.T) {
	spec := Spec{
		Lo:           10_000_000,
		Hi:           20_000_000,
		SubW:         512,
		SubsPerBlock: 128,
		Scale:        1_000_000,
		Namespace:    "LL_DecompF6565",
		Theorem:      "theta_lt_of_le_twenty_million_F6565",
	}
	cert, err := Generate(spec)
	if err != nil {
		t.Fatalf("Generate(10M..20M): %v", err)
	}
	if cert.AccSmall.String() != "4386962704" {
		t.Errorf("AccSmall = %s, want 4386962704", cert.AccSmall.String())
	}
	if cert.AccLo.String() != "9995556735819" {
		t.Errorf("AccLo = %s, want 9995556735819", cert.AccLo.String())
	}
	if cert.AccHi.String() != "19996231895323" {
		t.Errorf("AccHi = %s, want 19996231895323", cert.AccHi.String())
	}
	if len(cert.P1Blocks) != 153 || len(cert.P2Blocks) != 153 {
		t.Errorf("blocks p1=%d p2=%d, want 153/153", len(cert.P1Blocks), len(cert.P2Blocks))
	}
	lean := cert.EmitLean()
	if len(lean) > 200_000 {
		t.Errorf("emitted 20M Lean unexpectedly large: %d bytes (want <= 200000)", len(lean))
	}
}

func TestLogTanNatBoundsAndErrors(t *testing.T) {
	if _, err := logTanNat(0, 10, 1_000_000, 100); err == nil {
		t.Fatal("expected error for lo0=0")
	}
	if _, err := logTanNat(100, 99, 1_000_000, 100); err == nil {
		t.Fatal("expected error for m < lo0")
	}
	// At m == lo0, tangent bound equals c0 exactly.
	got, err := logTanNat(1000, 1000, 1_000_000, 6907756)
	if err != nil {
		t.Fatalf("logTanNat(1000, 1000): %v", err)
	}
	if got.Uint64() != 6907756 {
		t.Fatalf("logTanNat(1000, 1000) = %s, want 6907756", got.String())
	}
	// Verify upper bound property: logTanNat(lo0, m, S, c0) >= S * log(m) when c0 >= S * log(lo0).
	const scale = 1_000_000
	_, c0, err := ceilLogScaled(1_000_000, scale)
	if err != nil {
		t.Fatalf("ceilLogScaled: %v", err)
	}
	ub, err := logTanNat(1_000_000, 1_065_535, scale, c0)
	if err != nil {
		t.Fatalf("logTanNat: %v", err)
	}
	want := float64(scale) * math.Log(1_065_535)
	if float64(ub.Uint64()) < want {
		t.Fatalf("logTanNat=%s < scale*log(m)=%.4f", ub.String(), want)
	}
}

func TestExactFallbackOnTightRanges(t *testing.T) {
	cases := []struct {
		name string
		spec Spec
	}{
		{"tight_466_467", Spec{Lo: 466, Hi: 467, SubW: 64, SubsPerBlock: 1}},
		{"tight_2172_2236", Spec{Lo: 2172, Hi: 2236, SubW: 64, SubsPerBlock: 4}},
		{"tight_237641_238153", Spec{Lo: 237641, Hi: 238153}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			s := tc.spec
			if err := s.NormalizeAndValidate(); err != nil {
				t.Fatalf("NormalizeAndValidate(%s): %v", tc.name, err)
			}
			sb := isqrt(s.Hi)
			td := isqrt(sb) + 1
			ps := primesUpTo(s.Hi)
			var smallPrimes []uint64
			var smallEs []int
			var smallCs []uint64
			accSmall := new(big.Int)
			for _, p := range ps {
				if p > sb {
					break
				}
				e, c, err := ceilLogScaled(p, s.Scale)
				if err != nil {
					t.Fatalf("ceilLogScaled(%d): %v", p, err)
				}
				smallPrimes = append(smallPrimes, p)
				smallEs = append(smallEs, e)
				smallCs = append(smallCs, c)
				accSmall.Add(accSmall, new(big.Int).SetUint64(c))
			}
			if _, err := generateWithMode(s, ps, sb, td, smallPrimes, smallEs, smallCs, accSmall, true); !errors.Is(err, errBoundCheck) {
				t.Fatalf("expected tangent mode to fail with errBoundCheck for %s, got %v", tc.name, err)
			}
			cert, err := Generate(tc.spec)
			if err != nil {
				t.Fatalf("Generate(%s) failed: %v", tc.name, err)
			}
			for i, blk := range cert.P1Blocks {
				if !blk.Exact {
					t.Fatalf("%s P1Blocks[%d] not exact after fallback", tc.name, i)
				}
			}
			for i, blk := range cert.P2Blocks {
				if !blk.Exact {
					t.Fatalf("%s P2Blocks[%d] not exact after fallback", tc.name, i)
				}
			}
			lean := cert.EmitLean()
			if !strings.Contains(lean, "end Internal") || strings.Contains(lean, "sorry") {
				t.Fatalf("invalid Lean output for %s", tc.name)
			}
		})
	}
}

func TestSmallestIntervalAndInternalNameIsolation(t *testing.T) {
	// (2, 3] has empty P1Blocks, empty P2Blocks, both tails non-nil, and theorem name matching an internal def.
	spec := Spec{
		Lo:           2,
		Hi:           3,
		SubW:         64,
		SubsPerBlock: 4,
		Namespace:    "ChebyshevThetaCert",
		Theorem:      "logTanNat",
	}
	cert, err := Generate(spec)
	if err != nil {
		t.Fatalf("Generate(2..3): %v", err)
	}
	if len(cert.P1Blocks) != 0 || len(cert.P2Blocks) != 0 {
		t.Fatalf("expected empty blocks for (2,3], got p1=%d p2=%d", len(cert.P1Blocks), len(cert.P2Blocks))
	}
	lean := cert.EmitLean()
	for _, want := range []string{
		"namespace Internal",
		"end Internal",
		"theorem logTanNat (x : ℝ) (hx : (2 : ℝ) < x)\n    (hx' : x ≤ 3) : Chebyshev.theta x < x :=",
		"theta_cast_step (a := 1) (b := 1)",
	} {
		if !strings.Contains(lean, want) {
			t.Errorf("emitted (2,3] Lean missing %q", want)
		}
	}
}

func TestCLISpecAndNoClobber(t *testing.T) {
	dir := t.TempDir()
	emitPath := filepath.Join(dir, "proof.lean")
	var out, errBuf bytes.Buffer
	code := run(
		[]string{"-lo", "100000", "-hi", "102000", "-subw", "64", "-subs-per-block", "4", "-emit", emitPath},
		strings.NewReader(""),
		&out,
		&errBuf,
	)
	if code != 0 {
		t.Fatalf("run exited %d: %s", code, errBuf.String())
	}
	var sum outputSummary
	if err := json.Unmarshal(out.Bytes(), &sum); err != nil {
		t.Fatalf("decode output: %v", err)
	}
	if !sum.OK || sum.EmittedBytes == 0 {
		t.Fatalf("unexpected summary: %+v", sum)
	}
	if _, err := os.Stat(emitPath); err != nil {
		t.Fatalf("missing emitted file: %v", err)
	}
	// Second run must fail closed (no-clobber).
	out.Reset()
	errBuf.Reset()
	code = run(
		[]string{"-lo", "100000", "-hi", "102000", "-subw", "64", "-subs-per-block", "4", "-emit", emitPath},
		strings.NewReader(""),
		&out,
		&errBuf,
	)
	if code != 2 {
		t.Fatalf("expected no-clobber exit 2, got %d", code)
	}
}

func TestCLISpecStdinRejectsUnknownAndTrailing(t *testing.T) {
	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-"}, strings.NewReader(`{"lo":1000,"hi":2000,"bogus":1}`), &out, &errBuf)
	if code != 2 {
		t.Fatalf("expected exit 2 on unknown field, got %d", code)
	}
	out.Reset()
	errBuf.Reset()
	code = run([]string{"-spec", "-"}, strings.NewReader(`{"lo":1000,"hi":2000} {}`), &out, &errBuf)
	if code != 2 {
		t.Fatalf("expected exit 2 on trailing token, got %d", code)
	}
}
