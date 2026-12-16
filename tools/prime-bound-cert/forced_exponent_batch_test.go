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

func testRatMap(num, den *big.Int) map[string]any {
	return map[string]any{
		"num": num.String(),
		"den": den.String(),
	}
}

func buildQ547BatchSpec(t *testing.T, uNum, uDen *big.Int, thmName string) []byte {
	t.Helper()
	// R(24) = 2^25 / (2^24 + 1) = 33554432 / 16777217
	tNum := big.NewInt(33554432)
	tDen := big.NewInt(16777217)

	propPrimes := []uint64{61, 599, 1109}
	gProd := ExactRat{Num: big.NewInt(1), Den: big.NewInt(1)}
	var inputFactors []map[string]any
	var proposals []map[string]any
	for _, p := range propPrimes {
		g := exactRatPrimePowerFactor(p, 2)
		h := exactRatPrimePowerFactor(p, 3)
		gProd = exactRatMulReduced(gProd, g)
		inputFactors = append(inputFactors, map[string]any{
			"prime":  p,
			"factor": testRatMap(g.Num, g.Den),
		})
		proposals = append(proposals, map[string]any{
			"prime":           p,
			"forced_exponent": 2,
			"best_factor":     testRatMap(g.Num, g.Den),
			"alt_factor":      testRatMap(h.Num, h.Den),
		})
	}
	// Remainder factor = U / (g_61 * g_599 * g_1109) so product == U exactly.
	remNum := new(big.Int).Mul(uNum, gProd.Den)
	remDen := new(big.Int).Mul(uDen, gProd.Num)
	g := new(big.Int).GCD(nil, nil, remNum, remDen)
	remNum.Quo(remNum, g)
	remDen.Quo(remDen, g)
	inputFactors = append(inputFactors, map[string]any{
		"factor": testRatMap(remNum, remDen),
	})

	spec := map[string]any{
		"mode":               modeForcedExponentBatch,
		"theorem_name":       thmName,
		"target":             testRatMap(tNum, tDen),
		"common_upper_bound": testRatMap(uNum, uDen),
		"input_factors":      inputFactors,
		"fixed_tags": []map[string]any{
			{"prime": 3, "exponent": 1},
			{"prime": 5, "exponent": 1},
			{"prime": 7, "exponent": 1},
			{"prime": 13, "exponent": 1},
			{"prime": 11, "exponent": 2},
			{"prime": 547, "exponent": 2},
			{"prime": 29, "exponent": 2},
			{"prime": 31, "exponent": 2},
			{"prime": 41, "exponent": 2},
		},
		"proposals":       proposals,
		"collision_prime": 61,
	}
	raw, err := json.Marshal(spec)
	if err != nil {
		t.Fatalf("marshal Q=547^2 spec: %v", err)
	}
	return raw
}

func TestForcedExponentBatchQ547AndLean(t *testing.T) {
	// Exact upper bound:
	// U = 2.000001206053 > R(24) = 33554432/16777217.
	uNum := big.NewInt(2000001206053)
	uDen := big.NewInt(1000000000000)
	specBytes := buildQ547BatchSpec(t, uNum, uDen, "q547_forced_batch")

	leanPath := filepath.Join(t.TempDir(), "Q547ForcedBatch.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-emit", leanPath}, bytes.NewReader(specBytes), &stdout, &stderr)
	if code != exitOK {
		t.Fatalf("expected exit 0, got %d; stdout=%s stderr=%s", code, stdout.String(), stderr.String())
	}

	var res Result
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v\nstdout=%s", err, stdout.String())
	}
	if !res.OK || res.ForcedBatchStatus != "contradiction" {
		t.Fatalf("expected contradiction OK=true, got %+v", res)
	}
	if res.ForcedCollisionPrime != 61 || res.ForcedCollisionCap != 2 || res.ForcedCollisionIncoming != 3 {
		t.Fatalf("unexpected collision details: %+v", res)
	}
	if len(res.ForcedCollisionSources) != 3 {
		t.Fatalf("expected 3 collision sources (11^2, 599^2, 1109^2), got %+v", res.ForcedCollisionSources)
	}

	// Markdown format check
	var mdOut, mdErr bytes.Buffer
	if code := run([]string{"-spec", "-", "-format", "markdown"}, bytes.NewReader(specBytes), &mdOut, &mdErr); code != exitOK {
		t.Fatalf("markdown failed (%d): %s", code, mdErr.String())
	}
	if !strings.Contains(mdOut.String(), "Forced-exponent batch: `contradiction`") || !strings.Contains(mdOut.String(), "collision prime `61`") {
		t.Fatalf("unexpected markdown:\n%s", mdOut.String())
	}

	// Verify emitted Lean 4 proof in real Lean 4 core
	emitted, err := os.ReadFile(leanPath)
	if err != nil {
		t.Fatalf("read emitted lean: %v", err)
	}
	leanSrc := string(emitted)
	if !strings.HasPrefix(leanSrc, "import Init\n") {
		t.Fatalf("expected Bare Init import, got:\n%.80s", leanSrc)
	}
	if strings.Contains(leanSrc, "Mathlib") || strings.Contains(leanSrc, "sorry") || strings.Contains(leanSrc, "native_decide") {
		t.Fatalf("emitted Lean contains forbidden token")
	}
	leancore.Verify(t, "Q547ForcedBatch.lean", leanSrc)

	// Tamper-rejection controls in real Lean 4
	// Control A: weaken U so p=1109 no longer passes U * h < target * g independently
	leancore.AssertTamperRejected(t, leanSrc,
		"feBatch_checkProposals 2000001206053 1000000000000",
		"feBatch_checkProposals 2000005000000 1000000000000")

	// Control B: duplicate source (11, (2, 1)) in feBatch_sources
	leancore.AssertTamperRejected(t, leanSrc, "(599, (2, 1))", "(11, (2, 1))")

	// Control C: corrupt collision source valuation 1 -> 2 (61^2 does not divide 11^2 + 1)
	leancore.AssertTamperRejected(t, leanSrc, "(11, (2, 1))", "(11, (2, 2))")

	// Control D: corrupt collision cap 2 -> 3 (3 < 3 is false)
	leancore.AssertTamperRejected(t, leanSrc, "decide (2 < feBatch_sumVals srcs)", "decide (3 < feBatch_sumVals srcs)")

	// Control E: forge tiny alt_factor (1/1000000) instead of (61^3+1)/61^3
	leancore.AssertTamperRejected(t, leanSrc, "(226982, 226981)", "(1, 1000000)")
}

func TestForcedExponentBatchQ17Inconclusive(t *testing.T) {
	// Q = 17^2 fixture:
	// Fixed tags: 3^1, 5^1, 7^1, 13^1, 11^2, 17^2, 31^2, 967^3.
	// Incoming valuations at (3,5,7,11,13) are (1,1,1,2,1) -> no collision, inconclusive!
	spec := map[string]any{
		"mode":               modeForcedExponentBatch,
		"theorem_name":       "q17_inconclusive",
		"target":             testRatMap(big.NewInt(33554432), big.NewInt(16777217)),
		"common_upper_bound": testRatMap(big.NewInt(2006989025394), big.NewInt(1000000000000)),
		"input_factors": []map[string]any{
			{"factor": testRatMap(big.NewInt(2006989025394), big.NewInt(1000000000000))},
		},
		"fixed_tags": []map[string]any{
			{"prime": 3, "exponent": 1},
			{"prime": 5, "exponent": 1},
			{"prime": 7, "exponent": 1},
			{"prime": 13, "exponent": 1},
			{"prime": 11, "exponent": 2},
			{"prime": 17, "exponent": 2},
			{"prime": 31, "exponent": 2},
			{"prime": 967, "exponent": 3},
		},
		"proposals": []map[string]any{},
	}
	raw, err := json.Marshal(spec)
	if err != nil {
		t.Fatalf("marshal Q=17^2 spec: %v", err)
	}
	emitPath := filepath.Join(t.TempDir(), "should_not_exist.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, bytes.NewReader(raw), &stdout, &stderr)
	if code != exitRejected {
		t.Fatalf("expected exit %d for inconclusive Q=17^2, got %d; stdout=%s stderr=%s", exitRejected, code, stdout.String(), stderr.String())
	}
	if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
		t.Fatalf("expected no emitted file for inconclusive fixture, stat err=%v", err)
	}
	var res Result
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v", err)
	}
	if res.OK || res.ForcedBatchStatus != "inconclusive" || res.Reason != "inconclusive" {
		t.Fatalf("expected inconclusive result, got %+v", res)
	}
}

func TestForcedExponentBatchRejectsCombinedDiscountsAndTampering(t *testing.T) {
	// Combined-discount rejection: choose U = 2.000003 > R(24).
	// For p=61: U * h_61 / g_61 ~= 1.999474 < R(24) (passes individually).
	// For p=599: U * h_599 / g_599 ~= 1.9999974 < R(24) (passes individually).
	// For p=1109: U * h_1109 / g_1109 ~= 2.00000138 > R(24) (FAILS individually!),
	// even though U * (h_61/g_61) * (h_1109/g_1109) < R(24).
	// Checker MUST reject p=1109 as proposal_not_independently_forced!
	combinedSpec := buildQ547BatchSpec(t, big.NewInt(2000003), big.NewInt(1000000), "combined_discount_reject")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json"}, bytes.NewReader(combinedSpec), &stdout, &stderr)
	if code != exitRejected {
		t.Fatalf("expected exit %d for combined-discount rejection, got %d", exitRejected, code)
	}
	var res Result
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v", err)
	}
	if res.OK || res.Reason != "proposal_not_independently_forced" || res.ForcedBatchStatus != "rejected" {
		t.Fatalf("expected proposal_not_independently_forced rejection, got %+v", res)
	}

	// Forged tiny alt_factor (1/1000000) must be rejected as invalid_alt_factor
	forgedAltSpec := `{
  "mode": "forced_exponent_batch",
  "target": {"num": "33554432", "den": "16777217"},
  "common_upper_bound": {"num": "2000005", "den": "1000000"},
  "input_factors": [
    {"prime": 61, "factor": {"num": "3722", "den": "3721"}},
    {"factor": {"num": "1", "den": "1"}}
  ],
  "fixed_tags": [{"prime": 11, "exponent": 2}],
  "proposals": [{"prime": 61, "forced_exponent": 2, "best_factor": {"num": "3722", "den": "3721"}, "alt_factor": {"num": "1", "den": "1000000"}}]
}`
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(forgedAltSpec), &stdout, &stderr); code != exitRejected {
		t.Fatalf("expected exit %d for forged tiny alt_factor, got %d; stderr=%s", exitRejected, code, stderr.String())
	}
	res = Result{}
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v", err)
	}
	if res.Reason != "invalid_alt_factor" {
		t.Fatalf("expected invalid_alt_factor, got %+v", res)
	}

	// Non-separable proposal (omit prime 61 from input_factors)
	nonSepSpec := `{
  "mode": "forced_exponent_batch",
  "target": {"num": "33554432", "den": "16777217"},
  "common_upper_bound": {"num": "2000001206053", "den": "1000000000000"},
  "input_factors": [{"factor": {"num": "2", "den": "1"}}],
  "fixed_tags": [{"prime": 11, "exponent": 2}],
  "proposals": [{"prime": 61, "forced_exponent": 2, "best_factor": {"num": "3722", "den": "3721"}, "alt_factor": {"num": "226982", "den": "226981"}}]
}`
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(nonSepSpec), &stdout, &stderr); code != exitRejected {
		t.Fatalf("expected exit %d for non-separable proposal, got %d; stderr=%s", exitRejected, code, stderr.String())
	}
	res = Result{}
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v", err)
	}
	if res.Reason != "non_separable_proposal" {
		t.Fatalf("expected non_separable_proposal, got %+v", res)
	}

	// Envelope bound invalid (prod(input_factors) > U)
	badEnvSpec := `{
  "mode": "forced_exponent_batch",
  "target": {"num": "33554432", "den": "16777217"},
  "common_upper_bound": {"num": "2", "den": "1"},
  "input_factors": [{"factor": {"num": "3", "den": "1"}}],
  "fixed_tags": [{"prime": 11, "exponent": 2}]
}`
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(badEnvSpec), &stdout, &stderr); code != exitRejected {
		t.Fatalf("expected exit %d for invalid envelope, got %d; stderr=%s", exitRejected, code, stderr.String())
	}
	res = Result{}
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v", err)
	}
	if res.Reason != "envelope_bound_invalid" {
		t.Fatalf("expected envelope_bound_invalid, got %+v", res)
	}

	// Strict JSON parse negatives (exitUsage = 2)
	parseNegatives := []struct {
		name string
		spec string
	}{
		{
			name: "reserved_theorem_prefix",
			spec: `{"mode":"forced_exponent_batch","theorem_name":"feBatch_x","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":3,"exponent":1}]}`,
		},
		{
			name: "cross_mode_field",
			spec: `{"mode":"forced_exponent_batch","cutoff":100,"target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":3,"exponent":1}]}`,
		},
		{
			name: "composite_fixed_prime",
			spec: `{"mode":"forced_exponent_batch","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":9,"exponent":1}]}`,
		},
		{
			name: "collision_prime_missing_from_tags",
			spec: `{"mode":"forced_exponent_batch","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":3,"exponent":1}],"collision_prime":5}`,
		},
	}
	for _, tc := range parseNegatives {
		t.Run("parse_"+tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			if code := run([]string{"-spec", "-"}, strings.NewReader(tc.spec), &out, &errBuf); code != exitUsage {
				t.Fatalf("expected exit %d, got %d; out=%s err=%s", exitUsage, code, out.String(), errBuf.String())
			}
		})
	}
}

func TestForcedExponentBatchA78DoubleSupplyAndLean(t *testing.T) {
	// Erdős 1052 a=78 double-supply collision seed:
	// p = 79, q_1 = 157, q_2 = 313, 157 | 2^78 + 1, 157 | 313 + 1 => 157^2 | (2^78 + 1)(313 + 1).
	spec := `{
  "mode": "forced_exponent_batch",
  "theorem_name": "a78_double_supply_collision",
  "target": {"num": "2", "den": "1"},
  "common_upper_bound": {"num": "2", "den": "1"},
  "input_factors": [{"factor": {"num": "2", "den": "1"}}],
  "fixed_tags": [
    {"prime": 2, "exponent": 78},
    {"prime": 157, "exponent": 1},
    {"prime": 313, "exponent": 1}
  ],
  "proposals": [],
  "collision_prime": 157
}`
	leanPath := filepath.Join(t.TempDir(), "A78DoubleSupply.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-emit", leanPath}, strings.NewReader(spec), &stdout, &stderr)
	if code != exitOK {
		t.Fatalf("expected exit %d for a=78 collision, got %d; stdout=%s stderr=%s", exitOK, code, stdout.String(), stderr.String())
	}
	var res Result
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v\nstdout=%s", err, stdout.String())
	}
	if !res.OK || res.ForcedBatchStatus != "contradiction" {
		t.Fatalf("expected contradiction OK=true, got %+v", res)
	}
	if res.ForcedCollisionPrime != 157 || res.ForcedCollisionCap != 1 || res.ForcedCollisionIncoming < 2 {
		t.Fatalf("unexpected collision details: %+v", res)
	}
	if len(res.ForcedCollisionSources) != 2 {
		t.Fatalf("expected 2 collision sources (2^78 and 313^1), got %+v", res.ForcedCollisionSources)
	}

	emitted, err := os.ReadFile(leanPath)
	if err != nil {
		t.Fatalf("read emitted lean: %v", err)
	}
	leanSrc := string(emitted)
	if !strings.HasPrefix(leanSrc, "import Init\n") {
		t.Fatalf("expected Bare Init import, got:\n%.80s", leanSrc)
	}
	if strings.Contains(leanSrc, "Mathlib") || strings.Contains(leanSrc, "sorry") || strings.Contains(leanSrc, "native_decide") {
		t.Fatalf("emitted Lean contains forbidden token")
	}
	leancore.Verify(t, "A78DoubleSupply.lean", leanSrc)

	// Tamper controls in real Lean 4:
	// Control A: change 2^78 -> 2^77 (157 does not divide 2^77 + 1).
	leancore.AssertTamperRejected(t, leanSrc, "(2, (78, 1))", "(2, (77, 1))")
	// Control B: raise cap 1 -> 2 (incoming sum 2 < 2 is false).
	leancore.AssertTamperRejected(t, leanSrc, "decide (1 < feBatch_sumVals srcs)", "decide (2 < feBatch_sumVals srcs)")
}

func TestForcedExponentBatchHighExpCapsAndRejections(t *testing.T) {
	// Parse-time fail-closed rejections (exit 2) with exact diagnostic assertions:
	parseNegatives := []struct {
		name     string
		spec     string
		wantDiag string
	}{
		{
			name:     "fixed_exponent_above_cap",
			spec:     `{"mode":"forced_exponent_batch","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":2,"exponent":257}]}`,
			wantDiag: "fixed_tags[0].exponent=257 must be in [1, 256]",
		},
		{
			name:     "proposal_exponent_above_cap",
			spec:     `{"mode":"forced_exponent_batch","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":3,"exponent":1}],"proposals":[{"prime":2,"forced_exponent":257,"best_factor":{"num":"3","den":"2"},"alt_factor":{"num":"5","den":"4"}}]}`,
			wantDiag: "proposals[0].forced_exponent=257 must be in [1, 256]",
		},
		{
			name:     "fixed_pow_bit_width_exceeded",
			spec:     `{"mode":"forced_exponent_batch","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":999999937,"exponent":69}]}`,
			wantDiag: "bit-length upper bound 2070 exceeds cap 2048",
		},
		{
			// Boundary test distinguishing p^e (68*30=2040 <= 2048) from p^(e+1) (69*30=2070 > 2048).
			name:     "proposal_pow_e_plus_1_bit_width_exceeded",
			spec:     `{"mode":"forced_exponent_batch","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":3,"exponent":1}],"proposals":[{"prime":999999937,"forced_exponent":68,"best_factor":{"num":"3","den":"2"},"alt_factor":{"num":"5","den":"4"}}]}`,
			wantDiag: "bit-length upper bound 2070 exceeds cap 2048",
		},
	}
	for _, tc := range parseNegatives {
		t.Run("parse_"+tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			if code := run([]string{"-spec", "-"}, strings.NewReader(tc.spec), &out, &errBuf); code != exitUsage {
				t.Fatalf("expected exit %d, got %d; out=%s err=%s", exitUsage, code, out.String(), errBuf.String())
			}
			if !strings.Contains(errBuf.String(), tc.wantDiag) {
				t.Fatalf("expected stderr to contain %q, got %q", tc.wantDiag, errBuf.String())
			}
		})
	}

	// Boundary acceptance: fixed_tags with p=999999937 (30 bits), e=68 => 68*30=2040 <= 2048 passes parser
	// (and exits inconclusive rather than exitUsage).
	fixedAtBoundary := `{"mode":"forced_exponent_batch","target":{"num":"2","den":"1"},"common_upper_bound":{"num":"2","den":"1"},"input_factors":[{"factor":{"num":"2","den":"1"}}],"fixed_tags":[{"prime":999999937,"exponent":68}]}`
	var bOut, bErr bytes.Buffer
	if code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(fixedAtBoundary), &bOut, &bErr); code != exitRejected {
		t.Fatalf("expected exit %d (parsed, inconclusive) for fixed_tags 999999937^68 (2040 bits), got %d; out=%s err=%s", exitRejected, code, bOut.String(), bErr.String())
	}

	// Tampered non-colliding exponent (a=77: 157 does not divide 2^77 + 1) -> exit 1 (inconclusive).
	nonColliding := `{
  "mode": "forced_exponent_batch",
  "target": {"num": "2", "den": "1"},
  "common_upper_bound": {"num": "2", "den": "1"},
  "input_factors": [{"factor": {"num": "2", "den": "1"}}],
  "fixed_tags": [
    {"prime": 2, "exponent": 77},
    {"prime": 157, "exponent": 1},
    {"prime": 313, "exponent": 1}
  ],
  "proposals": [],
  "collision_prime": 157
}`
	var stdout, stderr bytes.Buffer
	if code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(nonColliding), &stdout, &stderr); code != exitRejected {
		t.Fatalf("expected exit %d for non-colliding a=77, got %d; out=%s err=%s", exitRejected, code, stdout.String(), stderr.String())
	}
	var res Result
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("decode result: %v", err)
	}
	if res.OK || res.ForcedBatchStatus != "inconclusive" {
		t.Fatalf("expected inconclusive OK=false for a=77, got %+v", res)
	}
}
