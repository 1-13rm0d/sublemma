package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func TestWeightedProductBoundCLIAndLeanCore(t *testing.T) {
	// 1) Saturated b=2 fixture: L=759, B=74, prefactor=10/9, target=2^20/(2^19+1) = 1048576/524289.
	satSpec := `{
		"mode": "weighted_product_bound",
		"theorem_name": "erdos1052_sat_b2",
		"cutoff": 759,
		"price": {"num": "760", "den": "759"},
		"budget": 74,
		"prefactor": {"num": "10", "den": "9"},
		"target": {"num": "1048576", "den": "524289"}
	}`

	outDir := t.TempDir()
	leanPath := filepath.Join(outDir, "SatB2.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-timing", "-emit", leanPath}, strings.NewReader(satSpec), &stdout, &stderr)
	if code != exitOK {
		t.Fatalf("CLI failed (exit %d): stdout=%s stderr=%s", code, stdout.String(), stderr.String())
	}
	if !strings.Contains(stderr.String(), "mode=weighted_product_bound generation_ms=") {
		t.Fatalf("expected -timing output on stderr, got: %s", stderr.String())
	}
	var res Result
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("unmarshal result: %v", err)
	}
	if !res.OK || res.WeightedStatus != "excluded" || res.WeightedNontrivialCount == 0 {
		t.Fatalf("unexpected CLI result: %+v", res)
	}
	leanBytes, err := os.ReadFile(leanPath)
	if err != nil {
		t.Fatalf("read emitted Lean: %v", err)
	}
	src := string(leanBytes)
	if strings.Contains(src, "\"") {
		t.Fatal("emitted weighted_product_bound Lean must be double-quote-free")
	}
	checkCoreSource(t, src)
	leancore.Verify(t, "SatB2.lean", src)

	// Tamper negative controls in real Lean 4 core:
	// - flip target numerator to 1 (strict inequality fails)
	// - flip price numerator 760 -> 759 (tail inequality (759+1)*759 <= 759*759 fails)
	leancore.AssertTamperRejected(t, src, "74 10 9 1048576 524289", "74 10 9 1 524289")
	leancore.AssertTamperRejected(t, src, "wpCheckBound_sound 759 760 759", "wpCheckBound_sound 759 759 759")

	// 2) Forced-prime mandatory divisibility with large exponent (a=1000002 for p=5, plus 3389 | 2^242 + 1)
	//    and optional_overrides (forbidden_exp1: true): verifies O(log a) wpPowMod2Bin, forbidden_exp1 key parsing,
	//    and mandatory[] permutation invariance.
	forcedA := `{
		"mode": "weighted_product_bound",
		"theorem_name": "erdos1052_forced_large",
		"cutoff": 100,
		"price": {"num": "101", "den": "100"},
		"budget": 20,
		"target": {"num": "3", "den": "1"},
		"mandatory": [
			{"prime": 3389, "allowed_exps": [1, 2], "divides_two_pow_plus_one": 242},
			{"prime": 5, "allowed_exps": [2], "divides_two_pow_plus_one": 1000002}
		],
		"optional_overrides": [
			{"prime": 7, "forbidden_exp1": true},
			{"prime": 13, "forbidden_exp1": false}
		]
	}`
	forcedB := `{
		"mode": "weighted_product_bound",
		"theorem_name": "erdos1052_forced_large",
		"cutoff": 100,
		"price": {"num": "101", "den": "100"},
		"budget": 20,
		"target": {"num": "3", "den": "1"},
		"mandatory": [
			{"prime": 5, "allowed_exps": [2], "divides_two_pow_plus_one": 1000002},
			{"prime": 3389, "allowed_exps": [1, 2], "divides_two_pow_plus_one": 242}
		],
		"optional_overrides": [
			{"prime": 7, "forbidden_exp1": true},
			{"prime": 13, "forbidden_exp1": false}
		]
	}`
	specA, err := ParseSpec([]byte(forcedA))
	if err != nil {
		t.Fatalf("ParseSpec(forcedA): %v", err)
	}
	resA := Verify(specA, []byte(forcedA), "shaA")
	if !resA.OK || resA.WeightedStatus != "excluded" {
		t.Fatalf("Verify(forcedA) failed: %+v", resA)
	}
	leanA, err := EmitLean(specA, resA)
	if err != nil {
		t.Fatalf("EmitLean(forcedA): %v", err)
	}
	specB, err := ParseSpec([]byte(forcedB))
	if err != nil {
		t.Fatalf("ParseSpec(forcedB): %v", err)
	}
	resB := Verify(specB, []byte(forcedB), "shaB")
	if !resB.OK {
		t.Fatalf("Verify(forcedB) failed: %+v", resB)
	}
	leanB, err := EmitLean(specB, resB)
	if err != nil {
		t.Fatalf("EmitLean(forcedB): %v", err)
	}
	if leanA != leanB {
		t.Fatal("expected mandatory[] permutation invariance in emitted Lean output")
	}
	checkCoreSource(t, leanA)
	leancore.Verify(t, "ForcedLarge.lean", leanA)
	// Tampering mandatory exponent 1000002 -> 1000001 must fail Lean kernel divisibility check.
	leancore.AssertTamperRejected(t, leanA, "(5, 1000002)", "(5, 1000001)")

	// 3) Deliberately inconclusive fixture: must exit 1 (rejected) and NOT write -emit file.
	inconcSpec := `{
		"mode": "weighted_product_bound",
		"theorem_name": "erdos1052_inconc",
		"cutoff": 100,
		"price": {"num": "101", "den": "100"},
		"budget": 20,
		"prefactor": {"num": "1", "den": "1"},
		"target": {"num": "1", "den": "1"}
	}`
	inconcEmit := filepath.Join(outDir, "ShouldNotExist.lean")
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", "-", "-format", "markdown", "-emit", inconcEmit}, strings.NewReader(inconcSpec), &stdout, &stderr)
	if code != exitRejected {
		t.Fatalf("expected exitRejected (1) for inconclusive bound, got %d (stderr=%s)", code, stderr.String())
	}
	if _, err := os.Stat(inconcEmit); !os.IsNotExist(err) {
		t.Fatalf("expected no emitted file for inconclusive bound, stat err=%v", err)
	}
	if !strings.Contains(stdout.String(), "Weighted product bound: `inconclusive`") {
		t.Fatalf("expected markdown inconclusive summary, got:\n%s", stdout.String())
	}
}

func TestWeightedProductBoundParseAndFailClosedNegatives(t *testing.T) {
	// Zero price must fail closed at parse time (exit 2), never silently normalize.
	zeroPrice := `{
		"mode": "weighted_product_bound",
		"cutoff": 100,
		"price": {"num": "0", "den": "1"},
		"budget": 20,
		"target": {"num": "3", "den": "1"}
	}`
	var stdout, stderr bytes.Buffer
	if code := run([]string{"-spec", "-"}, strings.NewReader(zeroPrice), &stdout, &stderr); code != exitUsage {
		t.Fatalf("expected exitUsage (2) for price=0/1, got %d (stdout=%s stderr=%s)", code, stdout.String(), stderr.String())
	}

	badSpecs := []string{
		`{"mode":"weighted_product_bound","cutoff":100,"price":{"num":"101","den":"0"},"budget":20,"target":{"num":"3","den":"1"}}`,
		`{"mode":"weighted_product_bound","cutoff":100,"price":{"num":"101","den":"100"},"budget":20,"target":{"num":"0","den":"1"}}`,
		`{"mode":"weighted_product_bound","cutoff":100,"price":{"num":"101","den":"100"},"budget":20,"prefactor":{"num":"0","den":"1"},"target":{"num":"3","den":"1"}}`,
		`{"mode":"weighted_product_bound","price":{"num":"101","den":"100"},"budget":20,"target":{"num":"3","den":"1"}}`,
		`{"mode":"weighted_product_bound","cutoff":100,"price":{"num":"101","den":"100"},"budget":20,"target":{"num":"3","den":"1"},"n":"5"}`,
		`{"mode":"pocklington","n":"5","base":"2","factors":[{"q":"2","exp":2}],"cutoff":100}`,
	}
	for i, raw := range badSpecs {
		if _, err := ParseSpec([]byte(raw)); err == nil {
			t.Fatalf("badSpecs[%d] unexpectedly accepted: %s", i, raw)
		}
	}

	// Direct EmitLean with forged Result{OK: true} and nil WeightedProduct must fail closed.
	if _, err := EmitLean(&Spec{Mode: "weighted_product_bound", TheoremName: "forged"}, Result{OK: true}); err == nil {
		t.Fatal("expected EmitLean to reject nil WeightedProduct even with OK:true")
	}
}
