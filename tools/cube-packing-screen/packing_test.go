package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestVerifiedLiveFixturesAndInconclusiveControl(t *testing.T) {
	// Fixture 1 (#420 body & Lean v4.36.0 15.58s control): lo=1136400559, hi=1128174087, cap=10 -> 11-point packing.
	t1 := uint64(1136400559) | (uint64(1128174087) << 32)
	res1, err := ScreenCubeCover(6, t1, 10, "lower")
	if err != nil {
		t.Fatalf("Fixture 1 error: %v", err)
	}
	if res1.Verdict != VerdictCertifiedLower || len(res1.Packing) != 11 || res1.PackingSize != 11 {
		t.Fatalf("Fixture 1: want certified_lower_bound with 11 points, got %+v", res1)
	}
	if err := VerifyPackingAgainstAllCubes(6, t1, res1.Packing); err != nil {
		t.Fatalf("Fixture 1 failed independent 729-cube verification: %v", err)
	}

	// Fixture 2 (L-lib-7250, Hermochi Comment 2): lo=3997358549, hi=246526819, cap=14 -> 15-point packing.
	t2 := uint64(3997358549) | (uint64(246526819) << 32)
	hermochi7250 := []int{17, 38, 55, 52, 2, 7, 22, 47, 11, 29, 26, 57, 37, 32, 12}
	if err := VerifyPacking(6, t2, hermochi7250); err != nil {
		t.Fatalf("Hermochi L-lib-7250 fixture failed VerifyPacking: %v", err)
	}
	if err := VerifyPackingAgainstAllCubes(6, t2, hermochi7250); err != nil {
		t.Fatalf("Hermochi L-lib-7250 fixture failed 729-cube check: %v", err)
	}
	res2, err := ScreenCubeCover(6, t2, 14, "lower")
	if err != nil {
		t.Fatalf("L-lib-7250 screen error: %v", err)
	}
	if res2.Verdict != VerdictCertifiedLower || len(res2.Packing) != 15 {
		t.Fatalf("L-lib-7250: want certified_lower_bound with 15 points, got %+v", res2)
	}
	if err := VerifyPackingAgainstAllCubes(6, t2, res2.Packing); err != nil {
		t.Fatalf("L-lib-7250 generated packing failed 729-cube check: %v", err)
	}

	// Fixture 3 (L-lib-7303, Hermochi Comment 3 positive-draw falsifier): lo=3251821434, hi=3164812159, cap=13, mode=upper.
	t3 := uint64(3251821434) | (uint64(3164812159) << 32)
	hermochi7303 := []int{24, 58, 17, 48, 35, 11, 5, 38, 20, 12, 41, 60, 30, 53}
	if err := VerifyPacking(6, t3, hermochi7303); err != nil {
		t.Fatalf("Hermochi L-lib-7303 fixture failed VerifyPacking: %v", err)
	}
	if err := VerifyPackingAgainstAllCubes(6, t3, hermochi7303); err != nil {
		t.Fatalf("Hermochi L-lib-7303 fixture failed 729-cube check: %v", err)
	}
	res3, err := ScreenCubeCover(6, t3, 13, "upper")
	if err != nil {
		t.Fatalf("L-lib-7303 screen error: %v", err)
	}
	if res3.Verdict != VerdictFalsifiedUpper || len(res3.Packing) != 14 {
		t.Fatalf("L-lib-7303: want falsified_upper_bound with 14 points, got %+v", res3)
	}
	if err := VerifyPackingAgainstAllCubes(6, t3, res3.Packing); err != nil {
		t.Fatalf("L-lib-7303 generated packing failed 729-cube check: %v", err)
	}

	// Fixture 4 (PackingGapFourStructural, Hermochi 4-bit mask 5886 cap 4 inconclusive control).
	for _, mode := range []string{"lower", "upper"} {
		res4, err := ScreenCubeCover(4, 5886, 4, mode)
		if err != nil {
			t.Fatalf("4-bit mask 5886 (%s) error: %v", mode, err)
		}
		if res4.Verdict != VerdictInconclusive || res4.PackingSize != 4 || len(res4.Packing) != 0 {
			t.Fatalf("4-bit mask 5886 (%s): want inconclusive with packing_size=4, got %+v", mode, res4)
		}
	}
}

func TestNegativeControlsEdgeCasesAndCLI(t *testing.T) {
	// Mutated packing (unseparated pair or zero bit) fails both verifiers.
	if err := VerifyPacking(2, 0b1111, []int{0, 1}); err == nil {
		t.Fatal("expected unseparated pair to fail VerifyPacking")
	}
	if err := VerifyPackingAgainstAllCubes(2, 0b1111, []int{0, 1}); err == nil {
		t.Fatal("expected unseparated pair to fail VerifyPackingAgainstAllCubes")
	}
	if err := VerifyPacking(2, 0b0101, []int{0, 1}); err == nil {
		t.Fatal("expected zero-bit point to fail VerifyPacking")
	}

	// cap == math.MaxInt and cap >= 2^n never overflow and return inconclusive cleanly.
	for _, bigCap := range []int{16, 64, math.MaxInt} {
		res, err := ScreenCubeCover(4, 5886, bigCap, "lower")
		if err != nil {
			t.Fatalf("ScreenCubeCover(cap=%d) unexpected error: %v", bigCap, err)
		}
		if res.Verdict != VerdictInconclusive || res.PackingSize != 4 {
			t.Fatalf("ScreenCubeCover(cap=%d) got %+v, want inconclusive with packing_size=4", bigCap, res)
		}
	}

	// High bits set above 2^n fail closed (no silent truncation).
	if _, err := ScreenCubeCover(4, 1<<16, 1, "lower"); err == nil {
		t.Fatal("expected high bit >= 2^4 to fail closed")
	}

	// EmitPackingCertificateLean rejects negative cap.
	if _, err := EmitPackingCertificateLean(0, 0, -1, nil); err == nil {
		t.Fatal("expected negative cap in EmitPackingCertificateLean to fail closed")
	}

	// CLI JSON + -emit-lean for Fixture 1.
	dir := t.TempDir()
	leanOut := filepath.Join(dir, "Cert.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{
		"-lo", "1136400559", "-hi", "1128174087",
		"-cap", "10", "-mode", "lower", "-format", "json",
		"-emit-lean", leanOut,
	}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("CLI failed with %d: %s", code, stderr.String())
	}
	var got ScreenResult
	if err := json.Unmarshal(stdout.Bytes(), &got); err != nil {
		t.Fatalf("invalid JSON output: %v\n%s", err, stdout.String())
	}
	if got.Verdict != VerdictCertifiedLower || len(got.Packing) != 11 {
		t.Fatalf("unexpected CLI JSON result: %+v", got)
	}
	leanBytes, err := os.ReadFile(leanOut)
	if err != nil {
		t.Fatal(err)
	}
	leanText := string(leanBytes)
	for _, want := range []string{
		"import PEqualNP.Defs",
		"set_option maxRecDepth 200000 in",
		"set_option maxHeartbeats 0 in",
		"theorem lower_bound",
		"11 ≤ cover.card",
	} {
		if !strings.Contains(leanText, want) {
			t.Fatalf("emitted Lean certificate missing %q:\n%s", want, leanText)
		}
	}
	if strings.Contains(leanText, "import Mathlib") {
		t.Fatalf("emitted Lean certificate must not import umbrella Mathlib:\n%s", leanText)
	}

	// 6-bit inconclusive run with -emit-lean exits 1 and does NOT create the Lean output file.
	notCreated := filepath.Join(dir, "must_not_exist.lean")
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-vars", "6", "-table", "0", "-cap", "1", "-emit-lean", notCreated}, &stdout, &stderr)
	if code != 1 || !strings.Contains(stdout.String(), "verdict=inconclusive") {
		t.Fatalf("expected exit 1 inconclusive on 6-bit empty table, got code=%d out=%s err=%s", code, stdout.String(), stderr.String())
	}
	if _, err := os.Stat(notCreated); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected %s not to be created on inconclusive result, got err=%v", notCreated, err)
	}

	// Symlink and directory refusal on -emit-lean (exit 2, target untouched).
	targetFile := filepath.Join(dir, "victim.txt")
	if err := os.WriteFile(targetFile, []byte("keep"), 0o644); err != nil {
		t.Fatal(err)
	}
	symPath := filepath.Join(dir, "sym.lean")
	if err := os.Symlink(targetFile, symPath); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if c := run([]string{"-lo", "1136400559", "-hi", "1128174087", "-cap", "10", "-emit-lean", symPath}, &stdout, &stderr); c != 2 {
		t.Fatalf("expected exit 2 on symlink -emit-lean, got %d (%s)", c, stderr.String())
	}
	if raw, _ := os.ReadFile(targetFile); string(raw) != "keep" {
		t.Fatalf("symlink target was modified: %q", string(raw))
	}
	stdout.Reset()
	stderr.Reset()
	if c := run([]string{"-lo", "1136400559", "-hi", "1128174087", "-cap", "10", "-emit-lean", dir}, &stdout, &stderr); c != 2 {
		t.Fatalf("expected exit 2 on directory -emit-lean, got %d (%s)", c, stderr.String())
	}

	// Leading-zero decimal -table 010 parses as decimal 10 (not octal 8).
	stdout.Reset()
	stderr.Reset()
	if c := run([]string{"-vars", "4", "-table", "010", "-cap", "0", "-format", "json"}, &stdout, &stderr); c != 0 {
		t.Fatalf("expected exit 0 for -table 010, got %d (%s)", c, stderr.String())
	}
	var decRes ScreenResult
	if err := json.Unmarshal(stdout.Bytes(), &decRes); err != nil || decRes.Table != 10 {
		t.Fatalf("expected -table 010 to parse as decimal 10, got table=%d err=%v", decRes.Table, err)
	}

	// Invalid CLI flags fail closed with exit 2.
	for _, badArgs := range [][]string{
		{"-vars", "7", "-table", "0", "-cap", "1"},
		{"-vars", "0", "-table", "0", "-cap", "1"},
		{"-table", "0", "-cap", "-1"},
		{"-table", "0", "-lo", "1", "-hi", "2", "-cap", "1"},
		{"-lo", "1", "-cap", "1"},
		{"-vars", "4", "-lo", "5886", "-hi", "0", "-cap", "4"},
		{"-vars", "4", "-table", "65536", "-cap", "1"},
		{"-table", "0", "-cap", "1", "-mode", "bogus"},
		{"-vars", "4", "-table", "5886", "-cap", "4", "-emit-lean", leanOut},
	} {
		stdout.Reset()
		stderr.Reset()
		if c := run(badArgs, &stdout, &stderr); c != 2 {
			t.Fatalf("expected exit 2 for %v, got %d (%s)", badArgs, c, stderr.String())
		}
	}
}
