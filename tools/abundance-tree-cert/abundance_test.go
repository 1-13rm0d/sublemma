package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func quasiThreeSpec() Spec {
	return Spec{
		Mode:              "quasi_perfect",
		OddOnly:           true,
		EvenExps:          true,
		ForbiddenSigmaMod: 3,
		Slots: []SlotBound{
			{3, 3, 2, 0},
			{5, 0, 2, 0},
			{7, 0, 2, 0},
		},
		MaxNodes: 5000,
	}
}

func quasiFourSpec() Spec {
	s := quasiThreeSpec()
	s.Slots = append(s.Slots, SlotBound{11, 0, 2, 0})
	s.MaxNodes = 50000
	return s
}

func quasiFiveSpec() Spec {
	s := quasiThreeSpec()
	s.Slots = []SlotBound{
		{3, 3, 2, 0},
		{5, 5, 2, 0},
		{17, 17, 2, 0},
		{257, 257, 2, 0},
		{259, 501, 2, 0},
	}
	s.MaxNodes = 20000
	return s
}

func oddWeirdSpec() Spec {
	return Spec{
		Mode:    "odd_weird",
		OddOnly: true,
		Slots: []SlotBound{
			{3, 3, 1, 0},
			{5, 5, 1, 0},
			{17, 99, 1, 0},
		},
		MaxNodes: 5000,
	}
}

func ratioWindowSpec() Spec {
	// At p = 5 the lower bound is (13/9)(31/25) > 177/100.
	// At p = 7 even the infinite-exponent upper bound is
	// (3/2)(7/6) < 44/25. The intervening integer is composite.
	return Spec{
		Mode:        "ratio_window",
		OddOnly:     true,
		Slots:       []SlotBound{{3, 3, 2, 2}, {5, 7, 2, 2}},
		TargetLoNum: 44,
		TargetLoDen: 25,
		TargetHiNum: 177,
		TargetHiDen: 100,
		MaxNodes:    5000,
	}
}

func inconclusiveSpec() Spec {
	s := ratioWindowSpec()
	s.Slots[1].MaxPrime = 5
	// The exact ratio 403/225 is strictly inside this window.
	s.TargetLoNum, s.TargetLoDen = 7, 4
	s.TargetHiNum, s.TargetHiDen = 9, 5
	return s
}

func searchAndVerify(t *testing.T, spec Spec) (*TreeNode, VerifyStats) {
	t.Helper()
	if err := spec.Validate(); err != nil {
		t.Fatalf("invalid fixture: %v", err)
	}
	root, searched, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree: %v", err)
	}
	if root == nil {
		t.Fatal("SearchTree returned a nil certificate")
	}

	verified, err := VerifyTree(spec, root)
	if err != nil {
		t.Fatalf("VerifyTree: %v", err)
	}
	if verified.NodeCount <= 0 || verified.NodeCount > spec.MaxNodes {
		t.Fatalf("unexpected verified node count: %d", verified.NodeCount)
	}
	if verified.NodeCount != searched.NodeCount {
		t.Fatalf("node count mismatch: searched %d, verified %d",
			searched.NodeCount, verified.NodeCount)
	}
	if !reflect.DeepEqual(verified.LeafCounts, searched.LeafCounts) {
		t.Fatalf("leaf counts mismatch: searched %v, verified %v",
			searched.LeafCounts, verified.LeafCounts)
	}
	totalLeaves := 0
	for kind, count := range verified.LeafCounts {
		if count < 0 {
			t.Fatalf("negative leaf count for %q: %d", kind, count)
		}
		totalLeaves += count
	}
	if totalLeaves == 0 || totalLeaves > verified.NodeCount {
		t.Fatalf("invalid leaf total %d for %d nodes", totalLeaves, verified.NodeCount)
	}
	return root, verified
}

func checkLeanSource(t *testing.T, src string) {
	t.Helper()
	if src == "" {
		t.Fatal("empty Lean source")
	}
	for i := 0; i < len(src); i++ {
		if src[i] >= 0x80 {
			t.Fatalf("non-ASCII byte at offset %d: %#x", i, src[i])
		}
	}
	if strings.Contains(src, `"`) {
		t.Fatal("Lean source contains a double quote")
	}
	if !strings.Contains(src, "decide +kernel") {
		t.Fatal("Lean source does not contain decide +kernel")
	}
	for _, forbidden := range []string{"sorry", "axiom", "native_decide", "set_option"} {
		if strings.Contains(src, forbidden) {
			t.Errorf("Lean source contains forbidden token %q", forbidden)
		}
	}
}

func writeLeanFile(t *testing.T, name, src string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), name+".lean")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatalf("write Lean source: %v", err)
	}
	return path
}

func checkLocalLean(t *testing.T, name, src string) {
	t.Helper()
	leancore.Verify(t, name+".lean", src)
}

func checkOMAScreen(t *testing.T, path string) {
	t.Helper()
	if _, err := os.Stat("../lean-draft-screen"); err != nil {
		t.Skip("lean-draft-screen not present in this repository")
	}
	screen := filepath.Join(t.TempDir(), "lean-draft-screen")
	build := exec.Command("go", "build", "-o", screen, "../lean-draft-screen")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build lean-draft-screen: %v\n%s", err, out)
	}

	cmd := exec.Command(screen, "-oma", "-strict", path)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lean-draft-screen -oma -strict: %v\n%s", err, out)
	}
}

func TestQuasiPerfectThreePrime(t *testing.T) {
	spec := quasiThreeSpec()
	root, _ := searchAndVerify(t, spec)
	if estimate := EstimateLeanBytes(spec, root); estimate <= 0 {
		t.Fatalf("invalid Lean byte estimate: %d", estimate)
	}

	for _, wrapper := range []string{"standalone", "oma"} {
		t.Run(wrapper, func(t *testing.T) {
			src, parts, err := EmitLean(spec, root, wrapper)
			if err != nil {
				t.Fatalf("EmitLean(%q): %v", wrapper, err)
			}
			if parts < 0 {
				t.Fatalf("negative packed part count: %d", parts)
			}
			checkLeanSource(t, src)
			if wrapper == "oma" && len(src) > maxOMALeanBytes {
				t.Fatalf("OMA output exceeds limit: %d bytes", len(src))
			}
			if wrapper == "oma" {
				path := writeLeanFile(t, "QuasiThree", src)
				t.Run("strict_screen", func(t *testing.T) {
					checkOMAScreen(t, path)
				})
			}
			t.Run("lean", func(t *testing.T) {
				checkLocalLean(t, "QuasiThree_"+wrapper, src)
			})
			if wrapper == "standalone" {
				t.Run("lean_tamper_rejected", func(t *testing.T) {
					leancore.AssertTamperRejected(t, src, "private def rootTree : ATree := ", "private def rootTree : ATree := ATree.U -- ")
				})
			}
		})
	}
}

func TestQuasiPerfectFourPrime(t *testing.T) {
	searchAndVerify(t, quasiFourSpec())
}

func TestQuasiPerfectBoundedFivePrime(t *testing.T) {
	searchAndVerify(t, quasiFiveSpec())
}

func TestOddWeirdBounded(t *testing.T) {
	spec := oddWeirdSpec()
	root, stats := searchAndVerify(t, spec)
	if stats.LeafCounts["U"] == 0 {
		t.Fatalf("expected an upper-bound closure, got %v", stats.LeafCounts)
	}
	src, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	checkLeanSource(t, src)
	t.Run("lean", func(t *testing.T) {
		checkLocalLean(t, "OddWeird", src)
	})
}

func TestOddWeirdAbundantProperDivisorLeaf(t *testing.T) {
	// 3^2 * 5 * 7 * 11 = 3465 has sigma(3465)/3465 = (13/9)*(6/5)*(8/7)*(12/11) = 7488/3465 >= 2,
	// so any 5-prime extension has an abundant proper divisor and closes immediately via L.
	spec := Spec{
		Mode:    "odd_weird",
		OddOnly: true,
		Slots: []SlotBound{
			{3, 3, 2, 2},
			{5, 5, 1, 1},
			{7, 7, 1, 1},
			{11, 11, 1, 1},
			{13, 0, 1, 0},
		},
		MaxNodes: 100,
	}
	root, stats := searchAndVerify(t, spec)
	if stats.LeafCounts["L"] != 1 || stats.NodeCount != 1 {
		t.Fatalf("expected single L leaf closure, got node_count=%d leaf_counts=%v", stats.NodeCount, stats.LeafCounts)
	}
	src, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	checkLeanSource(t, src)
	t.Run("lean", func(t *testing.T) {
		checkLocalLean(t, "OddWeirdL", src)
	})
}

func TestRatioWindowBothClosures(t *testing.T) {
	spec := ratioWindowSpec()
	root, stats := searchAndVerify(t, spec)
	for _, kind := range []string{"U", "L"} {
		if stats.LeafCounts[kind] == 0 {
			t.Errorf("missing %s closure: %v", kind, stats.LeafCounts)
		}
	}
	src, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	checkLeanSource(t, src)
	t.Run("lean", func(t *testing.T) {
		checkLocalLean(t, "RatioWindow", src)
	})
}

func TestSubtreePacking(t *testing.T) {
	spec := quasiThreeSpec()
	root, _ := searchAndVerify(t, spec)
	src, parts, err := EmitLeanWithThreshold(spec, root, "standalone", 80)
	if err != nil {
		t.Fatalf("EmitLeanWithThreshold: %v", err)
	}
	if parts <= 0 {
		t.Fatalf("expected packed subtrees, got %d", parts)
	}
	if !strings.Contains(src, "private def part_0") {
		t.Fatal("missing first packed subtree definition")
	}
	checkLeanSource(t, src)
	t.Run("lean", func(t *testing.T) {
		checkLocalLean(t, "PackedCertificate", src)
	})
}

func requireRejected(t *testing.T, spec Spec, root *TreeNode) {
	t.Helper()
	if err := spec.Validate(); err != nil {
		t.Fatalf("invalid test box: %v", err)
	}
	if _, err := VerifyTree(spec, root); err == nil {
		t.Fatalf("VerifyTree accepted invalid node %+v", root)
	}
}

func TestRejectGappedHarmonicMidpoint(t *testing.T) {
	spec := ratioWindowSpec()
	root, _ := searchAndVerify(t, spec)

	// The only non-fixed dimension of this box is the second prime.
	if root.Left == nil || root.Right == nil || root.Slot != 1 {
		t.Fatalf("expected a prime split at slot 1, got %+v", root)
	}
	bound := spec.Slots[root.Slot]
	if root.Mid < bound.MinPrime || root.Mid >= bound.MaxPrime {
		t.Fatalf("unexpected original midpoint %d in [%d,%d]",
			root.Mid, bound.MinPrime, bound.MaxPrime)
	}

	for _, tc := range []struct {
		name string
		mid  uint64
	}{
		{"below_minimum", bound.MinPrime - 1},
		{"at_maximum", bound.MaxPrime},
		{"above_maximum", bound.MaxPrime + 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			mutated := *root
			mutated.Mid = tc.mid
			requireRejected(t, spec, &mutated)
		})
	}
}

func TestRejectFalseCompositeWitness(t *testing.T) {
	spec := ratioWindowSpec()
	spec.Slots[1] = SlotBound{9, 9, 2, 2}
	valid := &TreeNode{Kind: "N", Slot: 1, Divisor: 3}
	if err := spec.Validate(); err != nil {
		t.Fatalf("invalid composite witness fixture: %v", err)
	}
	if _, err := VerifyTree(spec, valid); err != nil {
		t.Fatalf("valid composite witness rejected: %v", err)
	}

	for _, tc := range []struct {
		name     string
		divisor  uint64
		maxPrime uint64
	}{
		{"zero_divisor", 0, 9},
		{"unit_divisor", 1, 9},
		{"self_divisor", 9, 9},
		{"non_divisor", 2, 9},
		{"unfixed_prime", 3, 11},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := spec
			s.Slots = append([]SlotBound(nil), spec.Slots...)
			s.Slots[1].MaxPrime = tc.maxPrime
			node := *valid
			node.Divisor = tc.divisor
			requireRejected(t, s, &node)
		})
	}
}

func TestRejectInvalidModularExclusion(t *testing.T) {
	spec := quasiThreeSpec()
	spec.Slots[2] = SlotBound{7, 7, 2, 2}
	// sigma(7^2) = 57, which is divisible by 3.
	valid := &TreeNode{Kind: "X", Slot: 2}
	if err := spec.Validate(); err != nil {
		t.Fatalf("invalid modular fixture: %v", err)
	}
	if _, err := VerifyTree(spec, valid); err != nil {
		t.Fatalf("valid modular exclusion rejected: %v", err)
	}

	for _, tc := range []struct {
		name string
		edit func(*Spec)
	}{
		{"disabled_modulus", func(s *Spec) {
			s.ForbiddenSigmaMod = 0
		}},
		{"nonzero_remainder", func(s *Spec) {
			// sigma(11^2) = 133, which is not divisible by 3.
			s.Slots[2] = SlotBound{11, 11, 2, 2}
		}},
		{"unfixed_prime", func(s *Spec) {
			s.Slots[2].MaxPrime = 11
		}},
		{"unfixed_exponent", func(s *Spec) {
			s.Slots[2].MaxExp = 4
		}},
		{"unbounded_exponent", func(s *Spec) {
			s.Slots[2].MaxExp = 0
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := spec
			s.Slots = append([]SlotBound(nil), spec.Slots...)
			tc.edit(&s)
			requireRejected(t, s, valid)
		})
	}
}

func TestRejectFalseRatioLeaves(t *testing.T) {
	spec := inconclusiveSpec()
	for _, kind := range []string{"U", "L"} {
		t.Run(kind, func(t *testing.T) {
			requireRejected(t, spec, &TreeNode{Kind: kind})
		})
	}
}

func TestRejectMalformedTree(t *testing.T) {
	spec := ratioWindowSpec()
	root, _ := searchAndVerify(t, spec)

	t.Run("nil_root", func(t *testing.T) {
		requireRejected(t, spec, nil)
	})
	t.Run("unknown_kind", func(t *testing.T) {
		requireRejected(t, spec, &TreeNode{Kind: "unknown"})
	})
	t.Run("missing_child", func(t *testing.T) {
		node := *root
		node.Right = nil
		requireRejected(t, spec, &node)
	})
	t.Run("negative_slot", func(t *testing.T) {
		node := *root
		node.Slot = -1
		requireRejected(t, spec, &node)
	})
	t.Run("out_of_range_slot", func(t *testing.T) {
		node := *root
		node.Slot = len(spec.Slots)
		requireRejected(t, spec, &node)
	})
}

const quasiThreeJSON = `{
  "mode": "quasi_perfect",
  "odd_only": true,
  "even_exps": true,
  "forbidden_sigma_mod": 3,
  "slots": [
    {"min_prime": 3, "max_prime": 3, "min_exp": 2, "max_exp": 0},
    {"min_prime": 5, "max_prime": 0, "min_exp": 2, "max_exp": 0},
    {"min_prime": 7, "max_prime": 0, "min_exp": 2, "max_exp": 0}
  ],
  "max_nodes": 5000
}`

const oddWeirdJSON = `{
  "mode": "odd_weird",
  "odd_only": true,
  "slots": [
    {"min_prime": 3, "max_prime": 3, "min_exp": 1, "max_exp": 0},
    {"min_prime": 5, "max_prime": 5, "min_exp": 1, "max_exp": 0},
    {"min_prime": 17, "max_prime": 99, "min_exp": 1, "max_exp": 0}
  ],
  "max_nodes": 5000
}`

const inconclusiveJSON = `{
  "mode": "ratio_window",
  "odd_only": true,
  "slots": [
    {"min_prime": 3, "max_prime": 3, "min_exp": 2, "max_exp": 2},
    {"min_prime": 5, "max_prime": 5, "min_exp": 2, "max_exp": 2}
  ],
  "target_lo_num": 7,
  "target_lo_den": 4,
  "target_hi_num": 9,
  "target_hi_den": 5,
  "max_nodes": 5000
}`

func invokeCLI(args []string, input string) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := run(args, strings.NewReader(input), &stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

func invokeJSON(t *testing.T, args []string, input string, wantCode int) report {
	t.Helper()
	code, stdout, stderr := invokeCLI(args, input)
	if code != wantCode {
		t.Fatalf("exit code %d, want %d\nstdout:\n%s\nstderr:\n%s",
			code, wantCode, stdout, stderr)
	}
	var got report
	if err := json.Unmarshal([]byte(stdout), &got); err != nil {
		t.Fatalf("decode report: %v\nstdout:\n%s\nstderr:\n%s", err, stdout, stderr)
	}
	if got.OK != (wantCode == 0) {
		t.Fatalf("report ok=%t disagrees with exit code %d: %+v",
			got.OK, wantCode, got)
	}
	if wantCode == 0 && got.Error != "" {
		t.Fatalf("successful report contains error: %s", got.Error)
	}
	if wantCode == 1 && got.Error == "" {
		t.Fatalf("unsuccessful report missing error: %+v", got)
	}
	return got
}

func TestCLIExcludedAndRawDigest(t *testing.T) {
	input := quasiThreeJSON + "\n"
	got := invokeJSON(t, []string{"-spec", "-"}, input, 0)
	if got.Status != "excluded" || got.Mode != "quasi_perfect" {
		t.Fatalf("unexpected report: %+v", got)
	}
	wantDigest := fmt.Sprintf("%x", sha256.Sum256([]byte(input)))
	if got.SpecSHA256 != wantDigest {
		t.Fatalf("digest %q, want %q", got.SpecSHA256, wantDigest)
	}
	if got.NodeCount <= 0 || len(got.LeafCounts) == 0 || got.EstimatedLeanBytes <= 0 {
		t.Fatalf("incomplete report: %+v", got)
	}
	if got.EmittedPath != "" || got.PackedParts != 0 {
		t.Fatalf("unexpected emission metadata: %+v", got)
	}
}

func TestCLIPrebuiltTree(t *testing.T) {
	input := strings.Replace(oddWeirdJSON, `"max_nodes": 5000`,
		`"max_nodes": 5000, "tree": {"kind": "U"}`, 1)
	parsed, err := ParseSpec([]byte(input))
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	if parsed.Tree == nil {
		t.Fatal("pre-built tree was not parsed")
	}
	if _, err := VerifyTree(parsed, parsed.Tree); err != nil {
		t.Fatalf("fixture tree rejected: %v", err)
	}

	got := invokeJSON(t, []string{"-spec", "-"}, input, 0)
	if got.Status != "verified" || got.NodeCount != 1 || got.LeafCounts["U"] != 1 {
		t.Fatalf("unexpected verified report: %+v", got)
	}
	if got.EstimatedLeanBytes <= 0 {
		t.Fatalf("missing Lean estimate: %+v", got)
	}
}

func TestCLIRejectedTree(t *testing.T) {
	input := strings.Replace(inconclusiveJSON, `"max_nodes": 5000`,
		`"max_nodes": 5000, "tree": {"kind": "U"}`, 1)
	path := filepath.Join(t.TempDir(), "Rejected.lean")
	got := invokeJSON(t, []string{"-spec", "-", "-emit", path}, input, 1)
	if got.Status != "rejected" || got.EmittedPath != "" {
		t.Fatalf("unexpected rejection report: %+v", got)
	}
	if _, err := os.Stat(path); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("rejected tree produced output, stat error: %v", err)
	}
}

func TestBudgetExceeded(t *testing.T) {
	spec := quasiThreeSpec()
	spec.MaxNodes = 2
	if _, _, err := SearchTree(spec); !errors.Is(err, ErrBudgetExceeded) {
		t.Fatalf("SearchTree error = %v, want ErrBudgetExceeded", err)
	}

	input := strings.Replace(quasiThreeJSON, `"max_nodes": 5000`, `"max_nodes": 2`, 1)
	got := invokeJSON(t, []string{"-spec", "-"}, input, 1)
	if got.Status != "budget_exceeded" {
		t.Fatalf("unexpected budget report: %+v", got)
	}
	if got.EstimatedLeanBytes != 0 || got.EmittedPath != "" {
		t.Fatalf("failed search reported Lean output: %+v", got)
	}
}

func TestInconclusiveFixedPrimeWitness(t *testing.T) {
	spec := inconclusiveSpec()
	if err := spec.Validate(); err != nil {
		t.Fatalf("invalid fixture: %v", err)
	}
	if _, _, err := SearchTree(spec); !errors.Is(err, ErrInconclusive) {
		t.Fatalf("SearchTree error = %v, want ErrInconclusive", err)
	}

	got := invokeJSON(t, []string{"-spec", "-"}, inconclusiveJSON, 1)
	if got.Status != "inconclusive" {
		t.Fatalf("unexpected inconclusive report: %+v", got)
	}
}

func TestStrictJSONRejection(t *testing.T) {
	// Establish that each mutation starts from a valid input.
	spec, err := ParseSpec([]byte(quasiThreeJSON))
	if err != nil {
		t.Fatalf("baseline ParseSpec: %v", err)
	}
	if err := spec.Validate(); err != nil {
		t.Fatalf("baseline Validate: %v", err)
	}

	replace := func(old, replacement string) string {
		t.Helper()
		if !strings.Contains(quasiThreeJSON, old) {
			t.Fatalf("mutation target not found: %q", old)
		}
		return strings.Replace(quasiThreeJSON, old, replacement, 1)
	}

	for _, tc := range []struct {
		name  string
		input string
	}{
		{"unknown_field", replace(`"odd_only": true`, `"odd_only": true, "unknown": 1`)},
		{"unknown_slot_field", replace(`"min_prime": 3`, `"min_prime": 3, "unknown": 1`)},
		{"duplicate_key", replace(`"odd_only": true`, `"odd_only": true, "odd_only": true`)},
		{"duplicate_slot_key", replace(`"min_prime": 3`, `"min_prime": 3, "min_prime": 3`)},
		{"null_field", replace(`"odd_only": true`, `"odd_only": null`)},
		{"null_slot_field", replace(`"min_prime": 3`, `"min_prime": null`)},
		{"null_slots", replace(`"slots": [`, `"slots": null, "ignored": [`)},
		{"null_root", `null`},
		{"trailing_object", quasiThreeJSON + ` {}`},
		{"trailing_boolean", quasiThreeJSON + ` true`},
		{"trailing_garbage", quasiThreeJSON + ` garbage`},
		{"missing_mode", replace(`"mode": "quasi_perfect",`, ``)},
		{"invalid_mode", replace(`"quasi_perfect"`, `"unsupported"`)},
		{"odd_exponents", replace(`"even_exps": true`, `"even_exps": false`)},
		{"unit_modulus", replace(`"forbidden_sigma_mod": 3`, `"forbidden_sigma_mod": 1`)},
		{"zero_nodes", replace(`"max_nodes": 5000`, `"max_nodes": 0`)},
		{"negative_nodes", replace(`"max_nodes": 5000`, `"max_nodes": -1`)},
		{"excess_nodes", replace(`"max_nodes": 5000`,
			fmt.Sprintf(`"max_nodes": %d`, maxTreeNodes+1))},
		{"fractional_nodes", replace(`"max_nodes": 5000`, `"max_nodes": 1.5`)},
		{"negative_prime", replace(`"min_prime": 3`, `"min_prime": -3`)},
		{"excess_prime", replace(`"max_prime": 3`,
			fmt.Sprintf(`"max_prime": %d`, maxPrimeBound+1))},
		{"excess_exp", replace(`"max_exp": 0`,
			fmt.Sprintf(`"max_exp": %d`, maxExpBound+1))},
		{"excess_modulus", replace(`"forbidden_sigma_mod": 3`,
			fmt.Sprintf(`"forbidden_sigma_mod": %d`, maxModulus+1))},
		{"empty_input", ``},
		{"empty_object", `{}`},
		{"malformed_json", `{"mode":`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code, stdout, stderr := invokeCLI([]string{"-spec", "-"}, tc.input)
			if code != 2 {
				t.Fatalf("exit code %d, want 2\nstdout:\n%s\nstderr:\n%s",
					code, stdout, stderr)
			}
			if stderr == "" {
				t.Fatal("invalid input produced no diagnostic")
			}
		})
	}
}

func TestSlotCountLimits(t *testing.T) {
	for _, count := range []int{0, minPrimeSlots - 1, maxPrimeSlots + 1} {
		t.Run(fmt.Sprintf("%d_slots", count), func(t *testing.T) {
			s := oddWeirdSpec()
			s.Slots = nil
			for i := 0; i < count; i++ {
				s.Slots = append(s.Slots, SlotBound{
					MinPrime: uint64(3 + 2*i),
					MinExp:   1,
				})
			}
			if err := s.Validate(); err == nil {
				t.Fatalf("accepted %d slots", count)
			}
		})
	}
}

func TestCLISpecSizeLimit(t *testing.T) {
	padding := int(maxSpecBytes) - len(oddWeirdJSON)
	if padding < 0 {
		t.Fatal("fixture exceeds spec size limit")
	}
	atLimit := oddWeirdJSON + strings.Repeat(" ", padding)
	got := invokeJSON(t, []string{"-spec", "-"}, atLimit, 0)
	if got.Status != "excluded" {
		t.Fatalf("unexpected result at size limit: %+v", got)
	}

	oversized := atLimit + " "
	code, stdout, stderr := invokeCLI([]string{"-spec", "-"}, oversized)
	if code != 2 || stderr == "" {
		t.Fatalf("oversized stdin: code %d, stdout %q, stderr %q",
			code, stdout, stderr)
	}

	path := filepath.Join(t.TempDir(), "oversized.json")
	if err := os.WriteFile(path, []byte(oversized), 0o600); err != nil {
		t.Fatal(err)
	}
	code, stdout, stderr = invokeCLI([]string{"-spec", path}, "")
	if code != 2 || stderr == "" {
		t.Fatalf("oversized file: code %d, stdout %q, stderr %q",
			code, stdout, stderr)
	}
}

func TestCLIUsageErrors(t *testing.T) {
	for _, tc := range []struct {
		name string
		args []string
	}{
		{"missing_spec", nil},
		{"empty_spec", []string{"-spec", ""}},
		{"unknown_flag", []string{"-spec", "-", "-unknown"}},
		{"positional_argument", []string{"-spec", "-", "unexpected"}},
		{"unknown_format", []string{"-spec", "-", "-format", "yaml"}},
		{"unknown_wrapper", []string{"-spec", "-", "-wrapper", "other"}},
		{"missing_flag_value", []string{"-spec"}},
		{"invalid_force", []string{"-spec", "-", "-force=invalid"}},
		{"missing_file", []string{"-spec", filepath.Join(t.TempDir(), "missing.json")}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code, stdout, stderr := invokeCLI(tc.args, oddWeirdJSON)
			if code != 2 || stderr == "" {
				t.Fatalf("code %d, stdout %q, stderr %q", code, stdout, stderr)
			}
		})
	}
}

type failOnRead struct {
	t *testing.T
}

func (r failOnRead) Read([]byte) (int, error) {
	r.t.Fatal("CLI read stdin before rejecting invalid flags")
	return 0, io.EOF
}

func TestCLIRejectsInvalidFlagsBeforeReading(t *testing.T) {
	for _, args := range [][]string{
		{"-spec", "-", "-format", "invalid"},
		{"-spec", "-", "-wrapper", "invalid"},
		{"-spec", "-", "extra"},
	} {
		if code := run(args, failOnRead{t}, io.Discard, io.Discard); code != 2 {
			t.Fatalf("run(%v) = %d, want 2", args, code)
		}
	}
}

func TestCLIFileInputAndTiming(t *testing.T) {
	path := filepath.Join(t.TempDir(), "spec.json")
	if err := os.WriteFile(path, []byte(oddWeirdJSON), 0o600); err != nil {
		t.Fatal(err)
	}

	code, stdout, stderr := invokeCLI([]string{"-spec", path, "-timing"}, "invalid")
	if code != 0 {
		t.Fatalf("code %d, stdout %q, stderr %q", code, stdout, stderr)
	}
	var got report
	if err := json.Unmarshal([]byte(stdout), &got); err != nil {
		t.Fatalf("timing polluted JSON report: %v\n%s", err, stdout)
	}
	if !got.OK || got.Status != "excluded" {
		t.Fatalf("unexpected report: %+v", got)
	}
	if !strings.Contains(stderr, "elapsed:") {
		t.Fatalf("missing timing diagnostic: %q", stderr)
	}

	code, _, stderr = invokeCLI([]string{"-spec", path}, "")
	if code != 0 || stderr != "" {
		t.Fatalf("without timing: code %d, stderr %q", code, stderr)
	}
}

func TestCLIEmitNoClobberAndForce(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "Certificate.lean")
	args := []string{"-spec", "-", "-emit", path}

	got := invokeJSON(t, args, oddWeirdJSON, 0)
	if got.Status != "excluded" || got.EmittedPath != path {
		t.Fatalf("unexpected emission report: %+v", got)
	}
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read emitted certificate: %v", err)
	}
	checkLeanSource(t, string(src))
	if got.EstimatedLeanBytes != len(src) {
		t.Fatalf("reported %d bytes, emitted %d", got.EstimatedLeanBytes, len(src))
	}

	const sentinel = "existing output must survive\n"
	if err := os.WriteFile(path, []byte(sentinel), 0o600); err != nil {
		t.Fatal(err)
	}
	got = invokeJSON(t, args, oddWeirdJSON, 1)
	if got.EmittedPath != "" {
		t.Fatalf("failed publication reported emitted path: %+v", got)
	}
	unchanged, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if string(unchanged) != sentinel {
		t.Fatalf("no-clobber publication modified existing file: %q", unchanged)
	}

	forceArgs := append(append([]string(nil), args...), "-force")
	got = invokeJSON(t, forceArgs, oddWeirdJSON, 0)
	if got.EmittedPath != path {
		t.Fatalf("missing forced emission path: %+v", got)
	}
	replaced, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(replaced, src) {
		t.Fatal("forced publication did not restore the expected certificate")
	}
	if got.EstimatedLeanBytes != len(replaced) {
		t.Fatalf("reported %d bytes, emitted %d", got.EstimatedLeanBytes, len(replaced))
	}
}

func TestCLIEmitOMA(t *testing.T) {
	path := filepath.Join(t.TempDir(), "OMA.lean")
	got := invokeJSON(t, []string{
		"-spec", "-", "-emit", path, "-wrapper", "oma",
	}, quasiThreeJSON, 0)

	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	spec := quasiThreeSpec()
	root, _ := searchAndVerify(t, spec)
	want, parts, err := EmitLean(spec, root, "oma")
	if err != nil {
		t.Fatal(err)
	}
	if string(data) != want {
		t.Fatal("CLI OMA output differs from EmitLean")
	}
	if got.EmittedPath != path || got.EstimatedLeanBytes != len(data) ||
		got.PackedParts != parts {
		t.Fatalf("incorrect OMA emission metadata: %+v", got)
	}
}

func TestCLIEmitFailure(t *testing.T) {
	dir := t.TempDir()
	got := invokeJSON(t, []string{
		"-spec", "-", "-emit", dir, "-force",
	}, oddWeirdJSON, 1)
	if got.EmittedPath != "" {
		t.Fatalf("failed publication reported emitted path: %+v", got)
	}
	info, err := os.Stat(dir)
	if err != nil || !info.IsDir() {
		t.Fatalf("output directory was not preserved: %v", err)
	}
}

func TestCLIMarkdown(t *testing.T) {
	code, stdout, stderr := invokeCLI(
		[]string{"-spec", "-", "-format", "markdown"}, oddWeirdJSON)
	if code != 0 || stderr != "" {
		t.Fatalf("code %d, stdout %q, stderr %q", code, stdout, stderr)
	}
	digest := fmt.Sprintf("%x", sha256.Sum256([]byte(oddWeirdJSON)))
	for _, fragment := range []string{
		"| Field | Value |",
		"Mode",
		"odd_weird",
		"Status",
		"excluded",
		"Node count",
		"Leaf counts",
		"U: 1",
		"Estimated Lean bytes",
		"Spec SHA-256",
		digest,
	} {
		if !strings.Contains(stdout, fragment) {
			t.Errorf("Markdown missing %q:\n%s", fragment, stdout)
		}
	}
}

func TestCLIMarkdownFailure(t *testing.T) {
	code, stdout, stderr := invokeCLI(
		[]string{"-spec", "-", "-format", "markdown"}, inconclusiveJSON)
	if code != 1 {
		t.Fatalf("code %d, stdout %q, stderr %q", code, stdout, stderr)
	}
	for _, fragment := range []string{"inconclusive", "| Error |", "| OK | false |"} {
		if !strings.Contains(stdout, fragment) {
			t.Errorf("Markdown missing %q:\n%s", fragment, stdout)
		}
	}
}

func TestMarkdownEscapesUntrustedFields(t *testing.T) {
	var out bytes.Buffer
	err := writeReport(&out, "markdown", report{
		Mode:   "ratio_window",
		Status: "error",
		Error:  "unsafe | field\nsecond line\x1b[31m",
	})
	if err != nil {
		t.Fatal(err)
	}
	text := out.String()
	if strings.Contains(text, "\x1b") || strings.Contains(text, "\nsecond line") {
		t.Fatalf("unsafe terminal or multiline content: %q", text)
	}
	if strings.Contains(text, "unsafe | field") {
		t.Fatalf("unescaped Markdown table delimiter: %q", text)
	}
}
