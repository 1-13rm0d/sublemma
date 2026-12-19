package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// phpCNF generates the ordered Pigeonhole Principle CNF for p pigeons and h holes:
// variables are 1-based: var(i, j) = i*h + j + 1 for i in [0,p), j in [0,h).
func phpCNF(p, h int) [][]int {
	v := func(i, j int) int { return i*h + j + 1 }
	var base [][]int
	for i := 0; i < p; i++ {
		cl := make([]int, h)
		for j := 0; j < h; j++ {
			cl[j] = v(i, j)
		}
		base = append(base, cl)
	}
	for j := 0; j < h; j++ {
		for i1 := 0; i1 < p; i1++ {
			for i2 := i1 + 1; i2 < p; i2++ {
				base = append(base, []int{-v(i1, j), -v(i2, j)})
			}
		}
	}
	return base
}

func TestReplay15ClauseControlAndSecondNativeTrace(t *testing.T) {
	// PHP(4,3) has 4 pigeon clauses + 3*C(4,2)=18 hole collision clauses = 22 base clauses.
	// Variables: p0={1,2,3}, p1={4,5,6}, p2={7,8,9}, p3={10,11,12}.
	base := phpCNF(4, 3)
	if len(base) != 22 {
		t.Fatalf("PHP(4,3) base clauses = %d, want 22", len(base))
	}

	// Trace 1: 15-learned-clause RUP refutation of PHP(4,3) (counting terminal empty clause []).
	// First derive 2-pigeon / 2-hole binary clauses by eliminating hole 3 (vars 3, 6, 9, 12),
	// then collapse PHP(3,2) in 3 steps + final empty clause.
	trace1 := [][]int{
		// Eliminate pigeon 3 on hole 3 -> (p0,p1,p2) in {1,2} when p3 takes hole 3:
		{-12, 1, 2},  // 1: if p3 in h3, p0 not in h3 => p0 in {1,2}
		{-12, 4, 5},  // 2
		{-12, 7, 8},  // 3
		{-12, -1, 5}, // 4: if p3 in h3 and p0 in h1 => p1 in h2
		{-12, -1, 8}, // 5: if p3 in h3 and p0 in h1 => p2 in h2 -> conflict with {-5,-8}!
		{-12, -1},    // 6: p3 in h3 => p0 not in h1
		{-12, 2},     // 7: p3 in h3 => p0 in h2
		{-12, 4},     // 8: p3 in h3 => p1 in h1
		{-12, 7},     // 9: p3 in h3 => p2 in h1 -> conflict with {-4,-7}!
		{-12},        // 10: p3 cannot take hole 3!
		// Eliminate p3 in hole 2 (var 11) and hole 1 (var 10):
		{-11, -1}, // 11: if p3 in h2 and p0 in h1 => p1,p2 in {h3} -> conflict
		{-11},     // 12: p3 cannot take hole 2!
		{-10, -2}, // 13: if p3 in h1 and p0 in h2 => p1,p2 in {h3} -> conflict
		{-10},     // 14: p3 cannot take hole 1!
		{},        // 15: terminal empty clause (p3 has no hole)!
	}
	if len(trace1) != 15 {
		t.Fatalf("trace1 len = %d, want 15", len(trace1))
	}

	steps1, err := ReconstructRUPHints(base, trace1)
	if err != nil {
		t.Fatalf("ReconstructRUPHints(trace1) failed: %v", err)
	}
	if len(steps1) != 15 {
		t.Fatalf("len(steps1) = %d, want 15", len(steps1))
	}
	lean1, err := EmitLeanCertificate(base, steps1, "PHP43Control")
	if err != nil {
		t.Fatalf("EmitLeanCertificate failed: %v", err)
	}
	if !strings.Contains(lean1, "theorem base_count : baseClauses.length = 22 := rfl") {
		t.Fatalf("missing exact base_count=22:\n%s", lean1)
	}
	if !strings.Contains(lean1, "theorem learned_length : learnedSteps.length = 15 := rfl") {
		t.Fatalf("missing exact learned_length=15 (excluding base clauses):\n%s", lean1)
	}

	// Trace 2: shorter 7-clause independent native RUP trace for PHP(4,3) (eliminating p0 first).
	trace2 := [][]int{
		{-3, -4}, // if p0 in h3 and p1 in h1 => p2,p3 in h2 -> conflict
		{-3},     // p0 not in h3
		{-2, -4}, // if p0 in h2 and p1 in h1 => p2,p3 in h3 -> conflict
		{-2},     // p0 not in h2
		{-1, -5}, // if p0 in h1 and p1 in h2 => p2,p3 in h3 -> conflict
		{-1},     // p0 not in h1
		{},       // empty clause!
	}
	steps2, err := ReconstructRUPHints(base, trace2)
	if err != nil {
		t.Fatalf("ReconstructRUPHints(trace2) failed: %v", err)
	}
	lean2, err := EmitLeanCertificate(base, steps2, "PHP43Alt")
	if err != nil {
		t.Fatalf("EmitLeanCertificate(trace2) failed: %v", err)
	}
	if !strings.Contains(lean2, "theorem learned_length : learnedSteps.length = 7 := rfl") {
		t.Fatalf("missing exact learned_length=7:\n%s", lean2)
	}
}

func TestNegativeControlsEmitZeroLeanBytesAndSeparateNativeFromKernel(t *testing.T) {
	base := phpCNF(4, 3)

	// 1. Deleted dependency: omit {-12} and {-11} so {} cannot be derived by unit propagation.
	deletedDep := [][]int{
		{-10},
		{},
	}
	// 2. Corrupted dependency: literal flipped to impossible/unimplied unit {12}.
	corruptedDep := [][]int{
		{12},
		{},
	}
	// 3. Empty clause before unit conflict.
	earlyEmpty := [][]int{
		{},
	}

	for _, tc := range []struct {
		name    string
		learned [][]int
	}{
		{"deleted_dependency", deletedDep},
		{"corrupted_dependency", corruptedDep},
		{"empty_before_conflict", earlyEmpty},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			specPath := filepath.Join(dir, "spec.json")
			leanPath := filepath.Join(dir, "out.lean")
			statusPath := filepath.Join(dir, "status.json")
			raw, err := json.Marshal(TraceInput{Base: base, Learned: tc.learned})
			if err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(specPath, raw, 0o600); err != nil {
				t.Fatal(err)
			}
			var stdout, stderr bytes.Buffer
			code := run([]string{"-spec", specPath, "-lean-out", leanPath, "-status-json", statusPath}, &stdout, &stderr)
			if code != 1 {
				t.Fatalf("%s: exit code = %d, want 1 (stderr=%s)", tc.name, code, stderr.String())
			}
			if stdout.Len() != 0 {
				t.Fatalf("%s: expected 0 stdout bytes on failed validation, got %d", tc.name, stdout.Len())
			}
			if _, err := os.Stat(leanPath); !os.IsNotExist(err) {
				t.Fatalf("%s: lean-out file must not exist on failed validation", tc.name)
			}
			sRaw, err := os.ReadFile(statusPath)
			if err != nil {
				t.Fatalf("%s: expected status.json: %v", tc.name, err)
			}
			var sum ReplaySummary
			if err := json.Unmarshal(sRaw, &sum); err != nil {
				t.Fatal(err)
			}
			if sum.NativeVerified || sum.KernelChecked || sum.LeanEmitted || sum.Error == "" {
				t.Fatalf("%s: unexpected failure summary: %+v", tc.name, sum)
			}
		})
	}

	// 4. Positive CLI run via -cnf and -learned verifies status-json separates native_verified from kernel_checked.
	dir := t.TempDir()
	cnfPath := filepath.Join(dir, "php43.cnf")
	learnPath := filepath.Join(dir, "trace.drup")
	leanPath := filepath.Join(dir, "php43.lean")
	statusPath := filepath.Join(dir, "status.json")

	var cnfBuf strings.Builder
	cnfBuf.WriteString("p cnf 12 22\n")
	for _, cl := range base {
		for _, lit := range cl {
			cnfBuf.WriteString(strings.TrimSpace(formatIntList([]int{lit})[1 : len(formatIntList([]int{lit}))-1]))
			cnfBuf.WriteByte(' ')
		}
		cnfBuf.WriteString("0\n")
	}
	if err := os.WriteFile(cnfPath, []byte(cnfBuf.String()), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(learnPath, []byte("-3 -4 0\n-3 0\n-2 -4 0\n-2 0\n-1 -5 0\n-1 0\n0\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	var stdout, stderr bytes.Buffer
	code := run([]string{"-cnf", cnfPath, "-learned", learnPath, "-lean-out", leanPath, "-status-json", statusPath, "-namespace", "PHP43CLI"}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("CLI positive run code=%d stderr=%s", code, stderr.String())
	}
	sRaw, err := os.ReadFile(statusPath)
	if err != nil {
		t.Fatal(err)
	}
	var sum ReplaySummary
	if err := json.Unmarshal(sRaw, &sum); err != nil {
		t.Fatal(err)
	}
	if !sum.NativeVerified || sum.KernelChecked || !sum.LeanEmitted || sum.LearnedCount != 7 || sum.BaseCount != 22 {
		t.Fatalf("unexpected positive summary: %+v", sum)
	}
	leanBytes, err := os.ReadFile(leanPath)
	if err != nil || !strings.Contains(string(leanBytes), "theorem learned_length : learnedSteps.length = 7 := rfl") || !strings.Contains(string(leanBytes), "theorem replay_ok : replayTrace baseClauses learnedSteps = true := by decide") {
		t.Fatalf("unexpected lean output (%v):\n%s", err, string(leanBytes))
	}

	// 5. Non-terminal empty clause before the final step must fail closed (prevents trace-length inflation).
	inflated := [][]int{{-3, -4}, {-3}, {-2, -4}, {-2}, {-1, -5}, {-1}, {}, {99}, {}}
	if _, err := ReconstructRUPHints(base, inflated); err == nil {
		t.Fatal("expected ReconstructRUPHints to reject non-terminal empty clause")
	}

	// 6. Unwritable -status-json path must fail closed with non-zero exit code and ZERO Lean bytes emitted.
	badStatus := filepath.Join(dir, "missing-subdir", "status.json")
	noEmitLean := filepath.Join(dir, "should_not_exist.lean")
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-cnf", cnfPath, "-learned", learnPath, "-lean-out", noEmitLean, "-status-json", badStatus}, &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 on unwritable -status-json, got %d (stderr=%s)", code, stderr.String())
	}
	if !strings.Contains(stderr.String(), "write status") {
		t.Fatalf("expected status write diagnostic on stderr, got: %q", stderr.String())
	}
	if _, err := os.Stat(noEmitLean); !os.IsNotExist(err) {
		t.Fatalf("expected zero Lean bytes emitted on status-json failure, but %s exists (err=%v)", noEmitLean, err)
	}
	if stdout.Len() != 0 {
		t.Fatalf("expected empty stdout on status-json failure, got %d bytes", stdout.Len())
	}

	// 7. Colliding -lean-out and -status-json paths must be rejected fail-closed (exit 2).
	collidePath := filepath.Join(dir, "same_output.out")
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-cnf", cnfPath, "-learned", learnPath, "-lean-out", collidePath, "-status-json", collidePath}, &stdout, &stderr); code != 2 {
		t.Fatalf("expected exit 2 on colliding -lean-out/-status-json, got %d (stderr=%s)", code, stderr.String())
	}
	if _, err := os.Stat(collidePath); !os.IsNotExist(err) {
		t.Fatalf("expected colliding path %s not to be created", collidePath)
	}

	// 8. Reserved Lean keywords and bare underscore must be rejected as -namespace (exit 2).
	for _, badNS := range []string{"if", "end", "Type", "_"} {
		stdout.Reset()
		stderr.Reset()
		if code := run([]string{"-cnf", cnfPath, "-learned", learnPath, "-namespace", badNS}, &stdout, &stderr); code != 2 {
			t.Fatalf("expected exit 2 on reserved -namespace %q, got %d (stderr=%s)", badNS, code, stderr.String())
		}
	}

	// 9. Existing directory as -status-json must fail closed (exit 1) with zero Lean bytes emitted.
	dirStatus := filepath.Join(dir, "status_is_dir")
	if err := os.Mkdir(dirStatus, 0o700); err != nil {
		t.Fatal(err)
	}
	noEmitLean2 := filepath.Join(dir, "should_not_exist_dir.lean")
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-cnf", cnfPath, "-learned", learnPath, "-lean-out", noEmitLean2, "-status-json", dirStatus}, &stdout, &stderr); code != 1 {
		t.Fatalf("expected exit 1 on directory -status-json, got %d (stderr=%s)", code, stderr.String())
	}
	if _, err := os.Stat(noEmitLean2); !os.IsNotExist(err) {
		t.Fatalf("expected zero Lean bytes emitted on directory -status-json, but %s exists", noEmitLean2)
	}

	// 10. Direct VerifyRUPHints tampered hint-chain negative controls.
	smallDB := [][]int{{1}, {-1}}
	if err := VerifyRUPHints(smallDB, []int{}, []int{0, 1}); err != nil {
		t.Fatalf("expected valid hint chain [0,1] to verify, got %v", err)
	}
	tamperedChains := [][]int{
		{},        // empty hints
		{0},       // in-range unit propagation ending without conflict
		{0, 1, 0}, // early conflict before final hint
		{0, 99},   // out-of-range clause index
	}
	for i, hints := range tamperedChains {
		if err := VerifyRUPHints(smallDB, []int{}, hints); err == nil {
			t.Fatalf("tamperedChains[%d] (%v): expected VerifyRUPHints to reject tampered hint chain", i, hints)
		}
	}
}
