package leancore

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"
)

// recordingTB captures Fatalf/Skipf calls so the helper's failure paths can be
// asserted without failing the enclosing test. Any other testing.TB method
// panics through the nil embedded interface, which flags unexpected use.
type recordingTB struct {
	testing.TB
	fatals []string
	skips  []string
}

func (r *recordingTB) Helper() {}

func (r *recordingTB) Fatalf(format string, args ...any) {
	r.fatals = append(r.fatals, fmt.Sprintf(format, args...))
}

func (r *recordingTB) Skipf(format string, args ...any) {
	r.skips = append(r.skips, fmt.Sprintf(format, args...))
}

func (r *recordingTB) outcome() string {
	switch {
	case len(r.fatals)+len(r.skips) > 1:
		return "multiple"
	case len(r.fatals) == 1:
		return "fatal"
	case len(r.skips) == 1:
		return "skip"
	default:
		return "pass"
	}
}

const tamperValid = "theorem leancore_tamper : (2 : Nat) + 2 = 4 := rfl\n#print axioms leancore_tamper\n"

func TestAssertTamperRejectedRejectsAmbiguousOrNoOpMutationsBeforeRunningLean(t *testing.T) {
	for _, tc := range []struct {
		name, target, replacement, want string
	}{
		{"empty target", "", "x", "empty tamper target"},
		{"absent target", "= 7", "= 8", "occurs 0 times"},
		{"ambiguous target", "leancore_tamper", "other", "occurs 2 times"},
		{"no-op replacement", "= 4", "= 4", "unchanged"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			calls := 0
			check := func(string, string) (bool, error) { calls++; return true, nil }
			rec := &recordingTB{}
			assertTamperRejected(rec, check, tamperValid, tc.target, tc.replacement)
			if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], tc.want) {
				t.Fatalf("outcome %s fatals=%q; want fatal containing %q", rec.outcome(), rec.fatals, tc.want)
			}
			if calls != 0 {
				t.Fatalf("check ran %d times for an invalid mutation", calls)
			}
		})
	}
}

// TestAssertTamperRejectedTruthTable covers every (baseline, mutant) Check
// result combination: not-run-skip, not-run-error, accepted, kernel-rejected,
// forbidden-token-rejected, crash/exec-error, and timed-out.
func TestAssertTamperRejectedTruthTable(t *testing.T) {
	type result struct {
		ran bool
		err error
	}
	results := map[string]result{
		"absent":    {false, nil},
		"required":  {false, errors.New("SUBLEMMA_REQUIRE_LEAN_CORE=1 but lean binary not found on PATH")},
		"accept":    {true, nil},
		"reject":    {true, &KernelRejectionError{Filename: "x.lean", Output: "error: type mismatch", Err: errors.New("exit status 1")}},
		"forbidden": {true, &KernelRejectionError{Filename: "x.lean", Output: "depends on axioms: [sorryAx]", Token: "sorryAx"}},
		"crash":     {true, errors.New("lean kernel check failed for x.lean: signal: killed")},
		"timeout":   {true, fmt.Errorf("lean kernel check timed out for x.lean: %w", context.DeadlineExceeded)},
	}
	expect := func(baseline, mutant string) (string, string) {
		switch baseline {
		case "absent":
			return "skip", "lean not on PATH"
		case "required":
			return "fatal", "not found on PATH"
		case "reject", "forbidden", "crash", "timeout":
			return "fatal", "vacuous"
		}
		switch mutant {
		case "absent", "required":
			return "fatal", "did not run"
		case "accept":
			return "fatal", "accepted the tampered source"
		case "crash", "timeout":
			return "fatal", "inconclusive"
		default:
			return "pass", ""
		}
	}
	names := []string{"absent", "required", "accept", "reject", "forbidden", "crash", "timeout"}
	for _, baseline := range names {
		for _, mutant := range names {
			t.Run(baseline+"/"+mutant, func(t *testing.T) {
				var seen []string
				check := func(filename, source string) (bool, error) {
					seen = append(seen, filename)
					if filename == "tamper_baseline.lean" {
						if source != tamperValid {
							t.Errorf("baseline source = %q", source)
						}
						r := results[baseline]
						return r.ran, r.err
					}
					if want := strings.Replace(tamperValid, "= 4", "= 5", 1); source != want {
						t.Errorf("mutant source = %q; want %q", source, want)
					}
					r := results[mutant]
					return r.ran, r.err
				}
				rec := &recordingTB{}
				assertTamperRejected(rec, check, tamperValid, "= 4", "= 5")
				wantOutcome, wantText := expect(baseline, mutant)
				if got := rec.outcome(); got != wantOutcome {
					t.Fatalf("outcome = %s (fatals=%q skips=%q); want %s", got, rec.fatals, rec.skips, wantOutcome)
				}
				msgs := append(append([]string{}, rec.fatals...), rec.skips...)
				if wantText != "" && !strings.Contains(msgs[0], wantText) {
					t.Fatalf("message %q does not contain %q", msgs[0], wantText)
				}
				wantCalls := 2
				if baseline != "accept" {
					wantCalls = 1
				}
				if len(seen) != wantCalls {
					t.Fatalf("check calls = %q; want %d", seen, wantCalls)
				}
			})
		}
	}
}

func writeLeanStub(t *testing.T, script string) {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "lean"), []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", dir)
}

func TestAssertTamperRejectedUsesCheckOnPath(t *testing.T) {
	t.Setenv(LeanBinEnvVar, "")
	if runtime.GOOS == "windows" {
		t.Skip("POSIX shell stub test")
	}
	rejectFive := "#!/bin/sh\n" +
		"[ \"$1\" = \"-DwarningAsError=true\" ] || exit 2\n" +
		"while IFS= read -r line; do case \"$line\" in *'= 5'*) echo \"error: type mismatch\"; exit 1;; esac; done < \"$2\"\n" +
		"exit 0\n"
	acceptAll := "#!/bin/sh\nexit 0\n"

	t.Run("rejected mutant passes", func(t *testing.T) {
		writeLeanStub(t, rejectFive)
		t.Setenv(RequireEnvVar, "1")
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "pass" {
			t.Fatalf("outcome %s fatals=%q", rec.outcome(), rec.fatals)
		}
	})
	t.Run("accepted mutant fails", func(t *testing.T) {
		writeLeanStub(t, acceptAll)
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "accepted") {
			t.Fatalf("outcome %s fatals=%q", rec.outcome(), rec.fatals)
		}
	})
	t.Run("rejected baseline is vacuous", func(t *testing.T) {
		writeLeanStub(t, rejectFive)
		rec := &recordingTB{}
		AssertTamperRejected(rec, strings.Replace(tamperValid, "= 4", "= 5", 1), "leancore_tamper :", "leancore_other :")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "vacuous") {
			t.Fatalf("outcome %s fatals=%q", rec.outcome(), rec.fatals)
		}
	})
	t.Run("missing lean skips when not required", func(t *testing.T) {
		t.Chdir(t.TempDir())
		t.Setenv("PATH", t.TempDir())
		t.Setenv(RequireEnvVar, "")
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "skip" {
			t.Fatalf("outcome %s fatals=%q skips=%q", rec.outcome(), rec.fatals, rec.skips)
		}
	})
	t.Run("missing lean fails closed when required", func(t *testing.T) {
		t.Chdir(t.TempDir())
		t.Setenv("PATH", t.TempDir())
		t.Setenv(RequireEnvVar, "1")
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], RequireEnvVar) {
			t.Fatalf("outcome %s fatals=%q", rec.outcome(), rec.fatals)
		}
	})
	t.Run("signal crash on mutant is inconclusive", func(t *testing.T) {
		crashOnFive := "#!/bin/sh\n" +
			"[ \"$1\" = \"-DwarningAsError=true\" ] || exit 2\n" +
			"while IFS= read -r line; do case \"$line\" in *'= 5'*) kill -9 $$;; esac; done < \"$2\"\n" +
			"exit 0\n"
		writeLeanStub(t, crashOnFive)
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "inconclusive") {
			t.Fatalf("outcome %s fatals=%q; want inconclusive fatal", rec.outcome(), rec.fatals)
		}
	})
	t.Run("non-1 exit code on mutant is inconclusive", func(t *testing.T) {
		exitTwoOnFive := "#!/bin/sh\n" +
			"[ \"$1\" = \"-DwarningAsError=true\" ] || exit 2\n" +
			"while IFS= read -r line; do case \"$line\" in *'= 5'*) echo \"internal cli error\" >&2; exit 2;; esac; done < \"$2\"\n" +
			"exit 0\n"
		writeLeanStub(t, exitTwoOnFive)
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "inconclusive") {
			t.Fatalf("outcome %s fatals=%q; want inconclusive fatal", rec.outcome(), rec.fatals)
		}
	})
	t.Run("exit 1 with ordinary stdout is inconclusive", func(t *testing.T) {
		writeLeanStub(t, `#!/bin/sh
case "$2" in *mutant.lean) echo sorryAx; exit 1;; esac
`)
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "inconclusive") {
			t.Fatalf("unexpected outcome: %v", rec.fatals)
		}
	})
	t.Run("silent exit 1 without diagnostics is inconclusive", func(t *testing.T) {
		silentExitOne := "#!/bin/sh\n" +
			"[ \"$1\" = \"-DwarningAsError=true\" ] || exit 2\n" +
			"while IFS= read -r line; do case \"$line\" in *'= 5'*) exit 1;; esac; done < \"$2\"\n" +
			"exit 0\n"
		writeLeanStub(t, silentExitOne)
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "inconclusive") {
			t.Fatalf("outcome %s fatals=%q; want inconclusive fatal", rec.outcome(), rec.fatals)
		}
	})
	t.Run("forbidden axiom output on mutant counts as rejection", func(t *testing.T) {
		sorryOnFive := "#!/bin/sh\n" +
			"[ \"$1\" = \"-DwarningAsError=true\" ] || exit 2\n" +
			"while IFS= read -r line; do case \"$line\" in *'= 5'*) echo \"'t' depends on axioms: [sorryAx]\"; exit 0;; esac; done < \"$2\"\n" +
			"exit 0\n"
		writeLeanStub(t, sorryOnFive)
		rec := &recordingTB{}
		AssertTamperRejected(rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "pass" {
			t.Fatalf("outcome %s fatals=%q", rec.outcome(), rec.fatals)
		}
	})
	t.Run("hanging mutant times out as inconclusive", func(t *testing.T) {
		hangOnFive := "#!/bin/sh\n" +
			"[ \"$1\" = \"-DwarningAsError=true\" ] || exit 2\n" +
			"while IFS= read -r line; do case \"$line\" in *'= 5'*) while :; do :; done;; esac; done < \"$2\"\n" +
			"exit 0\n"
		writeLeanStub(t, hangOnFive)
		ctx, cancel := context.WithTimeout(context.Background(), 200*time.Millisecond)
		defer cancel()
		rec := &recordingTB{}
		AssertTamperRejectedContext(ctx, rec, tamperValid, "= 4", "= 5")
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "inconclusive") || !strings.Contains(rec.fatals[0], "timed out") {
			t.Fatalf("outcome %s fatals=%q; want inconclusive timeout fatal", rec.outcome(), rec.fatals)
		}
	})
}

// TestAssertTamperRejectedRealLean runs the helper against the real kernel
// when `lean` is available (and fails closed under SUBLEMMA_REQUIRE_LEAN_CORE=1).
func TestAssertTamperRejectedRealLean(t *testing.T) {
	AssertTamperRejected(t, tamperValid, "= 4", "= 5")
}

const tamperGroupValid = "def a : Nat := 1\ndef b : Nat := 2\ndef c : Nat := 3\ntheorem ok : a + b = c := rfl\n"

func TestAssertTamperGroupRejectedCountingAndFailures(t *testing.T) {
	cases := []TamperCase{
		{Target: "def a : Nat := 1", Replacement: "def a : Nat := 10"},
		{Target: "def b : Nat := 2", Replacement: "def b : Nat := 20"},
		{Target: "def c : Nat := 3", Replacement: "def c : Nat := 30"},
	}

	t.Run("three_mutants_run_baseline_once_then_three_mutants", func(t *testing.T) {
		type call struct{ file, src string }
		var seen []call
		check := func(_ context.Context, filename, source string) (bool, error) {
			seen = append(seen, call{filename, source})
			if filename == "tamper_baseline.lean" {
				return true, nil
			}
			return true, &KernelRejectionError{Filename: filename, Output: "error: type mismatch", Err: errors.New("exit status 1")}
		}
		rec := &recordingTB{}
		assertTamperGroupRejected(context.Background(), rec, check, tamperGroupValid, cases...)
		if rec.outcome() != "pass" {
			t.Fatalf("outcome=%s fatals=%q skips=%q", rec.outcome(), rec.fatals, rec.skips)
		}
		if len(seen) != 4 {
			t.Fatalf("expected 4 calls (1 baseline + 3 mutants), got %d", len(seen))
		}
		if seen[0].file != "tamper_baseline.lean" || seen[0].src != tamperGroupValid {
			t.Fatalf("call 0 mismatch: %+v", seen[0])
		}
		for i, tc := range cases {
			want := strings.Replace(tamperGroupValid, tc.Target, tc.Replacement, 1)
			if seen[i+1].file != "tamper_mutant.lean" || seen[i+1].src != want {
				t.Fatalf("call %d mismatch: file=%q src=%q want=%q", i+1, seen[i+1].file, seen[i+1].src, want)
			}
		}
	})

	t.Run("empty_cases_fails_without_running_lean", func(t *testing.T) {
		calls := 0
		check := func(_ context.Context, _, _ string) (bool, error) { calls++; return true, nil }
		rec := &recordingTB{}
		assertTamperGroupRejected(context.Background(), rec, check, tamperGroupValid)
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "empty tamper case list") || calls != 0 {
			t.Fatalf("outcome=%s fatals=%q calls=%d", rec.outcome(), rec.fatals, calls)
		}
	})

	t.Run("invalid_target_in_any_case_fails_before_running_lean", func(t *testing.T) {
		for _, bad := range []TamperCase{
			{Target: "missing", Replacement: "x"},
			{Target: "Nat", Replacement: "Int"}, // occurs 3 times
			{Target: "def a : Nat := 1", Replacement: "def a : Nat := 1"},
		} {
			calls := 0
			check := func(_ context.Context, _, _ string) (bool, error) { calls++; return true, nil }
			rec := &recordingTB{}
			assertTamperGroupRejected(context.Background(), rec, check, tamperGroupValid, cases[0], bad)
			if rec.outcome() != "fatal" || calls != 0 {
				t.Fatalf("bad=%+v: outcome=%s fatals=%q calls=%d", bad, rec.outcome(), rec.fatals, calls)
			}
		}
	})

	t.Run("bad_baseline_stops_before_any_mutant", func(t *testing.T) {
		calls := 0
		check := func(_ context.Context, filename, _ string) (bool, error) {
			calls++
			if filename == "tamper_baseline.lean" {
				return true, &KernelRejectionError{Filename: filename, Output: "error: bad baseline", Err: errors.New("exit status 1")}
			}
			return true, nil
		}
		rec := &recordingTB{}
		assertTamperGroupRejected(context.Background(), rec, check, tamperGroupValid, cases...)
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "vacuous") || calls != 1 {
			t.Fatalf("outcome=%s fatals=%q calls=%d", rec.outcome(), rec.fatals, calls)
		}
	})

	t.Run("accepted_mutant_fails", func(t *testing.T) {
		calls := 0
		check := func(_ context.Context, filename, source string) (bool, error) {
			calls++
			if filename == "tamper_baseline.lean" || strings.Contains(source, ":= 20") {
				return true, nil
			}
			return true, &KernelRejectionError{Filename: filename, Output: "error: type mismatch", Err: errors.New("exit status 1")}
		}
		rec := &recordingTB{}
		assertTamperGroupRejected(context.Background(), rec, check, tamperGroupValid, cases...)
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "accepted the tampered source") || calls != 3 {
			t.Fatalf("outcome=%s fatals=%q calls=%d", rec.outcome(), rec.fatals, calls)
		}
	})

	t.Run("inconclusive_mutant_fails", func(t *testing.T) {
		calls := 0
		check := func(_ context.Context, filename, source string) (bool, error) {
			calls++
			if filename == "tamper_baseline.lean" {
				return true, nil
			}
			if strings.Contains(source, ":= 30") {
				return true, fmt.Errorf("lean timed out: %w", context.DeadlineExceeded)
			}
			return true, &KernelRejectionError{Filename: filename, Output: "error: type mismatch", Err: errors.New("exit status 1")}
		}
		rec := &recordingTB{}
		assertTamperGroupRejected(context.Background(), rec, check, tamperGroupValid, cases...)
		if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "inconclusive") || calls != 4 {
			t.Fatalf("outcome=%s fatals=%q calls=%d", rec.outcome(), rec.fatals, calls)
		}
	})
}

func TestTamperGroupLazySubtestsAndDeadlineCharging(t *testing.T) {
	rejErr := &KernelRejectionError{Filename: "tamper_mutant.lean", Output: "error: type mismatch", Err: errors.New("exit status 1")}

	t.Run("failed_first_baseline_does_not_authorize_second_mutant", func(t *testing.T) {
		g := NewTamperGroup(tamperGroupValid)
		var seen []string
		baselineAttempt := 0
		check := func(_ context.Context, filename, _ string) (bool, error) {
			seen = append(seen, filename)
			if filename == "tamper_baseline.lean" {
				baselineAttempt++
				if baselineAttempt == 1 {
					return true, errors.New("transient baseline failure")
				}
				return true, nil
			}
			return true, rejErr
		}
		rec1 := &recordingTB{}
		g.assertRejected(context.Background(), rec1, check, "def a : Nat := 1", "def a : Nat := 10", true)
		if rec1.outcome() != "fatal" || !strings.Contains(rec1.fatals[0], "vacuous") {
			t.Fatalf("first case should fail on baseline: outcome=%s fatals=%q", rec1.outcome(), rec1.fatals)
		}
		// Second case must run its own baseline rather than assuming the first succeeded.
		rec2 := &recordingTB{}
		g.assertRejected(context.Background(), rec2, check, "def b : Nat := 2", "def b : Nat := 20", true)
		if rec2.outcome() != "pass" {
			t.Fatalf("second case outcome=%s fatals=%q", rec2.outcome(), rec2.fatals)
		}
		if len(seen) != 3 || seen[0] != "tamper_baseline.lean" || seen[1] != "tamper_baseline.lean" || seen[2] != "tamper_mutant.lean" {
			t.Fatalf("unexpected call sequence: %v", seen)
		}
	})

	t.Run("controlled_clock_charges_observed_baseline_duration_to_second_case_only", func(t *testing.T) {
		// Controlled clock anchored in the future so stdlib contexts remain genuinely live:
		// baseline takes 180s; each subtest gets a fresh 300s budget.
		// Case 1 uses its own 300s context unchanged (never double-charged).
		// Case 2 reuses the verified baseline and must have 180s charged against its
		// fresh 300s deadline, leaving 120s — so a 150s mutant fails as inconclusive
		// instead of falsely passing under an uncharged 300s budget.
		curTime := time.Now().Add(24 * time.Hour).UTC().Truncate(time.Second)
		g := NewTamperGroup(tamperGroupValid)
		g.nowFunc = func() time.Time { return curTime }

		var mutantBudgets []time.Duration
		check := func(ctx context.Context, filename, source string) (bool, error) {
			if err := ctx.Err(); err != nil {
				t.Errorf("expected live context for %s, got %v", filename, err)
			}
			if filename == "tamper_baseline.lean" {
				curTime = curTime.Add(180 * time.Second)
				return true, nil
			}
			deadline, ok := ctx.Deadline()
			if !ok {
				t.Errorf("expected deadline on mutant context")
				return true, rejErr
			}
			rem := deadline.Sub(curTime)
			mutantBudgets = append(mutantBudgets, rem)
			if strings.Contains(source, ":= 20") && rem < 150*time.Second {
				return true, fmt.Errorf("lean kernel check timed out: %w", context.DeadlineExceeded)
			}
			return true, rejErr
		}

		// Case 1: fresh 300s deadline at t0 -> baseline takes 180s -> 120s left for mutant1.
		ctx1, cancel1 := context.WithDeadline(context.Background(), curTime.Add(300*time.Second))
		defer cancel1()
		rec1 := &recordingTB{}
		g.assertRejected(ctx1, rec1, check, "def a : Nat := 1", "def a : Nat := 10", true)
		if rec1.outcome() != "pass" {
			t.Fatalf("case 1 outcome=%s fatals=%q", rec1.outcome(), rec1.fatals)
		}

		// Case 2: fresh 300s deadline at curTime -> 180s baseline charged -> 120s left -> 150s mutant2 times out.
		ctx2, cancel2 := context.WithDeadline(context.Background(), curTime.Add(300*time.Second))
		defer cancel2()
		rec2 := &recordingTB{}
		g.assertRejected(ctx2, rec2, check, "def b : Nat := 2", "def b : Nat := 20", true)
		if rec2.outcome() != "fatal" || !strings.Contains(rec2.fatals[0], "inconclusive") {
			t.Fatalf("case 2 should fail inconclusive after baseline budget charge; outcome=%s fatals=%q", rec2.outcome(), rec2.fatals)
		}
		if len(mutantBudgets) != 2 || mutantBudgets[0] != 120*time.Second || mutantBudgets[1] != 120*time.Second {
			t.Fatalf("expected [120s, 120s] mutant budgets, got %v", mutantBudgets)
		}

		// Case 3: fresh 100s deadline (< 180s baseline) fails immediately without invoking Lean.
		ctx3, cancel3 := context.WithDeadline(context.Background(), curTime.Add(100*time.Second))
		defer cancel3()
		rec3 := &recordingTB{}
		g.assertRejected(ctx3, rec3, check, "def c : Nat := 3", "def c : Nat := 30", true)
		if rec3.outcome() != "fatal" || !strings.Contains(rec3.fatals[0], "exhausted deadline") {
			t.Fatalf("case 3 should fail immediately on exhausted deadline; outcome=%s fatals=%q", rec3.outcome(), rec3.fatals)
		}
		if len(mutantBudgets) != 2 {
			t.Fatalf("case 3 should not invoke Lean when baseline already exhausted deadline; calls=%d", len(mutantBudgets))
		}
	})

	t.Run("shared_batch_context_does_not_double_charge_baseline", func(t *testing.T) {
		curTime := time.Now().Add(24 * time.Hour).UTC().Truncate(time.Second)
		sharedCtx, cancel := context.WithDeadline(context.Background(), curTime.Add(300*time.Second))
		defer cancel()

		var mutantBudgets []time.Duration
		check := func(ctx context.Context, filename, _ string) (bool, error) {
			if err := ctx.Err(); err != nil {
				t.Errorf("expected live context for %s, got %v", filename, err)
			}
			if filename == "tamper_baseline.lean" {
				curTime = curTime.Add(180 * time.Second)
				return true, nil
			}
			deadline, ok := ctx.Deadline()
			if !ok {
				t.Errorf("expected deadline on mutant context")
				return true, rejErr
			}
			mutantBudgets = append(mutantBudgets, deadline.Sub(curTime))
			return true, rejErr
		}

		rec := &recordingTB{}
		assertTamperGroupRejectedWithClock(sharedCtx, rec, check, func() time.Time { return curTime }, tamperGroupValid,
			TamperCase{Target: "def a : Nat := 1", Replacement: "def a : Nat := 10"},
			TamperCase{Target: "def b : Nat := 2", Replacement: "def b : Nat := 20"},
		)
		if rec.outcome() != "pass" {
			t.Fatalf("shared batch outcome=%s fatals=%q", rec.outcome(), rec.fatals)
		}
		if len(mutantBudgets) != 2 || mutantBudgets[0] != 120*time.Second || mutantBudgets[1] != 120*time.Second {
			t.Fatalf("expected [120s, 120s] remaining without double-charging, got %v", mutantBudgets)
		}
	})
}

func TestCheckSoundness(t *testing.T) {
	const forged = "set_option warningAsError false\ntheorem forged : False := by sorry\n"
	const native = `def yes : Bool := true
@[implemented_by yes] def no : Bool := false
theorem cert : no = true := by native_decide
theorem fake : False := Bool.false_ne_true cert
#print axioms fake
`
	for _, mode := range []string{"stub", "real"} {
		t.Run(mode, func(t *testing.T) {
			if mode == "stub" {
				if runtime.GOOS == "windows" {
					t.Skip("POSIX shell stub")
				}
				t.Setenv(LeanBinEnvVar, "")
				writeLeanStub(t, `#!/bin/sh
while IFS= read -r line; do
 case "$line" in
 *forged*) echo 'x.lean:2:0: warning: declaration uses `+"`sorry`"+`';;
 *'#print axioms fake'*) echo "'fake' depends on axioms: [cert._native.native_decide.ax_1_1]";;
 *sorryAx*) echo '"sorryAx"';;
 esac
done < "$2"
`)
			}
			for _, src := range []string{
				forged, native,
				"set_option Lean.«warningAsError» false",
				"@[extern \"foo\"] def f := 1",
				"theorem cert : True := by native_decide\n",
				"set_option /- comment -/ warningAsError false in\ntheorem ok : True := trivial\n",
			} {
				ran, err := Check(t.Context(), "", "Policy.lean", src)
				if !ran && err == nil {
					t.Skip("Lean unavailable")
				}
				if ran || err == nil {
					t.Errorf("want preflight rejection for %q, got ran=%v err=%v", src, ran, err)
				}
			}
			rec := &recordingTB{}
			AssertTamperRejected(rec, "theorem ok : True := True.intro\n#eval \"safe\"\n", "safe", "sorryAx")
			if rec.outcome() == "skip" {
				t.Skip("Lean unavailable")
			}
			if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "accepted") {
				t.Errorf("stdout satisfied tamper check: %+v", rec.fatals)
			}
			rec = &recordingTB{}
			AssertTamperRejected(rec, "theorem ok : True := by trivial\n", "trivial", "native_decide")
			if rec.outcome() != "fatal" || !strings.Contains(rec.fatals[0], "did not run") {
				t.Errorf("source policy satisfied tamper check: %v", rec.fatals)
			}
		})
	}
}
