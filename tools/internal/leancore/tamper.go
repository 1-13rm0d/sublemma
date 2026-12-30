package leancore

import (
	"context"
	"errors"
	"strings"
	"testing"
	"time"
)

// checkFunc matches Check with the binary and context fixed by the caller.
type checkFunc func(filename, source string) (ran bool, err error)

// ctxCheckFunc matches Check with the binary fixed and a per-call context.
type ctxCheckFunc func(ctx context.Context, filename, source string) (ran bool, err error)

func defaultCtxCheck(ctx context.Context, filename, source string) (bool, error) {
	callCtx := ctx
	if callCtx == nil {
		callCtx = context.Background()
	}
	if _, hasDeadline := callCtx.Deadline(); !hasDeadline {
		var cancel context.CancelFunc
		callCtx, cancel = context.WithTimeout(callCtx, defaultLimit)
		defer cancel()
	}
	return Check(callCtx, "", filename, source)
}

func contextCheck(ctx context.Context) checkFunc {
	return func(filename, source string) (bool, error) {
		return defaultCtxCheck(ctx, filename, source)
	}
}

// TamperCase describes one independent single-replacement negative control
// against a shared untampered Lean source.
type TamperCase struct {
	Target      string
	Replacement string
}

// TamperGroup validates one immutable untampered Lean baseline lazily on first
// use and reuses that verified successful baseline across independent tamper
// cases in the same serial test group.
//
// Reuse invariants:
//   - Only an actual successful baseline run (`ran && err == nil`) enables
//     reuse; missing Lean, cancellation, or baseline failures never authorize a
//     subsequent mutant.
//   - Each case validates its own mutation target uniqueness and non-no-op
//     property before running Lean and requires its own *KernelRejectionError.
//   - When a later case supplies a context with an explicit deadline, the
//     observed monotonic duration of the original baseline run is charged
//     against that case's deadline so baseline reuse cannot grant extra budget
//     beyond what a standalone baseline+mutant run would have had. The first
//     case uses its own context unchanged (never double-charged). Contexts
//     without a deadline keep the default per-invocation defaultLimit.
type TamperGroup struct {
	validLean   string
	baselineOK  bool
	baselineDur time.Duration
	nowFunc     func() time.Time
}

// NewTamperGroup creates a TamperGroup scoped to one immutable untampered Lean
// source string.
func NewTamperGroup(validLean string) *TamperGroup {
	return &TamperGroup{
		validLean: validLean,
		nowFunc:   time.Now,
	}
}

func (g *TamperGroup) now() time.Time {
	if g.nowFunc != nil {
		return g.nowFunc()
	}
	return time.Now()
}

// AssertRejected checks one tamper mutation against the group's shared baseline
// using defaultLimit per Lean invocation.
func (g *TamperGroup) AssertRejected(tb testing.TB, target, replacement string) {
	tb.Helper()
	g.AssertRejectedContext(context.Background(), tb, target, replacement)
}

// AssertRejectedContext checks one tamper mutation against the group's shared
// baseline bounded by ctx.
func (g *TamperGroup) AssertRejectedContext(ctx context.Context, tb testing.TB, target, replacement string) {
	tb.Helper()
	g.assertRejected(ctx, tb, defaultCtxCheck, target, replacement, true)
}

func validateTamperMutation(tb testing.TB, helperName, validLean, target, replacement string) (string, bool) {
	tb.Helper()
	if target == "" {
		tb.Fatalf("leancore.%s: empty tamper target", helperName)
		return "", false
	}
	if n := strings.Count(validLean, target); n != 1 {
		tb.Fatalf("leancore.%s: tamper target occurs %d times in valid source; want exactly 1", helperName, n)
		return "", false
	}
	tampered := strings.Replace(validLean, target, replacement, 1)
	if tampered == validLean {
		tb.Fatalf("leancore.%s: tamper mutation leaves the source unchanged", helperName)
		return "", false
	}
	return tampered, true
}

func (g *TamperGroup) assertRejected(ctx context.Context, tb testing.TB, check ctxCheckFunc, target, replacement string, chargeBaseline bool) bool {
	tb.Helper()
	if ctx == nil {
		ctx = context.Background()
	}
	tampered, ok := validateTamperMutation(tb, "AssertTamperRejected", g.validLean, target, replacement)
	if !ok {
		return false
	}

	mutantCtx := ctx
	var cancel context.CancelFunc
	if !g.baselineOK {
		start := g.now()
		ran, err := check(ctx, "tamper_baseline.lean", g.validLean)
		dur := g.now().Sub(start)
		if dur < 0 {
			dur = 0
		}
		if !ran {
			if err != nil {
				tb.Fatalf("leancore.AssertTamperRejected: %v", err)
				return false
			}
			tb.Skipf("leancore.AssertTamperRejected: lean not on PATH; skipping tamper check")
			return false
		}
		if err != nil {
			tb.Fatalf("leancore.AssertTamperRejected: Lean rejected the untampered source, so the negative control is vacuous: %v", err)
			return false
		}
		g.baselineOK = true
		g.baselineDur = dur
	} else if chargeBaseline {
		if deadline, hasDeadline := ctx.Deadline(); hasDeadline {
			now := g.now()
			remaining := deadline.Sub(now) - g.baselineDur
			if remaining <= 0 {
				tb.Fatalf("leancore.AssertTamperRejected: tampered check was inconclusive (not a Lean kernel rejection): shared baseline duration %s exhausted deadline: %v", g.baselineDur, context.DeadlineExceeded)
				return false
			}
			mutantCtx, cancel = context.WithDeadline(ctx, now.Add(remaining))
			defer cancel()
		}
	}

	ran, err := check(mutantCtx, "tamper_mutant.lean", tampered)
	if !ran {
		if err == nil {
			err = errors.New("lean did not run")
		}
		tb.Fatalf("leancore.AssertTamperRejected: tampered check did not run (no kernel rejection): %v", err)
		return false
	}
	if err == nil {
		tb.Fatalf("leancore.AssertTamperRejected: Lean accepted the tampered source")
		return false
	}
	var rej *KernelRejectionError
	if !errors.As(err, &rej) {
		tb.Fatalf("leancore.AssertTamperRejected: tampered check was inconclusive (not a Lean kernel rejection): %v", err)
		return false
	}
	return true
}

// AssertTamperGroupRejected checks one or more independent tamper mutations
// against a single untampered validLean baseline (k+1 Lean kernel launches for
// k cases instead of 2k), preserving defaultLimit per Lean invocation.
func AssertTamperGroupRejected(tb testing.TB, validLean string, cases ...TamperCase) {
	tb.Helper()
	AssertTamperGroupRejectedContext(context.Background(), tb, validLean, cases...)
}

// AssertTamperGroupRejectedContext is AssertTamperGroupRejected bounded by ctx.
func AssertTamperGroupRejectedContext(ctx context.Context, tb testing.TB, validLean string, cases ...TamperCase) {
	tb.Helper()
	assertTamperGroupRejected(ctx, tb, defaultCtxCheck, validLean, cases...)
}

func assertTamperGroupRejected(ctx context.Context, tb testing.TB, check ctxCheckFunc, validLean string, cases ...TamperCase) {
	tb.Helper()
	assertTamperGroupRejectedWithClock(ctx, tb, check, time.Now, validLean, cases...)
}

func assertTamperGroupRejectedWithClock(ctx context.Context, tb testing.TB, check ctxCheckFunc, nowFunc func() time.Time, validLean string, cases ...TamperCase) {
	tb.Helper()
	if len(cases) == 0 {
		tb.Fatalf("leancore.AssertTamperGroupRejected: empty tamper case list")
		return
	}
	for _, tc := range cases {
		if _, ok := validateTamperMutation(tb, "AssertTamperGroupRejected", validLean, tc.Target, tc.Replacement); !ok {
			return
		}
	}
	g := NewTamperGroup(validLean)
	g.nowFunc = nowFunc
	for _, tc := range cases {
		if !g.assertRejected(ctx, tb, check, tc.Target, tc.Replacement, false) {
			return
		}
	}
}

// AssertTamperRejected is a negative-control helper for emitted Lean source.
// It replaces the single occurrence of target in validLean with replacement
// and requires Lean to reject the result within defaultLimit per invocation.
// It fails the test when target does not occur exactly once, when the mutation
// would leave the source unchanged, when Lean rejects validLean itself (which
// would make the negative control vacuous), when Lean accepts the tampered
// source, or when the tampered check is inconclusive (timed out, canceled,
// crashed, or failed with a non-rejection error rather than a
// *KernelRejectionError). When `lean` is absent from PATH it calls tb.Skip
// unless SUBLEMMA_REQUIRE_LEAN_CORE=1, in which case it fails closed.
func AssertTamperRejected(tb testing.TB, validLean, target, replacement string) {
	tb.Helper()
	AssertTamperRejectedContext(context.Background(), tb, validLean, target, replacement)
}

// AssertTamperRejectedContext is AssertTamperRejected bounded by ctx (falling
// back to defaultLimit per invocation when ctx has no deadline).
func AssertTamperRejectedContext(ctx context.Context, tb testing.TB, validLean, target, replacement string) {
	tb.Helper()
	assertTamperRejected(tb, contextCheck(ctx), validLean, target, replacement)
}

func assertTamperRejected(tb testing.TB, check checkFunc, validLean, target, replacement string) {
	tb.Helper()
	g := NewTamperGroup(validLean)
	g.assertRejected(context.Background(), tb, func(_ context.Context, filename, source string) (bool, error) {
		return check(filename, source)
	}, target, replacement, false)
}
