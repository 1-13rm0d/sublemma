package main

import (
	"bytes"
	"fmt"
	"math/big"
	"os/exec"
	"strings"
	"testing"
	"time"
)

func mustSearchFactorPair(t *testing.T, n uint64, opts FactorPairSearchOptions) FactorPairReceipt {
	t.Helper()
	rec, err := SearchSquarePlusSquareFactorPair(n, opts)
	if err != nil {
		t.Fatalf("SearchSquarePlusSquareFactorPair(%d) unexpected error: %v", n, err)
	}
	return rec
}

func TestSquareFactorPairProjectionThrough4096CrossCheck(t *testing.T) {
	t.Parallel()
	// Known A282161 initial values a(1..12) from OEIS A282161.
	wantFirst12 := []int{1, 3, 2, 2, 5, 4, 2, 2, 4, 6, 4, 3}
	// Expected a(n) = 1 values <= 4096: 16^k * m for m in {1, 23, 28, 79, 119, 191, 223, 263, 463, 703, 860, 1052}.
	wantOneWitness := map[uint64]bool{
		1: true, 16: true, 256: true, 4096: true,
		23: true, 368: true,
		28: true, 448: true,
		79: true, 1264: true,
		119: true, 1904: true,
		191: true, 3056: true,
		223: true, 3568: true,
		263: true, 463: true, 703: true, 860: true, 1052: true,
	}

	check := func(t *testing.T, n uint64) {
		rec := mustSearchFactorPair(t, n, FactorPairSearchOptions{})
		if rec.Outcome != OutcomeFullDomainExhausted {
			t.Fatalf("n=%d: expected full_domain_exhausted, got %s", n, rec.Outcome)
		}
		if err := VerifyFactorPairReceipt(rec); err != nil {
			t.Fatalf("n=%d: VerifyFactorPairReceipt failed: %v", n, err)
		}
		direct := EnumerateSquarePlusSquareDirect(n)
		if len(rec.Witnesses) != len(direct) {
			t.Fatalf("n=%d: factor-pair count %d != direct count %d", n, len(rec.Witnesses), len(direct))
		}
		for i := range direct {
			if rec.Witnesses[i] != direct[i] {
				t.Fatalf("n=%d: witness[%d] mismatch: factor-pair=%+v direct=%+v", n, i, rec.Witnesses[i], direct[i])
			}
		}
		if n <= 12 && len(rec.Witnesses) != wantFirst12[n-1] {
			t.Fatalf("n=%d: a(n)=%d, want %d", n, len(rec.Witnesses), wantFirst12[n-1])
		}
		if len(rec.Witnesses) == 0 {
			t.Fatalf("n=%d: expected at least 1 witness", n)
		}
		if got := len(rec.Witnesses) == 1; got != wantOneWitness[n] {
			t.Fatalf("n=%d: one witness = %t, want %t", n, got, wantOneWitness[n])
		}
	}

	// Batch inputs to amortize subtest overhead while distributing the larger cases.
	const batch = 256
	for first := uint64(1); first <= 4096; first += batch {
		t.Run(fmt.Sprintf("%d-%d", first, first+batch-1), func(t *testing.T) {
			t.Parallel()
			for n := first; n < first+batch; n++ {
				check(t, n)
			}
		})
	}
}

func TestSquareFactorPair21695ControlsAndRejection(t *testing.T) {
	t.Parallel()
	rec := mustSearchFactorPair(t, 21695, FactorPairSearchOptions{})
	if rec.Outcome != OutcomeFullDomainExhausted {
		t.Fatalf("n=21695: expected full_domain_exhausted, got %s", rec.Outcome)
	}
	if err := VerifyFactorPairReceipt(rec); err != nil {
		t.Fatalf("n=21695: VerifyFactorPairReceipt failed: %v", err)
	}

	var found1, found2 *SquareWitness
	for i := range rec.Witnesses {
		w := rec.Witnesses[i]
		if w.X == 9 && w.Y == 147 && w.Z == 1 && w.W == 2 {
			c := w
			found1 = &c
		}
		if w.X == 9 && w.Y == 89 && w.Z == 117 && w.W == 2 {
			c := w
			found2 = &c
		}
	}
	if found1 == nil || found2 == nil {
		t.Fatalf("n=21695: expected both (9,147,1,2) and (9,89,117,2) in %d witnesses", len(rec.Witnesses))
	}
	if found1.Q != 733 || found2.Q != 733 {
		t.Fatalf("n=21695: expected auxiliary root q=733 for both, got %d and %d", found1.Q, found2.Q)
	}

	// Verify reflection shortcut maps (9,147,1,2) -> (9,89,117,2).
	ref, ok := ReflectSquareWitness(*found1)
	if !ok {
		t.Fatalf("expected ReflectSquareWitness to succeed on (9,147,1,2)")
	}
	if ref != *found2 {
		t.Fatalf("reflection mismatch: got %+v, want %+v", ref, *found2)
	}

	// Negative rejection controls.
	badCoords := *found1
	badCoords.Y++
	if err := VerifySquareWitnessExact(21695, badCoords); err == nil {
		t.Fatalf("expected changed tuple coordinate to be rejected")
	}

	zeroW := *found1
	zeroW.W = 0
	if err := VerifySquareWitnessExact(21695, zeroW); err == nil {
		t.Fatalf("expected w=0 to be rejected")
	}

	badParity := *found1
	badParity.D++
	if err := VerifySquareWitnessExact(21695, badParity); err == nil {
		t.Fatalf("expected invalid parity/sign d to be rejected")
	}

	badFactor := *found1
	badFactor.U += 2
	if err := VerifySquareWitnessExact(21695, badFactor); err == nil {
		t.Fatalf("expected invalid factor pair to be rejected")
	}

	// Duplicate witness in receipt must be rejected.
	dupRec := rec
	dupRec.Witnesses = []SquareWitness{*found2, *found2}
	if err := VerifyFactorPairReceipt(dupRec); err == nil {
		t.Fatalf("expected duplicate witnesses in receipt to be rejected")
	}

	// Unsorted witnesses must be rejected.
	unsortedRec := rec
	unsortedRec.Witnesses = []SquareWitness{*found1, *found2} // (9,147,1,2) > (9,89,117,2)
	if err := VerifyFactorPairReceipt(unsortedRec); err == nil {
		t.Fatalf("expected unsorted witnesses in receipt to be rejected")
	}
}

func TestSquareFactorPair10730903DistinctOutcomes(t *testing.T) {
	t.Parallel()
	const n = uint64(10730903)

	// 1. Bounded slice x <= 81 -> exactly 1 witness, OutcomeBoundedSliceExhausted.
	sliceRec := mustSearchFactorPair(t, n, FactorPairSearchOptions{MaxX: 81})
	if sliceRec.Outcome != OutcomeBoundedSliceExhausted {
		t.Fatalf("x<=81: expected bounded_slice_exhausted, got %s", sliceRec.Outcome)
	}
	if len(sliceRec.Witnesses) != 1 {
		t.Fatalf("x<=81: expected 1 witness, got %d (%+v)", len(sliceRec.Witnesses), sliceRec.Witnesses)
	}
	if err := VerifyFactorPairReceipt(sliceRec); err != nil {
		t.Fatalf("x<=81: VerifyFactorPairReceipt failed: %v", err)
	}

	// Promoting bounded slice to full_domain_exhausted must be rejected fail-closed.
	bogusFull := sliceRec
	bogusFull.Outcome = OutcomeFullDomainExhausted
	if err := VerifyFactorPairReceipt(bogusFull); err == nil {
		t.Fatalf("expected bounded slice claiming full_domain_exhausted to fail verification")
	}

	// 2. Palette hit (stop at TargetCount=1) -> OutcomePaletteHit.
	hitRec := mustSearchFactorPair(t, n, FactorPairSearchOptions{MaxX: 81, TargetCount: 1})
	if hitRec.Outcome != OutcomePaletteHit || len(hitRec.Witnesses) != 1 {
		t.Fatalf("palette hit: expected palette_hit with 1 witness, got %s (%d)", hitRec.Outcome, len(hitRec.Witnesses))
	}
	if err := VerifyFactorPairReceipt(hitRec); err != nil {
		t.Fatalf("palette hit: VerifyFactorPairReceipt failed: %v", err)
	}

	// 3. Resource limit (tiny step cap) -> OutcomeResourceLimit.
	limRec := mustSearchFactorPair(t, n, FactorPairSearchOptions{MaxSteps: 50})
	if limRec.Outcome != OutcomeResourceLimit {
		t.Fatalf("resource limit: expected resource_limit, got %s", limRec.Outcome)
	}
	if err := VerifyFactorPairReceipt(limRec); err != nil {
		t.Fatalf("resource limit: VerifyFactorPairReceipt failed: %v", err)
	}
	// Promoting resource_limit to full_domain_exhausted (even with FullDomain=true) must fail closed.
	bogusLimFull := limRec
	bogusLimFull.Outcome = OutcomeFullDomainExhausted
	bogusLimFull.Coverage.FullDomain = true
	if err := VerifyFactorPairReceipt(bogusLimFull); err == nil {
		t.Fatalf("expected resource-limited receipt promoted to full_domain_exhausted to fail verification")
	}
	bogusLimSlice := limRec
	bogusLimSlice.Outcome = OutcomeBoundedSliceExhausted
	bogusLimSlice.Coverage.MaxX = 81
	if err := VerifyFactorPairReceipt(bogusLimSlice); err == nil {
		t.Fatalf("expected resource-limited receipt promoted to bounded_slice_exhausted to fail verification")
	}

	// 4. Full domain replay -> 49 witnesses including (121, 2065, 609, 2466).
	fullRec := mustSearchFactorPair(t, n, FactorPairSearchOptions{})
	if fullRec.Outcome != OutcomeFullDomainExhausted {
		t.Fatalf("full domain: expected full_domain_exhausted, got %s", fullRec.Outcome)
	}
	if len(fullRec.Witnesses) != 49 {
		t.Fatalf("full domain: expected 49 witnesses, got %d", len(fullRec.Witnesses))
	}
	if err := VerifyFactorPairReceipt(fullRec); err != nil {
		t.Fatalf("full domain: VerifyFactorPairReceipt failed: %v", err)
	}
	foundSecond := false
	for _, w := range fullRec.Witnesses {
		if w.X == 121 && w.Y == 2065 && w.Z == 609 && w.W == 2466 {
			foundSecond = true
			break
		}
	}
	if !foundSecond {
		t.Fatalf("full domain: expected witness (121,2065,609,2466) among 49 witnesses")
	}
}

func TestSquareFactorPairLargeNAndReceiptFailClosed(t *testing.T) {
	t.Parallel()
	// 0. n == 0 must fail closed instead of returning an unverifiable receipt.
	if _, err := SearchSquarePlusSquareFactorPair(0, FactorPairSearchOptions{}); err == nil {
		t.Fatalf("expected SearchSquarePlusSquareFactorPair(0) to return an error")
	}

	// 1. n > MaxUint64/5 where 5*(n - x^2) - d^2 > MaxUint64:
	// n = 1^2 + 9^2 + 1^2 + 2000000002^2 = 4000000008000000087 (7 mod 8 -> no x=0 witness,
	// first factor pair (u,v)=(2,72) has d=7 and hits on step 1).
	const bigN = uint64(4_000_000_008_000_000_087)
	bigRec := mustSearchFactorPair(t, bigN, FactorPairSearchOptions{
		MaxX:        1,
		TargetCount: 1,
		MaxSteps:    1000,
	})
	if bigRec.Outcome != OutcomePaletteHit || len(bigRec.Witnesses) != 1 {
		t.Fatalf("bigN: expected palette_hit with 1 witness, got %s (%+v)", bigRec.Outcome, bigRec.Witnesses)
	}
	w := bigRec.Witnesses[0]
	if w.X != 1 || w.Y != 9 || w.Z != 1 || w.W != 2_000_000_002 {
		t.Fatalf("bigN: unexpected witness %+v", w)
	}
	if err := VerifyFactorPairReceipt(bigRec); err != nil {
		t.Fatalf("bigN: VerifyFactorPairReceipt failed: %v", err)
	}

	// 2. exactAuxSqrt must not overflow uint64 when (12*x)^2 + (5*d)^2 > MaxUint64.
	if qBig, ok := exactAuxSqrt(900_000_000, 0); !ok || qBig != 10_800_000_000 {
		t.Fatalf("exactAuxSqrt(900000000, 0) = (%d, %v), want (10800000000, true)", qBig, ok)
	}
	if _, ok := exactAuxSqrt(900_000_000, 1); ok {
		t.Fatalf("exactAuxSqrt(900000000, 1) unexpectedly reported a square")
	}

	// 3. ReflectSquareWitness must not wrap 2*w.Z when Z >= 1<<63.
	if _, ok := ReflectSquareWitness(SquareWitness{X: 0, Y: 5, Z: 1 << 63, W: 1}); ok {
		t.Fatalf("expected ReflectSquareWitness to reject Z = 1<<63 without wraparound")
	}

	// 3. Negative TargetCount is clamped to 0 by search and rejected by verifier.
	clamped := mustSearchFactorPair(t, 1, FactorPairSearchOptions{TargetCount: -3})
	if clamped.Coverage.TargetCount != 0 {
		t.Fatalf("expected negative TargetCount clamped to 0, got %d", clamped.Coverage.TargetCount)
	}
	if err := VerifyFactorPairReceipt(clamped); err != nil {
		t.Fatalf("clamped receipt should verify: %v", err)
	}

	// 4. VerifyFactorPairReceipt fail-closed invariants.
	badReceipts := []struct {
		name string
		rec  FactorPairReceipt
	}{
		{
			name: "palette_hit_claims_full_domain",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomePaletteHit,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: true, TargetCount: 1},
				Witnesses: clamped.Witnesses,
			},
		},
		{
			name: "palette_hit_zero_target",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomePaletteHit,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: false, TargetCount: 0},
				Witnesses: clamped.Witnesses,
			},
		},
		{
			name: "palette_hit_under_target",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomePaletteHit,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: false, TargetCount: 2},
				Witnesses: clamped.Witnesses,
			},
		},
		{
			name: "resource_limit_claims_full_domain",
			rec: FactorPairReceipt{
				N:        10,
				Outcome:  OutcomeResourceLimit,
				Coverage: FactorPairCoverage{MaxX: 3, FullDomain: true, MaxSteps: 5, StepsUsed: 5},
			},
		},
		{
			name: "full_domain_exhausted_with_met_target",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomeFullDomainExhausted,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: true, TargetCount: 1},
				Witnesses: clamped.Witnesses,
			},
		},
		{
			name: "bounded_slice_exhausted_with_met_target",
			rec: FactorPairReceipt{
				N:         10,
				Outcome:   OutcomeBoundedSliceExhausted,
				Coverage:  FactorPairCoverage{MaxX: 1, FullDomain: false, TargetCount: 1},
				Witnesses: mustSearchFactorPair(t, 10, FactorPairSearchOptions{MaxX: 1, TargetCount: 1}).Witnesses,
			},
		},
		{
			name: "resource_limit_with_met_target",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomeResourceLimit,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: false, TargetCount: 1, MaxSteps: 5, StepsUsed: 5},
				Witnesses: clamped.Witnesses,
			},
		},
		{
			name: "fabricated_empty_full_domain_exhausted",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomeFullDomainExhausted,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: true},
				Witnesses: nil,
			},
		},
		{
			name: "fabricated_empty_bounded_slice_exhausted",
			rec: FactorPairReceipt{
				N:         10,
				Outcome:   OutcomeBoundedSliceExhausted,
				Coverage:  FactorPairCoverage{MaxX: 1, FullDomain: false},
				Witnesses: nil,
			},
		},
		{
			name: "fabricated_resource_limit_on_n1",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomeResourceLimit,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: false, MaxSteps: 5, StepsUsed: 5},
				Witnesses: nil,
			},
		},
		{
			name: "tampered_steps_used",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomeFullDomainExhausted,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: true, MaxSteps: clamped.Coverage.MaxSteps, StepsUsed: clamped.Coverage.StepsUsed + 7},
				Witnesses: clamped.Witnesses,
			},
		},
		{
			name: "negative_target_count",
			rec: FactorPairReceipt{
				N:         1,
				Outcome:   OutcomeFullDomainExhausted,
				Coverage:  FactorPairCoverage{MaxX: 0, FullDomain: true, TargetCount: -1},
				Witnesses: clamped.Witnesses,
			},
		},
		{
			name: "negative_generation_time",
			rec: FactorPairReceipt{
				N:                1,
				Outcome:          OutcomeFullDomainExhausted,
				Coverage:         FactorPairCoverage{MaxX: 0, FullDomain: true},
				Witnesses:        clamped.Witnesses,
				GenerationTimeNS: -1,
			},
		},
	}
	for _, tc := range badReceipts {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if err := VerifyFactorPairReceipt(tc.rec); err == nil {
				t.Fatalf("%s: expected VerifyFactorPairReceipt to fail closed", tc.name)
			}
		})
	}
}

func TestEmitSquareFactorPairLeanAndOptionalKernelCheck(t *testing.T) {
	t.Parallel()
	oneRec := mustSearchFactorPair(t, 1, FactorPairSearchOptions{})
	twoRec := mustSearchFactorPair(t, 21695, FactorPairSearchOptions{})
	// Restrict twoRec to the two canonical q=733 control witnesses for the tiny Lean fixture.
	var pair []SquareWitness
	for _, w := range twoRec.Witnesses {
		if w.X == 9 && w.W == 2 && ((w.Y == 89 && w.Z == 117) || (w.Y == 147 && w.Z == 1)) {
			pair = append(pair, w)
		}
	}
	if len(pair) != 2 {
		t.Fatalf("expected 2 control witnesses at 21695, got %d", len(pair))
	}
	twoTiny := FactorPairReceipt{
		N:       21695,
		Outcome: OutcomePaletteHit,
		Coverage: FactorPairCoverage{
			MaxX:        9,
			FullDomain:  false,
			TargetCount: 2,
		},
		Witnesses: pair,
	}

	leanSrc, err := EmitSquareFactorPairLean(oneRec, twoTiny)
	if err != nil {
		t.Fatalf("EmitSquareFactorPairLean failed: %v", err)
	}
	for _, banned := range []string{"sorry", "admit", "axiom ", "native_decide"} {
		if strings.Contains(leanSrc, banned) {
			t.Fatalf("emitted Lean contains banned token %q", banned)
		}
	}
	for _, want := range []string{
		"theorem factor_pair_forward",
		"theorem factor_pair_converse",
		"theorem one_witness_fixture_1",
		"theorem two_witness_fixture_21695",
	} {
		if !strings.Contains(leanSrc, want) {
			t.Fatalf("emitted Lean missing %q", want)
		}
	}

	// If a local Lean 4 binary is available, verify kernel elaboration and log generation vs kernel time separately.
	leanBin, lookErr := exec.LookPath("lean")
	if lookErr != nil {
		t.Logf("lean binary not on PATH; skipping optional kernel check (generation_ns=%d)", oneRec.GenerationTimeNS+twoRec.GenerationTimeNS)
		return
	}
	kStart := time.Now()
	cmd := exec.Command(leanBin, "--stdin")
	cmd.Stdin = strings.NewReader(leanSrc)
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	if err := cmd.Run(); err != nil {
		t.Fatalf("lean --stdin failed: %v\noutput:\n%s", err, out.String())
	}
	t.Logf("generation_ns=%d kernel_ms=%d", oneRec.GenerationTimeNS+twoRec.GenerationTimeNS, time.Since(kStart).Milliseconds())
}

func TestNormPairRejectionCriteria(t *testing.T) {
	t.Parallel()
	scratchM := new(big.Int)
	scratchRem := new(big.Int)
	scratchP := new(big.Int)

	// Explicit issue #1662 controls: M=11 rejects; 726=11^2+5*11^2 and 21=4^2+5*1^2 pass.
	cases := []struct {
		name   string
		m      uint64
		d      uint64
		remX   uint64
		reject bool
	}{
		{name: "M_11_odd_inert", m: 11, d: 1, remX: 1, reject: true},
		{name: "M_726_even_inert_11sq", m: 726, d: 1, remX: 1, reject: false},
		{name: "M_21_represented", m: 21, d: 1, remX: 1, reject: false},
		{name: "d0_remX_mod5_eq_2", m: 21, d: 0, remX: 7, reject: true},
		{name: "d0_remX_mod5_eq_3", m: 21, d: 0, remX: 8, reject: true},
		{name: "d0_remX_mod5_eq_1_passes", m: 21, d: 0, remX: 6, reject: false},
		{name: "d_pos_remX_mod5_eq_2_passes", m: 21, d: 2, remX: 7, reject: false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := canRejectNormPairUint64(tc.m, tc.d, tc.remX); got != tc.reject {
				t.Fatalf("canRejectNormPairUint64(%d, %d, %d) = %v, want %v", tc.m, tc.d, tc.remX, got, tc.reject)
			}
			bigM := new(big.Int).SetUint64(tc.m)
			origStr := bigM.String()
			if got := canRejectNormPairBig(bigM, tc.d, tc.remX, scratchM, scratchRem, scratchP); got != tc.reject {
				t.Fatalf("canRejectNormPairBig(%d, %d, %d) = %v, want %v", tc.m, tc.d, tc.remX, got, tc.reject)
			}
			if bigM.String() != origStr {
				t.Fatalf("canRejectNormPairBig mutated bigM: got %s, want %s", bigM.String(), origStr)
			}
		})
	}

	// Verify all 8 inert primes: odd powers reject, even powers pass.
	for _, p := range inertPrimesNeg5 {
		if !hasOddInertNormValuationUint64(p) || !hasOddInertNormValuationUint64(p*p*p) {
			t.Fatalf("expected odd powers of inert prime %d to reject", p)
		}
		if hasOddInertNormValuationUint64(p * p) {
			t.Fatalf("expected p^2 for inert prime %d to pass", p)
		}
		bigP2 := new(big.Int).SetUint64(p * p)
		if hasOddInertNormValuationBig(bigP2, scratchM, scratchRem, scratchP) {
			t.Fatalf("expected big p^2 for inert prime %d to pass", p)
		}
		if bigP2.Uint64() != p*p {
			t.Fatalf("hasOddInertNormValuationBig mutated bigM for p=%d", p)
		}
	}

	// Verify multi-word bigM > MaxUint64 cases (odd rejects, even passes, bigM never mutated).
	baseOver64 := new(big.Int).Lsh(big.NewInt(1), 64)
	baseOver64.Add(baseOver64, big.NewInt(1)) // 2^64 + 1 (not divisible by any inertPrimesNeg5)
	// Confirm baseOver64 itself has no inert divisor from inertPrimesNeg5, then test *11 and *121.
	for _, p := range inertPrimesNeg5 {
		if new(big.Int).Rem(baseOver64, new(big.Int).SetUint64(p)).Sign() == 0 {
			baseOver64.Add(baseOver64, big.NewInt(2))
		}
	}
	oddBigM := new(big.Int).Mul(baseOver64, big.NewInt(11))
	oddOrig := oddBigM.String()
	if !canRejectNormPairBig(oddBigM, 7, 1, scratchM, scratchRem, scratchP) {
		t.Fatalf("expected bigM=%s (>MaxUint64, v_11=1) to reject", oddOrig)
	}
	if oddBigM.String() != oddOrig {
		t.Fatalf("canRejectNormPairBig mutated oddBigM")
	}
	evenBigM := new(big.Int).Mul(baseOver64, big.NewInt(121))
	evenOrig := evenBigM.String()
	if canRejectNormPairBig(evenBigM, 7, 1, scratchM, scratchRem, scratchP) {
		t.Fatalf("expected bigM=%s (>MaxUint64, v_11=2) to pass", evenOrig)
	}
	if evenBigM.String() != evenOrig {
		t.Fatalf("canRejectNormPairBig mutated evenBigM")
	}
}

func TestFactorPairSkipReceiptCompatibility(t *testing.T) {
	t.Parallel()
	const n uint64 = 10730903

	// First pair (r=1, d=7, M=53654461) rejects with W=3275.
	for _, capSteps := range []int64{1000, 3275} {
		rec := mustSearchFactorPair(t, n, FactorPairSearchOptions{MaxSteps: capSteps})
		if rec.Outcome != OutcomeResourceLimit || rec.Coverage.StepsUsed != capSteps || len(rec.Witnesses) != 0 {
			t.Fatalf("MaxSteps=%d: got outcome=%s steps=%d witnesses=%d, want resource_limit/%d/0",
				capSteps, rec.Outcome, rec.Coverage.StepsUsed, len(rec.Witnesses), capSteps)
		}
		if err := VerifyFactorPairReceipt(rec); err != nil {
			t.Fatalf("MaxSteps=%d: VerifyFactorPairReceipt failed: %v", capSteps, err)
		}
	}

	// Hardcoded pre-#1662 resource-limit receipt literal must replay-verify unchanged.
	oldLimRec := FactorPairReceipt{
		N:       n,
		Outcome: OutcomeResourceLimit,
		Coverage: FactorPairCoverage{
			MaxX:        3275,
			FullDomain:  false,
			TargetCount: 1,
			MaxSteps:    190077,
			StepsUsed:   190077,
		},
	}
	if err := VerifyFactorPairReceipt(oldLimRec); err != nil {
		t.Fatalf("hardcoded pre-#1662 resource_limit receipt failed replay: %v", err)
	}

	// First actual witness occurs on attempted step 190077: (49, 2559, 1255, 1614).
	stopBefore := mustSearchFactorPair(t, n, FactorPairSearchOptions{TargetCount: 1, MaxSteps: 190077})
	if stopBefore.Outcome != OutcomeResourceLimit || stopBefore.Coverage.StepsUsed != 190077 || len(stopBefore.Witnesses) != 0 {
		t.Fatalf("MaxSteps=190077: got outcome=%s steps=%d witnesses=%d, want resource_limit/190077/0",
			stopBefore.Outcome, stopBefore.Coverage.StepsUsed, len(stopBefore.Witnesses))
	}
	if err := VerifyFactorPairReceipt(stopBefore); err != nil {
		t.Fatalf("MaxSteps=190077: VerifyFactorPairReceipt failed: %v", err)
	}

	hitFirst := mustSearchFactorPair(t, n, FactorPairSearchOptions{TargetCount: 1, MaxSteps: 190078})
	if hitFirst.Outcome != OutcomePaletteHit || hitFirst.Coverage.StepsUsed != 190077 || len(hitFirst.Witnesses) != 1 {
		t.Fatalf("MaxSteps=190078: got outcome=%s steps=%d witnesses=%d, want palette_hit/190077/1",
			hitFirst.Outcome, hitFirst.Coverage.StepsUsed, len(hitFirst.Witnesses))
	}
	w := hitFirst.Witnesses[0]
	if w.X != 49 || w.Y != 2559 || w.Z != 1255 || w.W != 1614 {
		t.Fatalf("MaxSteps=190078: got witness (%d,%d,%d,%d), want (49,2559,1255,1614)", w.X, w.Y, w.Z, w.W)
	}
	if err := VerifyFactorPairReceipt(hitFirst); err != nil {
		t.Fatalf("MaxSteps=190078: VerifyFactorPairReceipt failed: %v", err)
	}

	// Exhaustive fixture preserves exact virtual step count (1,448,205) and all 49 witnesses.
	full := mustSearchFactorPair(t, n, FactorPairSearchOptions{})
	if full.Outcome != OutcomeFullDomainExhausted || full.Coverage.StepsUsed != 1448205 || len(full.Witnesses) != 49 {
		t.Fatalf("full 10730903: got outcome=%s steps=%d witnesses=%d, want full_domain_exhausted/1448205/49",
			full.Outcome, full.Coverage.StepsUsed, len(full.Witnesses))
	}
	if err := VerifyFactorPairReceipt(full); err != nil {
		t.Fatalf("full 10730903: VerifyFactorPairReceipt failed: %v", err)
	}

	// Bounded slice MaxX=81 stays distinct and replay-verifiable.
	sliceRec := mustSearchFactorPair(t, n, FactorPairSearchOptions{MaxX: 81})
	if sliceRec.Outcome != OutcomeBoundedSliceExhausted {
		t.Fatalf("MaxX=81: got outcome=%s, want bounded_slice_exhausted", sliceRec.Outcome)
	}
	if err := VerifyFactorPairReceipt(sliceRec); err != nil {
		t.Fatalf("MaxX=81: VerifyFactorPairReceipt failed: %v", err)
	}

	// big.Int rejected-pair skip path: n = 4000000008000000127 ≡ 7 (mod 8) skips x=0,
	// and at r=1, d=7 has M = 5*(n-1)-49 > MaxUint64 with 11 | M and 121 ∤ M.
	const bigSkipN uint64 = 4_000_000_008_000_000_127
	bigSkipRec := mustSearchFactorPair(t, bigSkipN, FactorPairSearchOptions{MaxX: 1, MaxSteps: 1000})
	if bigSkipRec.Outcome != OutcomeResourceLimit || bigSkipRec.Coverage.StepsUsed != 1000 || len(bigSkipRec.Witnesses) != 0 {
		t.Fatalf("bigSkipN: got outcome=%s steps=%d witnesses=%d, want resource_limit/1000/0",
			bigSkipRec.Outcome, bigSkipRec.Coverage.StepsUsed, len(bigSkipRec.Witnesses))
	}
	if err := VerifyFactorPairReceipt(bigSkipRec); err != nil {
		t.Fatalf("bigSkipN: VerifyFactorPairReceipt failed: %v", err)
	}
}

func BenchmarkSearchSquarePlusSquareFactorPair(b *testing.B) {
	// 4000000008000000087 ≡ 7 (mod 8), skips x=0, and hits (1,9,1,2000000002) on step 1 with bigM > MaxUint64.
	const bigN uint64 = 4_000_000_008_000_000_087
	cases := []struct {
		name          string
		n             uint64
		opts          FactorPairSearchOptions
		wantOutcome   FactorPairOutcome
		wantWitnesses int
	}{
		{
			name:          "Exhaustive10730903",
			n:             10730903,
			opts:          FactorPairSearchOptions{},
			wantOutcome:   OutcomeFullDomainExhausted,
			wantWitnesses: 49,
		},
		{
			name:          "LowCap3275",
			n:             10730903,
			opts:          FactorPairSearchOptions{MaxSteps: 3275},
			wantOutcome:   OutcomeResourceLimit,
			wantWitnesses: 0,
		},
		{
			name:          "EarlyHit190078",
			n:             10730903,
			opts:          FactorPairSearchOptions{TargetCount: 1, MaxSteps: 190078},
			wantOutcome:   OutcomePaletteHit,
			wantWitnesses: 1,
		},
		{
			name:          "BigIntFirstHit",
			n:             bigN,
			opts:          FactorPairSearchOptions{MaxX: 1, TargetCount: 1, MaxSteps: 64},
			wantOutcome:   OutcomePaletteHit,
			wantWitnesses: 1,
		},
	}
	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				rec, err := SearchSquarePlusSquareFactorPair(tc.n, tc.opts)
				if err != nil {
					b.Fatalf("SearchSquarePlusSquareFactorPair(%d) failed: %v", tc.n, err)
				}
				if rec.Outcome != tc.wantOutcome || len(rec.Witnesses) != tc.wantWitnesses {
					b.Fatalf("got outcome=%s witnesses=%d, want %s/%d",
						rec.Outcome, len(rec.Witnesses), tc.wantOutcome, tc.wantWitnesses)
				}
			}
		})
	}
}
