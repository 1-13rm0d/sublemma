package main

import "testing"

func TestRestriction(t *testing.T) {
	// s ≡ 1 (mod r) forces m ≡ 1 (mod r).
	got := Restriction(5, 11)
	if !got.OK || got.Mod != 5 || got.Rem != 1 {
		t.Fatalf("Restriction(5, 11) = %+v, want {Mod:5 Rem:1 OK:true}", got)
	}

	// s = 2, r = 5: ord_5(2) = 4, 2^4 = 16 ≡ 1 + 3*5 (mod 25), w = 3,
	// rhs = 1, s*w = 6 ≡ 1 (mod 5), t = 1, so m ≡ 1 + 4*1 = 5 (mod 20).
	got = Restriction(5, 2)
	if !got.OK || got.Mod != 20 || got.Rem != 5 {
		t.Fatalf("Restriction(5, 2) = %+v, want {Mod:20 Rem:5 OK:true}", got)
	}

	// Check L_5(2) = 31 ≡ 1 + 5 (mod 25).
	if (31 % 25) != 6 {
		t.Fatalf("expected 31 ≡ 6 (mod 25)")
	}

	// s divisible by r has no solution.
	got = Restriction(5, 10)
	if got.OK {
		t.Fatalf("Restriction(5, 10) unexpectedly OK: %+v", got)
	}
}

func TestConfigValidation(t *testing.T) {
	cases := []struct {
		name string
		cfg  Config
	}{
		{"mod<3", Config{Mod: 1, MaxR: 100, MaxB: 10, Workers: 1}},
		{"evenMod", Config{Mod: 4, MaxR: 100, MaxB: 10, Workers: 1}},
		{"maxR<3", Config{Mod: 5, MaxR: 2, MaxB: 10, Workers: 1}},
		{"maxB<2", Config{Mod: 5, MaxR: 100, MaxB: 1, Workers: 1}},
		{"oddMaxB", Config{Mod: 5, MaxR: 100, MaxB: 35, Workers: 1}},
		{"negFallback", Config{Mod: 5, MaxR: 100, MaxB: 10, FallbackB: -2, Workers: 1}},
		{"oddFallback", Config{Mod: 5, MaxR: 100, MaxB: 10, FallbackB: 15, Workers: 1}},
		{"negMaxZ", Config{Mod: 5, MaxR: 100, MaxB: 10, MaxZ: -1, Workers: 1}},
		{"zeroWorkers", Config{Mod: 5, MaxR: 100, MaxB: 10, Workers: 0}},
		{"sieveOverflow", Config{Mod: 5, MaxR: 10_000_000, MaxB: 400, Workers: 1}},
		{"mulOverflow", Config{Mod: 5, MaxR: 1 << 30, MaxB: 1 << 30, Workers: 1}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, _, err := tc.cfg.Validate(); err == nil {
				t.Fatalf("expected error for %s, got nil", tc.name)
			}
		})
	}
}

func TestKnownMod5ExclusionAndDeterminism(t *testing.T) {
	rep1, err := Run(Config{Mod: 5, MaxR: 1500, MaxB: 34, Workers: 1})
	if err != nil {
		t.Fatalf("Run(workers=1) error: %v", err)
	}
	if rep1.Primes != 58 || rep1.Pairs != 1653 || rep1.Survivors != 0 {
		t.Fatalf("unexpected report: %+v", rep1)
	}

	rep4, err := Run(Config{Mod: 5, MaxR: 1500, MaxB: 34, Workers: 4})
	if err != nil {
		t.Fatalf("Run(workers=4) error: %v", err)
	}
	if rep4.Primes != rep1.Primes || rep4.Pairs != rep1.Pairs || rep4.Survivors != rep1.Survivors {
		t.Fatalf("worker mismatch: %+v vs %+v", rep1, rep4)
	}
}

func TestHardPairEliminatedByFallback(t *testing.T) {
	// (61, 18911) is eliminated at auxiliary prime z = 240*18911 + 1 = 4,538,641.
	lim := 240*18911 + 1
	isComp := Sieve(lim)
	first := Restriction(61, 18911)
	second := Restriction(18911, 61)
	if !first.OK || !second.OK {
		t.Fatalf("expected both restrictions OK: %+v %+v", first, second)
	}
	ws := &workerScratch{}
	if isComp[lim] {
		t.Fatalf("expected z=%d to be prime", lim)
	}
	if !pairEliminatedByZ(61, 18911, second, first, uint64(lim), 5, 0, ws) {
		t.Fatalf("expected pair (61, 18911) to be eliminated by z=%d", lim)
	}
}

func TestNegativeControlNotEliminated(t *testing.T) {
	// L_5(2) = L_3(5) = 31. Use auxiliary prime z = 17 (z - 1 = 16), which is coprime
	// to both lengths 5 and 3 and gives L_5(2) ≡ L_3(5) ≡ 14 (mod 17).
	first := Restriction(5, 2)
	second := Restriction(2, 5)
	if !first.OK || !second.OK {
		t.Fatalf("expected both restrictions OK: %+v %+v", first, second)
	}
	ws := &workerScratch{}
	if pairEliminatedByZ(5, 2, second, first, 17, 1, 0, ws) {
		t.Fatalf("negative control (5, 2) should not be eliminated at z=17 with lenMod=1")
	}
}
