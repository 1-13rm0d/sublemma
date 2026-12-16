package main

import (
	"crypto/sha256"
	"encoding/hex"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func TestCompositeCoverA085427AndControls(t *testing.T) {
	// 1. Full A085427 cover: n=624, k in [1, 1871], seed=1000#, base=3.
	a085427Spec := `{
  "mode": "composite_cover",
  "theorem_name": "a085427_cover_624",
  "exponent": 624,
  "k_min": 1,
  "k_max": 1871,
  "seed_primorial_cap": 1000,
  "fermat_base": 3,
  "chunk_size": 72
}`
	spec, err := ParseSpec([]byte(a085427Spec))
	if err != nil {
		t.Fatalf("ParseSpec A085427 failed: %v", err)
	}
	h := sha256.Sum256([]byte(a085427Spec))
	res := Verify(spec, []byte(a085427Spec), hex.EncodeToString(h[:]))
	if !res.OK || res.CompositeCover == nil {
		t.Fatalf("expected A085427 cover to verify, got ok=%v reason=%q detail=%q", res.OK, res.Reason, res.Detail)
	}
	cc := res.CompositeCover
	if cc.TotalMultipliers != 1871 || cc.GCDCount != 1582 || cc.FermatCount != 289 || cc.UncoveredCount != 0 {
		t.Fatalf("unexpected A085427 breakdown: %+v (want total=1871 gcd=1582 fermat=289 uncovered=0)", cc)
	}
	if cc.NumBlocks != 26 || cc.ChunkSize != 72 {
		t.Fatalf("unexpected A085427 block layout: blocks=%d chunk=%d", cc.NumBlocks, cc.ChunkSize)
	}

	// 2. Controls:
	// - Prime 7 (k=1, n=3): gcd(1000#, 7)=7 (not < p) & Fermat passes -> inconclusive
	// - Prime 31 (k=1, n=5): gcd(1000#, 31)=31 & Fermat passes -> inconclusive
	// - Composite pseudoprime 91 = 7*13 (k=23, n=2): gcd(1000#, 91)=91 & base-3 Fermat passes -> inconclusive
	// - Composite 15 (k=1, n=4): gcd(1000#, 15)=15 (not < p), base-3 Fermat rejects -> verified via Fermat
	controls := []struct {
		name       string
		jsonSpec   string
		wantOK     bool
		wantReason string
		wantGCD    int
		wantFermat int
	}{
		{
			name:       "prime_7_inconclusive",
			jsonSpec:   `{"mode":"composite_cover","exponent":3,"k_min":1,"k_max":1,"seed_primorial_cap":1000,"fermat_base":3}`,
			wantOK:     false,
			wantReason: "inconclusive",
		},
		{
			name:       "prime_31_inconclusive",
			jsonSpec:   `{"mode":"composite_cover","exponent":5,"k_min":1,"k_max":1,"seed_primorial_cap":1000,"fermat_base":3}`,
			wantOK:     false,
			wantReason: "inconclusive",
		},
		{
			name:       "pseudoprime_91_inconclusive",
			jsonSpec:   `{"mode":"composite_cover","exponent":2,"k_min":23,"k_max":23,"seed_primorial_cap":1000,"fermat_base":3}`,
			wantOK:     false,
			wantReason: "inconclusive",
		},
		{
			name:       "trivial_candidate_p_eq_1",
			jsonSpec:   `{"mode":"composite_cover","exponent":1,"k_min":1,"k_max":1,"seed_primorial_cap":1000,"fermat_base":3}`,
			wantOK:     false,
			wantReason: "trivial_candidate",
		},
		{
			name:       "composite_15_fermat_verified",
			jsonSpec:   `{"mode":"composite_cover","exponent":4,"k_min":1,"k_max":1,"seed_primorial_cap":1000,"fermat_base":3}`,
			wantOK:     true,
			wantGCD:    0,
			wantFermat: 1,
		},
	}
	for _, tc := range controls {
		t.Run(tc.name, func(t *testing.T) {
			s, err := ParseSpec([]byte(tc.jsonSpec))
			if err != nil {
				t.Fatalf("ParseSpec failed: %v", err)
			}
			r := Verify(s, []byte(tc.jsonSpec), "deadbeef")
			if r.OK != tc.wantOK {
				t.Fatalf("got OK=%v (reason=%q detail=%q), want OK=%v", r.OK, r.Reason, r.Detail, tc.wantOK)
			}
			if !tc.wantOK {
				if r.Reason != tc.wantReason {
					t.Fatalf("got reason=%q, want %q", r.Reason, tc.wantReason)
				}
				if _, err := EmitLean(s, r); err == nil {
					t.Fatalf("expected EmitLean to refuse inconclusive cover")
				}
				return
			}
			if r.CompositeCover.GCDCount != tc.wantGCD || r.CompositeCover.FermatCount != tc.wantFermat {
				t.Fatalf("got gcd=%d fermat=%d, want gcd=%d fermat=%d",
					r.CompositeCover.GCDCount, r.CompositeCover.FermatCount, tc.wantGCD, tc.wantFermat)
			}
		})
	}
}

func TestCompositeCoverLeanCoreVerifyAndTamperControls(t *testing.T) {
	// Mixed GCD + Fermat cover with partial last block:
	// n=10, k in [2, 4], seed=11#=2310, base=3, chunk_size=2 (2 blocks, 1 padding cell):
	//   k=2: 2047 = 23*89 (Fermat)
	//   k=3: 3071 = 37*83 (Fermat)
	//   k=4: 4095 = 3^2*5*7*13 (GCD: gcd(2310, 4095) = 105, 1 < 105 < 4095)
	specJSON := `{
  "mode": "composite_cover",
  "theorem_name": "mixed_cover_10",
  "exponent": 10,
  "k_min": 2,
  "k_max": 4,
  "seed_primorial_cap": 11,
  "fermat_base": 3,
  "chunk_size": 2
}`
	spec, err := ParseSpec([]byte(specJSON))
	if err != nil {
		t.Fatalf("ParseSpec failed: %v", err)
	}
	res := Verify(spec, []byte(specJSON), "cafebabe")
	if !res.OK || res.CompositeCover == nil {
		t.Fatalf("Verify failed: %+v", res)
	}
	if res.CompositeCover.GCDCount != 1 || res.CompositeCover.FermatCount != 2 || res.CompositeCover.NumBlocks != 2 {
		t.Fatalf("expected mixed 1 GCD + 2 Fermat across 2 blocks, got %+v", res.CompositeCover)
	}
	leanSrc, err := EmitLean(spec, res)
	if err != nil {
		t.Fatalf("EmitLean failed: %v", err)
	}

	leancore.Verify(t, "mixed_cover_10.lean", leanSrc)

	// Negative tamper controls:
	// 1. Extending k_max to 5 (5119 is prime) must fail Lean kernel check.
	leancore.AssertTamperRejected(t, leanSrc, "if k ≤ 4 then ccReject k", "if k ≤ 5 then ccReject k")

	// 2. Truncating the block coverage bound in mixed_cover_10 must fail omega.
	leancore.AssertTamperRejected(t, leanSrc, "have hb : (k - 2) / 2 < 2 := by omega", "have hb : (k - 2) / 2 < 1 := by omega")

	// 3. Dropping the proper-factor guard (d < p) breaks soundness proof in _witness.
	leancore.AssertTamperRejected(t, leanSrc, "if 1 < d && d < p then true", "if 1 < d then true")
}

func TestCompositeCoverSpecValidation(t *testing.T) {
	badSpecs := []struct {
		name string
		spec string
	}{
		{"reserved_cc_prefix", `{"mode":"composite_cover","theorem_name":"ccFoo","exponent":4,"k_min":1,"k_max":1}`},
		{"both_seed_and_primorial", `{"mode":"composite_cover","exponent":4,"k_min":1,"k_max":1,"seed":"30","seed_primorial_cap":10}`},
		{"zero_exponent", `{"mode":"composite_cover","exponent":0,"k_min":1,"k_max":1}`},
		{"k_min_gt_k_max", `{"mode":"composite_cover","exponent":4,"k_min":5,"k_max":4}`},
		{"fermat_base_1", `{"mode":"composite_cover","exponent":4,"k_min":1,"k_max":1,"fermat_base":1}`},
		{"cross_mode_field", `{"mode":"composite_cover","exponent":4,"k_min":1,"k_max":1,"lo":2}`},
	}
	for _, tc := range badSpecs {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseSpec([]byte(tc.spec)); err == nil {
				t.Fatalf("expected ParseSpec error for %s", tc.name)
			}
		})
	}
}
