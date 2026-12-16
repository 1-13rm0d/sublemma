package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func TestCheapestWitnessSelectorPrefersSmoothAndFailsClosed(t *testing.T) {
	// 1) 64-bit fixture: 1000003 has (p-1)/2 = 500001 = 3*166667 (166667 is prime, 18 bits);
	//    1048577? No, 1000033 = 2^6 * 3 * 5209 + 1; even smoother: 1007617 = 2^12 * 3 * 41 * 2 + 1?
	//    Construct exact deterministic primes:
	//    hard64: 2*q + 1 where q = 500009 (prime) -> p = 1000019 (check primality) or find a safe prime.
	var hardPrime, smoothPrime *big.Int
	for q := int64(500003); q < 600000; q += 2 {
		qb := big.NewInt(q)
		if !qb.ProbablyPrime(32) {
			continue
		}
		pb := new(big.Int).Add(new(big.Int).Lsh(qb, 1), big.NewInt(1))
		if pb.ProbablyPrime(32) {
			hardPrime = pb
			break
		}
	}
	if hardPrime == nil {
		t.Fatal("failed to construct safe prime fixture")
	}
	// Smooth prime: k * 2^16 + 1 with small k (F = 2^16 > sqrt(p) -> 0 large factors!).
	basePow := new(big.Int).Lsh(big.NewInt(1), 16)
	for k := int64(2); k < 100; k += 2 {
		pb := new(big.Int).Add(new(big.Int).Mul(big.NewInt(k), basePow), big.NewInt(1))
		if pb.ProbablyPrime(32) {
			smoothPrime = pb
			break
		}
	}
	if smoothPrime == nil {
		t.Fatal("failed to construct smooth prime fixture")
	}

	// 2) ~68-digit (226-bit) fixture:
	//    hard68: recursively Pocklington-proved 68-digit prime (from chainTestLargeFixture, requires 2 large recursive factors)
	//    smooth68: k * 2^120 + 1 around 226 bits -> F = 2^120 > sqrt(p), 0 large factors (strictly cheaper!).
	hardChain := chainTestLargeFixture(t, 4)
	hard68 := new(big.Int).Set(hardChain.Certs[2].N)

	pow120 := new(big.Int).Lsh(big.NewInt(1), 120)
	kStart := new(big.Int).Lsh(big.NewInt(1), 105)
	var smooth68 *big.Int
	for off := int64(0); off < 10000; off += 2 {
		k := new(big.Int).Add(kStart, big.NewInt(off))
		cand := new(big.Int).Add(new(big.Int).Mul(k, pow120), big.NewInt(1))
		if cand.ProbablyPrime(32) {
			smooth68 = cand
			break
		}
	}
	if smooth68 == nil {
		t.Fatal("failed to construct 68-digit smooth prime fixture")
	}

	raw := fmt.Sprintf(`{
		"mode": "cheapest_witness",
		"theorem_name": "band_select",
		"candidate_limit": 8,
		"primorial_bound": 500,
		"pollard_iters": 512,
		"candidate_groups": [
			{"label": "small64", "candidates": ["1000000", %q, %q]},
			{"label": "large68", "candidates": ["10000000000000000000000000000000000000000000000000000000000000000000", %q, %q]}
		]
	}`, hardPrime.String(), smoothPrime.String(), hard68.String(), smooth68.String())

	spec, err := ParseSpec([]byte(raw))
	if err != nil {
		t.Fatalf("ParseSpec failed: %v", err)
	}
	res := Verify(spec, []byte(raw), "deadbeef")
	if !res.OK {
		t.Fatalf("Verify failed: %+v", res)
	}
	if len(res.SelectedWitnesses) != 2 {
		t.Fatalf("got %d rows, want 2", len(res.SelectedWitnesses))
	}

	r0 := res.SelectedWitnesses[0]
	if r0.FirstPrime != hardPrime.String() {
		t.Fatalf("row 0 first_prime = %s, want %s", r0.FirstPrime, hardPrime.String())
	}
	if r0.SelectedPrime != smoothPrime.String() {
		t.Fatalf("row 0 selected_prime = %s, want %s", r0.SelectedPrime, smoothPrime.String())
	}
	if r0.SelectedCost >= r0.FirstPrimeCost {
		t.Fatalf("expected row 0 selected_cost (%d) < first_prime_cost (%d)", r0.SelectedCost, r0.FirstPrimeCost)
	}
	if !r0.PocklingtonReady || r0.LargeFactorCount != 0 || r0.PocklingtonBase < 2 {
		t.Fatalf("expected row 0 smooth prime to be Pocklington-verified with 0 large factors, got %+v", r0)
	}

	r1 := res.SelectedWitnesses[1]
	if r1.SelectedPrime != smooth68.String() {
		t.Fatalf("row 1 selected_prime = %s, want %s", r1.SelectedPrime, smooth68.String())
	}
	if !r1.PocklingtonReady || r1.PocklingtonBase < 2 {
		t.Fatalf("expected row 1 smooth68 to be Pocklington-verified, got %+v", r1)
	}

	// Unproved > 2^64 probable prime (whose p-1 = 2*q1*q2 cannot be factored within budget)
	// must NOT be treated as proven prime or PocklingtonReady, and must fail closed if alone.
	nextPrime := func(start *big.Int) *big.Int {
		v := new(big.Int).Set(start)
		if v.Bit(0) == 0 {
			v.Add(v, big.NewInt(1))
		}
		for !v.ProbablyPrime(32) {
			v.Add(v, big.NewInt(2))
		}
		return v
	}
	q1 := nextPrime(new(big.Int).Lsh(big.NewInt(1), 112))
	q2 := nextPrime(new(big.Int).Add(q1, big.NewInt(2)))
	var unproved68 *big.Int
	for step := 0; step < 500; step++ {
		cand := new(big.Int).Mul(q1, q2)
		cand.Lsh(cand, 1)
		cand.Add(cand, big.NewInt(1))
		if cand.ProbablyPrime(32) {
			unproved68 = cand
			break
		}
		q2 = nextPrime(new(big.Int).Add(q2, big.NewInt(2)))
	}
	if unproved68 == nil {
		t.Fatal("failed to construct 68-digit unproved probable prime fixture")
	}
	scUnproved := ScorePrimeWitness(unproved68, WitnessScoreConfig{PrimorialBound: 100, PollardIters: 64})
	if scUnproved.ProvenPrime || scUnproved.PocklingtonReady {
		t.Fatalf("unproved >2^64 probable prime must not be marked ProvenPrime or PocklingtonReady: %+v", scUnproved)
	}
	unprovedRaw := fmt.Sprintf(`{
		"mode": "cheapest_witness",
		"primorial_bound": 100,
		"pollard_iters": 64,
		"candidate_groups": [{"label": "unproved_only", "candidates": [%q]}]
	}`, unproved68.String())
	unprovedSpec, err := ParseSpec([]byte(unprovedRaw))
	if err != nil {
		t.Fatalf("ParseSpec(unproved) failed: %v", err)
	}
	if ur := Verify(unprovedSpec, []byte(unprovedRaw), "deadbeef"); ur.OK || ur.Reason != "no_prime_candidate" {
		t.Fatalf("expected fail-closed no_prime_candidate for unproved >2^64 probable prime, got %+v", ur)
	}

	// Fail closed if no candidate in a group is prime.
	noPrimeRaw := `{
		"mode": "cheapest_witness",
		"candidate_groups": [
			{"label": "all_composite", "candidates": ["4", "9", "15", "21", "1000000"]}
		]
	}`
	noPrimeSpec, err := ParseSpec([]byte(noPrimeRaw))
	if err != nil {
		t.Fatalf("ParseSpec(noPrime) failed: %v", err)
	}
	noPrimeRes := Verify(noPrimeSpec, []byte(noPrimeRaw), "deadbeef")
	if noPrimeRes.OK || noPrimeRes.Reason != "no_prime_candidate" {
		t.Fatalf("expected fail-closed no_prime_candidate, got %+v", noPrimeRes)
	}

	// CLI rejects -emit in cheapest_witness mode.
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-emit", "/tmp/unused.lean"}, strings.NewReader(raw), &stdout, &stderr)
	if code != exitUsage {
		t.Fatalf("expected exitUsage for -emit in cheapest_witness mode, got %d (stderr: %s)", code, stderr.String())
	}
}

func TestIntervalWitnessesCheapestSelectMode(t *testing.T) {
	// Interval (1000000, 1002000) contains safe/hard primes as well as smoother primes.
	firstRaw := `{
		"mode": "interval_witnesses",
		"k": 1,
		"intervals": [{"lo": 1000000, "hi": 1002000}]
	}`
	cheapestRaw := `{
		"mode": "interval_witnesses",
		"k": 1,
		"select_mode": "cheapest",
		"candidate_limit": 32,
		"intervals": [{"lo": 1000000, "hi": 1002000}]
	}`
	specFirst, err := ParseSpec([]byte(firstRaw))
	if err != nil {
		t.Fatalf("ParseSpec(first): %v", err)
	}
	specCheap, err := ParseSpec([]byte(cheapestRaw))
	if err != nil {
		t.Fatalf("ParseSpec(cheapest): %v", err)
	}
	resFirst := Verify(specFirst, []byte(firstRaw), "sha1")
	resCheap := Verify(specCheap, []byte(cheapestRaw), "sha2")
	if !resFirst.OK || !resCheap.OK {
		t.Fatalf("verify failed: first=%+v cheap=%+v", resFirst, resCheap)
	}
	pFirst := resFirst.IntervalRows[0].Witnesses[0]
	pCheap := resCheap.IntervalRows[0].Witnesses[0]
	scFirst := ScorePrimeWitness(new(big.Int).SetUint64(pFirst), defaultWitnessScoreConfig())
	scCheap := ScorePrimeWitness(new(big.Int).SetUint64(pCheap), defaultWitnessScoreConfig())
	if scCheap.Cost > scFirst.Cost {
		t.Fatalf("cheapest cost (%d for %d) > first cost (%d for %d)", scCheap.Cost, pCheap, scFirst.Cost, pFirst)
	}

	// Reject select_mode=cheapest with claimed_rows.
	badRaw := `{
		"mode": "interval_witnesses",
		"k": 1,
		"select_mode": "cheapest",
		"intervals": [{"lo": 10, "hi": 30}],
		"claimed_rows": [[11]]
	}`
	if _, err := ParseSpec([]byte(badRaw)); err == nil {
		t.Fatal("expected error combining select_mode=cheapest with claimed_rows")
	}
}

func TestPockChainCompactLeanCoreAndLimits(t *testing.T) {
	fixtures := []struct {
		name    string
		build   func(*testing.T, int) *PockChainSpec
		targets int
	}{
		{"large", chainTestLargeFixture, 1},
		{"dag", chainTestDAGFixture, 2},
		{"stack", func(t *testing.T, _ int) *PockChainSpec { return chainTestStackFixture(t) }, 2},
	}

	for _, fixture := range fixtures {
		fixture := fixture
		for _, w := range []int{4, 5} {
			w := w
			t.Run(fmt.Sprintf("%s_w%d", fixture.name, w), func(t *testing.T) {
				stdChain := fixture.build(t, w)
				stdChain.WindowBits = w
				stdChain.Compact = false
				stdSpec := &Spec{Mode: "pocklington_chain", TheoremName: "chainCertificate", PockChain: stdChain}
				stdRes := verifyPockChain(stdChain, Result{TheoremName: stdSpec.TheoremName})
				if !stdRes.OK {
					t.Fatalf("standard chain verify failed: %+v", stdRes)
				}
				stdSrc := emitPockChainLean(stdSpec, stdRes)

				cmpChain := chainTestClone(stdChain)
				cmpChain.Compact = true
				cmpSpec := &Spec{Mode: "pocklington_chain", TheoremName: "chainCertificate", PockChain: cmpChain}
				cmpRes := verifyPockChain(cmpChain, Result{TheoremName: cmpSpec.TheoremName})
				if !cmpRes.OK || !cmpRes.Compact || cmpRes.TargetCount != fixture.targets {
					t.Fatalf("compact chain verify failed: %+v", cmpRes)
				}
				cmpSrc := emitPockChainLean(cmpSpec, cmpRes)

				if !strings.Contains(cmpSrc, "noncomputable def certChain") {
					t.Fatal("compact Lean output missing noncomputable def certChain")
				}
				if strings.Contains(cmpSrc, "\"") {
					t.Fatal("compact Lean output must be double-quote-free")
				}

				// Compare certChain data rows: compact must be strictly smaller than standard.
				extractTable := func(src string) string {
					idx := strings.Index(src, "def certChain")
					if idx < 0 {
						t.Fatal("def certChain not found")
					}
					nl := strings.Index(src[idx:], "\n")
					if nl < 0 {
						t.Fatal("certChain header newline not found")
					}
					bodyStart := idx + nl + 1
					end := strings.Index(src[bodyStart:], "\n]\n")
					if end < 0 {
						t.Fatal("certChain end not found")
					}
					return src[bodyStart : bodyStart+end]
				}
				stdTable := extractTable(stdSrc)
				cmpTable := extractTable(cmpSrc)
				if len(cmpTable) >= len(stdTable) {
					t.Fatalf("expected compact certChain rows (%d B) < standard certChain rows (%d B)", len(cmpTable), len(stdTable))
				}
				if fixture.name == "large" {
					// On 68-digit chains, eliminating duplicate big-prime literals + hex saves >= 25% of data-row bytes.
					saving := float64(len(stdTable)-len(cmpTable)) / float64(len(stdTable))
					if saving < 0.25 {
						t.Fatalf("expected >= 25%% data-row savings on 68-digit chain, got %.1f%% (%d -> %d)", saving*100, len(stdTable), len(cmpTable))
					}
					// Verify no large prime literal is duplicated inside certChain.
					for _, c := range cmpChain.Certs {
						if c.StackUses > 0 {
							lit := formatCompactNat(c.N)
							if count := strings.Count(cmpTable, lit); count != 1 {
								t.Fatalf("expected large prime %s once in compact certChain, found %d times", lit, count)
							}
						}
					}
				}

				checkCoreSource(t, cmpSrc)

				// Compile and verify axioms with real Lean 4 core.
				leancore.Verify(t, "ChainCompact.lean", cmpSrc)
			})
		}
	}
}

func TestPockChainCompactNegativeControls(t *testing.T) {
	chain := chainTestLargeFixture(t, 4)
	chain.Compact = true
	spec := &Spec{Mode: "pocklington_chain", TheoremName: "chainCertificate", PockChain: chain}
	res := verifyPockChain(chain, Result{TheoremName: spec.TheoremName})
	if !res.OK {
		t.Fatalf("valid compact chain rejected: %+v", res)
	}
	validSrc := emitPockChainLean(spec, res)

	targetN := formatCompactNat(chain.Certs[2].N)
	targetA := formatCompactNat(chain.Certs[2].Base)
	oldEntry := fmt.Sprintf("(%s, (%s, (0, [(0, 1)])))", targetN, targetA)

	// 1) Mutated factor exponent (0, 1) -> (0, 2) must fail Lean kernel.
	badExpEntry := fmt.Sprintf("(%s, (%s, (0, [(0, 2)])))", targetN, targetA)
	leancore.AssertTamperRejected(t, validSrc, oldEntry, badExpEntry)

	// 2) Mutated target N -> N + 2 must fail Lean kernel.
	badN := formatCompactNat(new(big.Int).Add(chain.Certs[2].N, big.NewInt(2)))
	leancore.AssertTamperRejected(t, validSrc, targetN, badN)

	// 3) Mutated generator base -> 1 (invalid base < 2) must fail Lean kernel.
	badBaseEntry := fmt.Sprintf("(%s, (1, (0, [(0, 1)])))", targetN)
	leancore.AssertTamperRejected(t, validSrc, oldEntry, badBaseEntry)

	// 4) Go verifier rejects mutated witness/generator/factor in compact mode identically to standard mode.
	badChain := chainTestClone(chain)
	badChain.Certs[2].N.Add(badChain.Certs[2].N, big.NewInt(2))
	if r := verifyPockChain(badChain, Result{}); r.OK {
		t.Fatal("Go verifier unexpectedly accepted mutated target N in compact chain")
	}
}

func TestPockChainSizeEstimatorWithin5Percent(t *testing.T) {
	fixtures := []struct {
		name  string
		build func(*testing.T, int) *PockChainSpec
	}{
		{"large", chainTestLargeFixture},
		{"dag", chainTestDAGFixture},
		{"stack", func(t *testing.T, _ int) *PockChainSpec { return chainTestStackFixture(t) }},
	}

	for _, fixture := range fixtures {
		for _, w := range []int{4, 5} {
			for _, compact := range []bool{false, true} {
				chain := fixture.build(t, w)
				chain.WindowBits = w
				chain.Compact = compact
				spec := &Spec{Mode: "pocklington_chain", TheoremName: "chainCertificate", PockChain: chain}
				res := verifyPockChain(chain, Result{TheoremName: spec.TheoremName})
				if !res.OK {
					t.Fatalf("%s w=%d compact=%t: verify failed: %+v", fixture.name, w, compact, res)
				}
				src := emitPockChainLean(spec, res)
				actual := len(src)
				est := res.EstimatedLeanBytes
				relErr := math.Abs(float64(est-actual)) / float64(actual)
				if relErr > 0.05 {
					t.Fatalf("%s w=%d compact=%t: estimated %d B vs actual %d B (rel err %.2f%% > 5%%)",
						fixture.name, w, compact, est, actual, relErr*100)
				}
				if res.BytesPerTarget <= 0 || res.MaxTargetsPer512KiB <= 0 {
					t.Fatalf("%s w=%d compact=%t: expected positive bytes_per_target (%d) and max_targets_per_512kib (%d)",
						fixture.name, w, compact, res.BytesPerTarget, res.MaxTargetsPer512KiB)
				}
			}
		}
	}

	// Verify JSON round-trip includes compact + estimator fields.
	chain := chainTestDAGFixture(t, 4)
	rawBytes, err := json.Marshal(map[string]any{
		"mode":         "pocklington_chain",
		"theorem_name": "dag_compact",
		"window_bits":  4,
		"bitmap_bound": 256,
		"compact":      true,
		"certs": []map[string]any{
			{"n": chain.Certs[0].N.String(), "base": chain.Certs[0].Base.String(), "stack_uses": 2, "factors": []map[string]any{{"q": "2", "exp": 8}}},
			{"n": chain.Certs[1].N.String(), "base": chain.Certs[1].Base.String(), "factors": []map[string]any{{"q": "257", "exp": 1}}},
			{"n": chain.Certs[2].N.String(), "base": chain.Certs[2].Base.String(), "factors": []map[string]any{{"q": "257", "exp": 1}}},
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json"}, bytes.NewReader(rawBytes), &stdout, &stderr)
	if code != exitOK {
		t.Fatalf("CLI failed with code %d: %s", code, stderr.String())
	}
	var outRes Result
	if err := json.Unmarshal(stdout.Bytes(), &outRes); err != nil {
		t.Fatalf("unmarshal CLI output: %v", err)
	}
	if !outRes.OK || !outRes.Compact || outRes.EstimatedLeanBytes <= 0 || outRes.MaxTargetsPer512KiB <= 0 {
		t.Fatalf("unexpected CLI JSON result: %+v", outRes)
	}
}

func TestCompactWitnessEdgeCasesAndParseNegatives(t *testing.T) {
	// 1) ScorePrimeWitness(nil, ...) and p < 2 must not panic and must return unfactored penalty.
	scNil := ScorePrimeWitness(nil, defaultWitnessScoreConfig())
	if scNil.PocklingtonReady || scNil.Cost <= 0 {
		t.Fatalf("unexpected nil score: %+v", scNil)
	}
	scOne := ScorePrimeWitness(big.NewInt(1), defaultWitnessScoreConfig())
	if scOne.PocklingtonReady || scOne.Cost <= 0 {
		t.Fatalf("unexpected p=1 score: %+v", scOne)
	}

	// 2) Multi-factor composite cofactor p-1 = 2 * q1 * q2 * q3 with q1,q2,q3 > primorial_bound:
	//    verifies pollardBrentSplit subtracts actual stepsUsed rather than exhausting remainingIters on split #1.
	q1 := big.NewInt(1009)
	q2 := big.NewInt(1013)
	q3 := big.NewInt(1019)
	base := new(big.Int).Mul(q1, q2)
	base.Mul(base, q3)
	var multiPrime *big.Int
	for k := int64(2); k < 200; k += 2 {
		cand := new(big.Int).Add(new(big.Int).Mul(big.NewInt(k), base), big.NewInt(1))
		if cand.ProbablyPrime(32) {
			multiPrime = cand
			break
		}
	}
	if multiPrime == nil {
		t.Fatal("failed to construct multi-factor prime fixture")
	}
	scMulti := ScorePrimeWitness(multiPrime, WitnessScoreConfig{PrimorialBound: 100, PollardIters: 4096})
	if !scMulti.PocklingtonReady || scMulti.LargeFactorCount < 2 || scMulti.PollardSteps <= 0 {
		t.Fatalf("expected multi-factor prime %s to split >= 2 factors with PollardSteps > 0 and reach PocklingtonReady, got %+v", multiPrime, scMulti)
	}
	costWithoutPollard := scMulti.LargeFactorCount*largeFactorPenalty + scMulti.LargeFactorBits*largeFactorBitWeight + scMulti.SmallFactorCount*smallFactorWeight + multiPrime.BitLen()
	if scMulti.Cost != costWithoutPollard+scMulti.PollardSteps {
		t.Fatalf("expected scMulti.Cost (%d) to include PollardSteps (%d) above base (%d)", scMulti.Cost, scMulti.PollardSteps, costWithoutPollard)
	}

	// 3) EstimatePockChainBytes with nil fields or huge BitmapBound must not panic or wrap.
	if tot, bpt, maxT := EstimatePockChainBytes(&PockChainSpec{
		BitmapBound: ^uint64(0),
		Certs:       []PockChainCert{{N: nil, Base: big.NewInt(2)}},
	}, "test"); tot != 0 || bpt != 0 || maxT != 0 {
		t.Fatalf("expected 0,0,0 for nil N, got %d,%d,%d", tot, bpt, maxT)
	}
	if tot, bpt, maxT := EstimatePockChainBytes(&PockChainSpec{
		BitmapBound: ^uint64(0),
		Certs:       []PockChainCert{{N: big.NewInt(5), Base: big.NewInt(2), Factors: []PockChainFactor{{Q: nil, Exp: 1}}}},
	}, "test"); tot != 0 || bpt != 0 || maxT != 0 {
		t.Fatalf("expected 0,0,0 for nil factor Q, got %d,%d,%d", tot, bpt, maxT)
	}

	// 4) ParseSpec negative controls for cheapest_witness and interval_witnesses.
	badSpecs := []string{
		`{"mode":"cheapest_witness","candidate_groups":[]}`,
		`{"mode":"cheapest_witness","pollard_iters":-1,"candidate_groups":[{"candidates":["5"]}]}`,
		`{"mode":"cheapest_witness","candidate_groups":[{"label":"bad\u0007label","candidates":["5"]}]}`,
		`{"mode":"interval_witnesses","k":1,"select_mode":"first","candidate_limit":8,"intervals":[{"lo":10,"hi":30}]}`,
	}
	for i, raw := range badSpecs {
		if _, err := ParseSpec([]byte(raw)); err == nil {
			t.Fatalf("badSpecs[%d] unexpectedly accepted: %s", i, raw)
		}
	}

	// 5) Aggregate Pollard budget cap: 300 candidates * 8192 pollard_iters = 2,457,600 > 2,000,000 must fail closed.
	cands := make([]string, 300)
	for i := range cands {
		cands[i] = `"5"`
	}
	overBudget := fmt.Sprintf(`{"mode":"cheapest_witness","pollard_iters":8192,"candidate_groups":[{"candidates":[%s]}]}`, strings.Join(cands, ","))
	if _, err := ParseSpec([]byte(overBudget)); err == nil {
		t.Fatal("expected ParseSpec to reject spec exceeding aggregate Pollard budget")
	}
}
