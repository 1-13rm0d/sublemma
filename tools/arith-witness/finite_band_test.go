package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestFiniteBandGoldenShapesAndLeanDraftScreen(t *testing.T) {
	t.Parallel()
	if _, err := os.Stat("../lean-draft-screen"); err != nil {
		t.Skip("lean-draft-screen not present in this repository")
	}

	dir := t.TempDir()
	screenBin := filepath.Join(dir, "lean-draft-screen")
	buildCmd := exec.Command("go", "build", "-o", screenBin, "../lean-draft-screen")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("build lean-draft-screen: %v\n%s", err, string(out))
	}

	cases := []struct {
		name           string
		spec           FiniteBandSpec
		wantChunks     int
		wantSubstrings []string
	}{
		{
			name: "palindrome_free_powers",
			spec: FiniteBandSpec{
				ID:              "oeis-a339676-band",
				Predicate:       "palindrome_free",
				Min:             12,
				Max:             20,
				ChunkSize:       5,
				OMAImport:       "Mathlib",
				TargetNamespace: "OMA",
				TargetName:      "solution",
				Exponents:       []uint64{2, 3},
			},
			wantChunks: 2,
			wantSubstrings: []string{
				"import Mathlib",
				"def IsDecimalPalindrome (n : Nat) : Prop :=",
				"def fbIsDecimalPal (n : Nat) : Bool :=",
				"def fbCheckPalFree (x : Nat) : Bool :=",
				"private theorem fb_chunk_0 : fbCheckRange 12 5 = true := by",
				"private theorem fb_chunk_1 : fbCheckRange 17 4 = true := by",
				"theorem OMA.solution : ∀ x : Nat, 12 ≤ x → x ≤ 20 → ∀ e ∈ ([2, 3] : List Nat), ¬ IsDecimalPalindrome (x ^ e) := by",
			},
		},
		{
			name: "witness_tuple_search",
			spec: FiniteBandSpec{
				ID:              "oeis-a337082-band",
				Predicate:       "witness_tuple",
				Min:             1,
				Max:             6,
				ChunkSize:       3,
				OMAImport:       "Mathlib",
				TargetNamespace: "OMA",
				TargetName:      "solution",
				Relation:        "sum_of_three_squares",
				SearchBound:     10,
			},
			wantChunks: 2,
			wantSubstrings: []string{
				"import Mathlib",
				"def fbRel (n : Nat) (t : Nat × Nat × Nat) : Bool :=",
				"private theorem fb_chunk_0 : fbCheckWitnessChunk 1 3 fbChunkTable_0 = true := by",
				"private theorem fb_chunk_1 : fbCheckWitnessChunk 4 3 fbChunkTable_1 = true := by",
				"exact fb_witness_chunk_mem fb_chunk_0",
				"theorem OMA.solution : ∀ n : Nat, 1 ≤ n → n ≤ 6 → ∃ t : Nat × Nat × Nat, fbRel n t = true := by",
			},
		},
		{
			name: "prime_in_interval_cube_plus_n",
			spec: FiniteBandSpec{
				ID:              "oeis-a216266-band",
				Predicate:       "prime_in_interval",
				Min:             3,
				Max:             5,
				ChunkSize:       2,
				OMAImport:       "Mathlib",
				TargetNamespace: "OMA",
				TargetName:      "solution",
				IntervalKind:    "cube_plus_n",
			},
			wantChunks: 2,
			wantSubstrings: []string{
				"import Mathlib",
				"def fbProdTree : Nat → Nat → Nat → Nat",
				"def fbInInterval (n p : Nat) : Bool := decide (n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n)",
				"decide (2 ≤ p ∧ ((p ≤ fbProdBound ∧ Nat.Prime p)",
				"private theorem fb_prodTree_dvd :",
				"private theorem fb_isPrimeCert_prime {p : Nat} (h : fbIsPrimeCert p = true) : Nat.Prime p := by",
				"private theorem fb_chunk_0 : fbCheckPrimeChunk 3 2 fbPrimeChunk_0 = true := by",
				"private theorem fb_chunk_1 : fbCheckPrimeChunk 5 1 fbPrimeChunk_1 = true := by",
				"exact fb_prime_chunk_mem fb_chunk_0",
				"theorem OMA.solution : ∀ n : Nat, 3 ≤ n → n ≤ 5 → ∃ p : Nat, fbInInterval n p = true ∧ Nat.Prime p := by",
			},
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			specPath := filepath.Join(dir, tc.name+".json")
			outPath1 := filepath.Join(dir, tc.name+"_1.lean")
			outPath2 := filepath.Join(dir, tc.name+"_2.lean")

			raw, err := json.Marshal(tc.spec)
			if err != nil {
				t.Fatalf("marshal spec: %v", err)
			}
			if err := os.WriteFile(specPath, raw, 0o600); err != nil {
				t.Fatalf("write spec: %v", err)
			}

			var out1, err1 bytes.Buffer
			if code := run([]string{"-finite-band", specPath, "-emit", outPath1}, strings.NewReader(""), &out1, &err1); code != 0 {
				t.Fatalf("run 1 failed code=%d stderr=%s stdout=%s", code, err1.String(), out1.String())
			}
			var out2, err2 bytes.Buffer
			if code := run([]string{"-finite-band", specPath, "-emit", outPath2}, strings.NewReader(""), &out2, &err2); code != 0 {
				t.Fatalf("run 2 failed code=%d stderr=%s stdout=%s", code, err2.String(), out2.String())
			}

			var res FiniteBandResult
			if err := json.Unmarshal(out1.Bytes(), &res); err != nil {
				t.Fatalf("unmarshal result: %v", err)
			}
			if res.Status != "proved" || res.ChunkCount != tc.wantChunks {
				t.Fatalf("unexpected result: %+v", res)
			}

			lean1, err := os.ReadFile(outPath1)
			if err != nil {
				t.Fatalf("read lean1: %v", err)
			}
			lean2, err := os.ReadFile(outPath2)
			if err != nil {
				t.Fatalf("read lean2: %v", err)
			}
			if !bytes.Equal(lean1, lean2) {
				t.Fatalf("emitted Lean is not byte-stable across runs")
			}
			if bytes.ContainsRune(lean1, '"') {
				t.Fatalf("emitted Lean must not contain double-quote characters")
			}
			if strings.Contains(string(lean1), "interval_cases") {
				t.Fatalf("emitted Lean should use O(1) List.range chunk lemmas without interval_cases")
			}
			for _, sub := range tc.wantSubstrings {
				if !strings.Contains(string(lean1), sub) {
					t.Fatalf("emitted Lean missing %q:\n%s", sub, string(lean1))
				}
			}

			// Verify -format markdown renders Markdown rather than JSON.
			var mdOut, mdErr bytes.Buffer
			if code := run([]string{"-finite-band", specPath, "-format", "markdown"}, strings.NewReader(""), &mdOut, &mdErr); code != 0 {
				t.Fatalf("markdown run failed code=%d stderr=%s", code, mdErr.String())
			}
			if !strings.HasPrefix(mdOut.String(), "# arith-witness finite-band:") {
				t.Fatalf("expected markdown heading, got:\n%s", mdOut.String())
			}

			screenCmd := exec.Command(screenBin, "-oma", "-strict", "-require-decl", outPath1)
			if sout, err := screenCmd.CombinedOutput(); err != nil {
				t.Fatalf("lean-draft-screen -oma -strict -require-decl failed: %v\n%s", err, string(sout))
			}
		})
	}
}

func TestFiniteBandNegativeControlsAndEdgeCases(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()

	// 1. Injected palindrome point (x = 11, e = 1) yields refutation and NO emitted proof.
	palSpec := FiniteBandSpec{
		ID:        "pal-refute",
		Predicate: "palindrome_free",
		Min:       10,
		Max:       12,
		Exponents: []uint64{1},
	}
	palSpecPath := filepath.Join(dir, "pal.json")
	palOutPath := filepath.Join(dir, "pal.lean")
	rawPal, _ := json.Marshal(palSpec)
	if err := os.WriteFile(palSpecPath, rawPal, 0o600); err != nil {
		t.Fatal(err)
	}
	var outBuf, errBuf bytes.Buffer
	code := run([]string{"-finite-band", palSpecPath, "-emit", palOutPath}, strings.NewReader(""), &outBuf, &errBuf)
	if code != 1 {
		t.Fatalf("expected exit 1 on palindrome counterexample, got %d (stderr=%s)", code, errBuf.String())
	}
	var resPal FiniteBandResult
	if err := json.Unmarshal(outBuf.Bytes(), &resPal); err != nil {
		t.Fatalf("unmarshal pal result: %v", err)
	}
	if resPal.Status != "refuted" || resPal.Counterexample == nil || resPal.Counterexample.Point != 11 {
		t.Fatalf("expected refutation at x=11, got %+v", resPal)
	}
	if _, err := os.Stat(palOutPath); !os.IsNotExist(err) {
		t.Fatalf("expected NO proof file emitted on refutation, stat err=%v", err)
	}

	// 2. Composite in supplied prime table (n = 2, p = 9 in [8, 10]) is rejected before emission.
	primeSpec := FiniteBandSpec{
		ID:           "prime-composite-refute",
		Predicate:    "prime_in_interval",
		Min:          2,
		Max:          3,
		IntervalKind: "cube_plus_n",
		Primes: []FiniteBandPrime{
			{N: 2, P: 9},
			{N: 3, P: 29},
		},
	}
	primeSpecPath := filepath.Join(dir, "prime.json")
	primeOutPath := filepath.Join(dir, "prime.lean")
	rawPrime, _ := json.Marshal(primeSpec)
	if err := os.WriteFile(primeSpecPath, rawPrime, 0o600); err != nil {
		t.Fatal(err)
	}
	outBuf.Reset()
	errBuf.Reset()
	code = run([]string{"-finite-band", primeSpecPath, "-emit", primeOutPath}, strings.NewReader(""), &outBuf, &errBuf)
	if code != 1 {
		t.Fatalf("expected exit 1 on composite prime witness, got %d", code)
	}
	var resPrime FiniteBandResult
	if err := json.Unmarshal(outBuf.Bytes(), &resPrime); err != nil {
		t.Fatalf("unmarshal prime result: %v", err)
	}
	if resPrime.Status != "invalid_witness" || resPrime.Counterexample == nil || !strings.Contains(resPrime.Counterexample.Detail, "composite") {
		t.Fatalf("expected invalid_witness composite rejection, got %+v", resPrime)
	}
	if _, err := os.Stat(primeOutPath); !os.IsNotExist(err) {
		t.Fatalf("expected NO proof file emitted on composite witness")
	}

	// 2b. Invalid supplied witness tuple (n=5 with [1,1] for sum_of_two_squares) returns invalid_witness (not refuted).
	badTupleSpec := FiniteBandSpec{
		ID:        "bad-supplied-tuple",
		Predicate: "witness_tuple",
		Min:       5,
		Max:       5,
		Relation:  "sum_of_two_squares",
		Witnesses: []FiniteBandWitness{{N: 5, Tuple: []uint64{1, 1}}},
	}
	rawBadTup, _ := json.Marshal(badTupleSpec)
	parsedBadTup, err := parseFiniteBandSpec(rawBadTup)
	if err != nil {
		t.Fatalf("parse bad supplied tuple: %v", err)
	}
	resBadTup, leanBadTup, err := solveAndEmitFiniteBand(parsedBadTup, rawBadTup)
	if err != nil || resBadTup.Status != "invalid_witness" || leanBadTup != "" {
		t.Fatalf("expected invalid_witness for invalid supplied tuple, got err=%v res=%+v", err, resBadTup)
	}

	// 3. Band exceeding 50 chunks fails closed at spec parse time.
	overSpec := FiniteBandSpec{
		ID:        "too-many-chunks",
		Predicate: "palindrome_free",
		Min:       1,
		Max:       2501,
		ChunkSize: 50,
		Exponents: []uint64{2},
	}
	rawOver, _ := json.Marshal(overSpec)
	if _, err := parseFiniteBandSpec(rawOver); err == nil || !strings.Contains(err.Error(), "exceeds maximum") {
		t.Fatalf("expected >50 chunks spec to fail closed, got err=%v", err)
	}

	// 4. Duplicate prime keys and cross-predicate fields fail closed.
	dupSpec := FiniteBandSpec{
		ID:           "dup-prime",
		Predicate:    "prime_in_interval",
		Min:          2,
		Max:          3,
		IntervalKind: "cube_plus_n",
		Primes:       []FiniteBandPrime{{N: 2, P: 9}, {N: 2, P: 11}},
	}
	rawDup, _ := json.Marshal(dupSpec)
	if _, err := parseFiniteBandSpec(rawDup); err == nil || !strings.Contains(err.Error(), "duplicate prime entry") {
		t.Fatalf("expected duplicate prime entry to fail closed, got err=%v", err)
	}
	crossSpec := FiniteBandSpec{
		ID:           "cross-field",
		Predicate:    "prime_in_interval",
		Min:          3,
		Max:          3,
		IntervalKind: "cube_plus_n",
		Exponents:    []uint64{2},
	}
	rawCross, _ := json.Marshal(crossSpec)
	if _, err := parseFiniteBandSpec(rawCross); err == nil || !strings.Contains(err.Error(), "does not accept") {
		t.Fatalf("expected cross-predicate field to fail closed, got err=%v", err)
	}

	// 5. MaxUint64 boundary does not wrap around or infinite-loop.
	maxU64Spec := FiniteBandSpec{
		ID:        "max-u64-band",
		Predicate: "palindrome_free",
		Min:       math.MaxUint64 - 1,
		Max:       math.MaxUint64,
		ChunkSize: 2,
		Exponents: []uint64{1},
	}
	rawMax, _ := json.Marshal(maxU64Spec)
	parsedMax, err := parseFiniteBandSpec(rawMax)
	if err != nil {
		t.Fatalf("parse max-u64 spec: %v", err)
	}
	resMax, leanMax, err := solveAndEmitFiniteBand(parsedMax, rawMax)
	if err != nil || resMax.Status != "proved" || leanMax == "" {
		t.Fatalf("max-u64 band failed: err=%v res=%+v", err, resMax)
	}

	// 6. Dynamic prodTreeFuel covers bound > 32769 (2^(fuel-1) > bound).
	if fuel := prodTreeFuel(100000); fuel < 19 {
		t.Fatalf("prodTreeFuel(100000) = %d, want >= 19", fuel)
	}

	// 7. Unsupported -spec-only flag rejected in -finite-band mode.
	outBuf.Reset()
	errBuf.Reset()
	if code := run([]string{"-finite-band", palSpecPath, "-wrapper", "oma"}, strings.NewReader(""), &outBuf, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 for -wrapper with -finite-band, got %d", code)
	}

	// 8. sum_eq_n at n=20001 with default search_bound=0 proves cleanly (no false refutation),
	//    while explicit small search_bound returns status=inconclusive rather than refuted.
	sumBig := FiniteBandSpec{
		ID:        "sum-eq-20001",
		Predicate: "witness_tuple",
		Min:       20001,
		Max:       20002,
		Relation:  "sum_eq_n",
	}
	rawSumBig, _ := json.Marshal(sumBig)
	parsedSumBig, err := parseFiniteBandSpec(rawSumBig)
	if err != nil {
		t.Fatalf("parse sum_eq_n 20001: %v", err)
	}
	resSumBig, leanSumBig, err := solveAndEmitFiniteBand(parsedSumBig, rawSumBig)
	if err != nil || resSumBig.Status != "proved" || leanSumBig == "" {
		t.Fatalf("expected sum_eq_n 20001 to prove, got err=%v res=%+v", err, resSumBig)
	}

	sumBounded := sumBig
	sumBounded.SearchBound = 100
	rawSumBounded, _ := json.Marshal(sumBounded)
	parsedSumBounded, err := parseFiniteBandSpec(rawSumBounded)
	if err != nil {
		t.Fatalf("parse bounded sum_eq_n: %v", err)
	}
	resSumBounded, leanSumBounded, err := solveAndEmitFiniteBand(parsedSumBounded, rawSumBounded)
	if err != nil || resSumBounded.Status != "inconclusive" || leanSumBounded != "" {
		t.Fatalf("expected inconclusive for small explicit search_bound, got err=%v res=%+v", err, resSumBounded)
	}

	// 9. Primes exceeding maxPrimeCertValue (1e9) are rejected fail-closed at parse time.
	hugePrime := FiniteBandSpec{
		ID:           "huge-prime",
		Predicate:    "prime_in_interval",
		Min:          1000,
		Max:          1000,
		IntervalKind: "cube_plus_n",
	}
	rawHuge, _ := json.Marshal(hugePrime)
	if _, err := parseFiniteBandSpec(rawHuge); err == nil || !strings.Contains(err.Error(), "exceeds supported certificate limit") {
		t.Fatalf("expected prime_in_interval > 1e9 to fail closed, got err=%v", err)
	}

	// 10. -format lean on a refuted run still reports counterexample details and exits 1 without emitting a theorem.
	outBuf.Reset()
	errBuf.Reset()
	code = run([]string{"-finite-band", palSpecPath, "-format", "lean"}, strings.NewReader(""), &outBuf, &errBuf)
	if code != 1 {
		t.Fatalf("expected exit 1 on refuted -format lean run, got %d (stderr=%s)", code, errBuf.String())
	}
	if !strings.Contains(outBuf.String(), "-- status refuted") || !strings.Contains(outBuf.String(), "point 11") || strings.Contains(outBuf.String(), "theorem ") {
		t.Fatalf("expected counterexample comment without theorem, got:\n%s", outBuf.String())
	}

	// 11. Three-square search bound exceeding 300 fails closed at parse time to prevent O(B^2) CPU blowup.
	hugeThreeSq := FiniteBandSpec{
		ID:          "huge-3sq",
		Predicate:   "witness_tuple",
		Min:         1,
		Max:         10,
		Relation:    "sum_of_three_squares",
		SearchBound: 500,
	}
	rawThreeSq, _ := json.Marshal(hugeThreeSq)
	if _, err := parseFiniteBandSpec(rawThreeSq); err == nil || !strings.Contains(err.Error(), "exceeds max 300") {
		t.Fatalf("expected sum_of_three_squares search_bound=500 to fail closed, got err=%v", err)
	}
}

func TestFiniteBandPrimeInIntervalCheapestAndCapacity(t *testing.T) {
	// Bertrand interval (50000, 100000]: first prime is 50021 (50020 = 4 * 5 * 2501 = 4*5*41*61 -> smooth),
	// so pick an interval where first prime is a safe/hard prime and a later prime is strictly smoother.
	// Find n in [1000, 5000] where first prime in (n, 2n] has strictly higher scorePrimeUint64CertCost
	// than the cheapest among the first 16 primes in (n, 2n].
	var testN uint64
	var firstP, cheapP uint64
	for n := uint64(1000); n <= 5000; n++ {
		lo, hi := n+1, 2*n
		var fP, bP uint64
		bestCost := 0
		count := 0
		for cand := lo; cand <= hi && count < 16; cand++ {
			if !isPrimeUint64(cand) {
				continue
			}
			c := scorePrimeUint64CertCost(cand)
			if count == 0 {
				fP = cand
				bP = cand
				bestCost = c
			} else if c < bestCost {
				bP = cand
				bestCost = c
			}
			count++
		}
		if count >= 2 && bP != fP && bestCost < scorePrimeUint64CertCost(fP) {
			testN = n
			firstP = fP
			cheapP = bP
			break
		}
	}
	if testN == 0 {
		t.Fatal("failed to find deterministic bertrand interval where cheapest beats first")
	}

	firstSpec := FiniteBandSpec{
		ID:           "bertrand-first",
		Predicate:    "prime_in_interval",
		Min:          testN,
		Max:          testN,
		IntervalKind: "bertrand",
		SelectMode:   "first",
	}
	lim16 := 16
	cheapSpec := FiniteBandSpec{
		ID:             "bertrand-cheapest",
		Predicate:      "prime_in_interval",
		Min:            testN,
		Max:            testN,
		IntervalKind:   "bertrand",
		SelectMode:     "cheapest",
		CandidateLimit: &lim16,
	}

	rawFirst, _ := json.Marshal(firstSpec)
	parsedFirst, err := parseFiniteBandSpec(rawFirst)
	if err != nil {
		t.Fatalf("parse first: %v", err)
	}
	resFirst, leanFirst, err := solveAndEmitFiniteBand(parsedFirst, rawFirst)
	if err != nil || resFirst.Status != "proved" {
		t.Fatalf("solve first failed: err=%v res=%+v", err, resFirst)
	}

	rawCheap, _ := json.Marshal(cheapSpec)
	parsedCheap, err := parseFiniteBandSpec(rawCheap)
	if err != nil {
		t.Fatalf("parse cheapest: %v", err)
	}
	resCheap, leanCheap, err := solveAndEmitFiniteBand(parsedCheap, rawCheap)
	if err != nil || resCheap.Status != "proved" {
		t.Fatalf("solve cheapest failed: err=%v res=%+v", err, resCheap)
	}

	wantFirst := fmt.Sprintf("private noncomputable def fbPrimeChunk_0 : List Nat := [%d]", firstP)
	wantCheap := fmt.Sprintf("private noncomputable def fbPrimeChunk_0 : List Nat := [%d]", cheapP)
	if !strings.Contains(leanFirst, wantFirst) {
		t.Fatalf("first Lean missing %q", wantFirst)
	}
	if !strings.Contains(leanCheap, wantCheap) {
		t.Fatalf("cheapest Lean missing %q", wantCheap)
	}
	if resCheap.BytesPerPoint <= 0 || resCheap.MaxPointsPer512KiB <= 0 {
		t.Fatalf("expected positive capacity metrics, got %+v", resCheap)
	}

	var mdBuf, jsonBuf bytes.Buffer
	if err := writeFiniteBandResult(&mdBuf, "markdown", leanCheap, resCheap); err != nil {
		t.Fatalf("write markdown: %v", err)
	}
	if !strings.Contains(mdBuf.String(), "bytes/point") || !strings.Contains(mdBuf.String(), "points per 512 KiB") {
		t.Fatalf("markdown missing capacity metrics:\n%s", mdBuf.String())
	}
	if err := writeFiniteBandResult(&jsonBuf, "json", leanCheap, resCheap); err != nil {
		t.Fatalf("write json: %v", err)
	}
	if !strings.Contains(jsonBuf.String(), `"bytes_per_point"`) || !strings.Contains(jsonBuf.String(), `"max_points_per_512kib"`) {
		t.Fatalf("json missing capacity metrics:\n%s", jsonBuf.String())
	}

	// Negative parse controls:
	badRawSpecs := []string{
		`{"id":"bad-mode","predicate":"prime_in_interval","min":3,"max":4,"select_mode":"random"}`,
		`{"id":"bad-lim-first","predicate":"prime_in_interval","min":3,"max":4,"select_mode":"first","candidate_limit":8}`,
		`{"id":"bad-lim-first-zero","predicate":"prime_in_interval","min":3,"max":4,"select_mode":"first","candidate_limit":0}`,
		`{"id":"bad-lim-zero","predicate":"prime_in_interval","min":3,"max":4,"select_mode":"cheapest","candidate_limit":0}`,
		`{"id":"bad-lim-neg","predicate":"prime_in_interval","min":3,"max":4,"select_mode":"cheapest","candidate_limit":-1}`,
		`{"id":"bad-lim-range","predicate":"prime_in_interval","min":3,"max":4,"select_mode":"cheapest","candidate_limit":300}`,
		`{"id":"bad-explicit","predicate":"prime_in_interval","min":3,"max":3,"select_mode":"cheapest","primes":[{"n":3,"p":29}]}`,
		`{"id":"bad-pal","predicate":"palindrome_free","min":2,"max":3,"exponents":[2],"select_mode":"cheapest"}`,
		`{"id":"bad-pal-zero","predicate":"palindrome_free","min":2,"max":3,"exponents":[2],"candidate_limit":0}`,
	}
	for i, raw := range badRawSpecs {
		if _, err := parseFiniteBandSpec([]byte(raw)); err == nil {
			t.Fatalf("badRawSpecs[%d] unexpectedly accepted: %s", i, raw)
		}
	}
}
