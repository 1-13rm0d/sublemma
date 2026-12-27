package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"math/big"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func invokeCLI(t *testing.T, input string, wantCode int, args ...string) (string, string) {
	t.Helper()
	var stdout, stderr bytes.Buffer
	code := run(args, strings.NewReader(input), &stdout, &stderr)
	if code != wantCode {
		t.Fatalf("exit %d, want %d\nargs: %v\nstdout:\n%s\nstderr:\n%s", code, wantCode, args, stdout.String(), stderr.String())
	}
	return stdout.String(), stderr.String()
}

// assertCleanLean checks that emitted Lean 4 code has zero forbidden axioms or
// escape hatches outside line comments.
func assertCleanLean(t *testing.T, lean string) {
	t.Helper()
	forbidden := []*regexp.Regexp{
		regexp.MustCompile(`\bsorry\b`),
		regexp.MustCompile(`\baxiom\b`),
		regexp.MustCompile(`\badmit\b`),
		regexp.MustCompile(`\bnative_decide\b`),
		regexp.MustCompile(`#eval\b`),
	}
	for lineNo, line := range strings.Split(lean, "\n") {
		code := line
		if idx := strings.Index(code, "--"); idx >= 0 {
			code = code[:idx]
		}
		for _, re := range forbidden {
			if re.MatchString(code) {
				t.Fatalf("emitted Lean line %d contains forbidden token %q: %s", lineNo+1, re.String(), line)
			}
		}
	}
}

func TestGoldStandardSmooth7Benchmark(t *testing.T) {
	t.Parallel()
	specJSON := `{"id":"smooth7","primes":[2,3,5,7]}`

	// 1. Solve and capture canonical certificate JSON.
	certJSON, _ := invokeCLI(t, specJSON, 0, "-mode", "solve", "-spec", "-", "-format", "json")

	// 2. Parse and verify exact Stormer-Lehmer output.
	cert, err := parseCertificate([]byte(certJSON))
	if err != nil {
		t.Fatalf("parseCertificate failed: %v", err)
	}
	if err := verifyCertificate(cert); err != nil {
		t.Fatalf("verifyCertificate failed: %v", err)
	}
	if cert.CutoffK != 4 {
		t.Fatalf("cutoff_k = %d, want 4", cert.CutoffK)
	}
	if len(cert.Discriminants) != 15 {
		t.Fatalf("discriminants = %d, want 15 (2^4 - 1)", len(cert.Discriminants))
	}
	wantSols := []string{
		"1", "2", "3", "4", "5", "6", "7", "8", "9",
		"14", "15", "20", "24", "27", "35", "48", "49",
		"63", "80", "125", "224", "2400", "4374",
	}
	gotSols := make([]string, len(cert.Solutions))
	for i, s := range cert.Solutions {
		gotSols[i] = s.String()
	}
	if !slices.Equal(gotSols, wantSols) {
		t.Fatalf("solutions = %v, want %v", gotSols, wantSols)
	}
	// Largest pair is (4374, 4375).
	if gotSols[len(gotSols)-1] != "4374" {
		t.Fatalf("largest n = %s, want 4374", gotSols[len(gotSols)-1])
	}

	// 3. Round-trip verify via CLI and emit standalone Lean 4 proof.
	tmpDir := t.TempDir()
	leanOut := filepath.Join(tmpDir, "Smooth7.lean")
	verifyOut, _ := invokeCLI(t, certJSON, 0, "-mode", "verify", "-spec", "-", "-format", "json", "-emit", leanOut)

	var rep verifyReport
	if err := json.Unmarshal([]byte(verifyOut), &rep); err != nil {
		t.Fatalf("unmarshal verifyReport: %v", err)
	}
	if rep.Status != "verified" || rep.DiscriminantCount != 15 || rep.SolutionCount != 23 {
		t.Fatalf("unexpected verifyReport: %+v", rep)
	}

	rawLean, err := os.ReadFile(leanOut)
	if err != nil {
		t.Fatalf("read emitted Lean: %v", err)
	}
	lean := string(rawLean)
	assertCleanLean(t, lean)
	for _, wantSubstr := range []string{
		"def certPrimes : List Nat := [2, 3, 5, 7]",
		"def certCutoffK : Nat := 4",
		"def certSolutions : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 20, 24, 27, 35, 48, 49, 63, 80, 125, 224, 2400, 4374]",
		"private theorem pell_d_partition",
		"private theorem disc_fund_0",
		"private theorem disc_fund_14",
		"private theorem disc_tail_0",
		"private theorem disc_tail_14",
		"private theorem disc_branch_0",
		"private theorem disc_branch_14",
		"decide +kernel",
		"theorem smooth7_complete : ∀ n : Nat, (0 < n ∧ IsSmooth certPrimes (n * (n + 1))) ↔ n ∈ certSolutions",
	} {
		if !strings.Contains(lean, wantSubstr) {
			t.Fatalf("emitted Lean missing %q", wantSubstr)
		}
	}
	if testing.Short() {
		t.Skip("Smooth7 Lean kernel benchmark replay skipped in -short mode")
	}
	leancore.Verify(t, "Smooth7.lean", lean)
}

func TestSmallSmoothSetsAndWithoutTwo(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name     string
		primes   []int64
		wantSols []string
	}{
		{"smooth2", []int64{2}, []string{"1"}},
		{"smooth23", []int64{2, 3}, []string{"1", "2", "3", "8"}},
		{"smooth235", []int64{2, 3, 5}, []string{"1", "2", "3", "4", "5", "8", "9", "15", "24", "80"}},
		{"odd35", []int64{3, 5}, []string{}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			cert, err := solveSpecCertificate(&solveSpec{ID: tc.name, Primes: tc.primes})
			if err != nil {
				t.Fatalf("solve failed: %v", err)
			}
			got := make([]string, len(cert.Solutions))
			for i, s := range cert.Solutions {
				got[i] = s.String()
			}
			if !slices.Equal(got, tc.wantSols) {
				t.Fatalf("got %v, want %v", got, tc.wantSols)
			}
			lean, err := renderLean(cert, "deadbeef")
			if err != nil {
				t.Fatalf("renderLean failed: %v", err)
			}
			assertCleanLean(t, lean)
			if !strings.Contains(lean, "theorem "+tc.name+"_complete") {
				t.Fatalf("missing theorem %s_complete", tc.name)
			}
			leancore.Verify(t, tc.name+".lean", lean)
		})
	}
}

func TestNegativeControlDeleteD2(t *testing.T) {
	t.Parallel()
	cert, err := solveSpecCertificate(&solveSpec{ID: "smooth7", Primes: []int64{2, 3, 5, 7}})
	if err != nil {
		t.Fatal(err)
	}
	// Delete D = 2 (index 0).
	if cert.Discriminants[0].D.Cmp(bigTwo) != 0 {
		t.Fatalf("expected D=2 at index 0, got %s", cert.Discriminants[0].D)
	}
	cert.Discriminants = cert.Discriminants[1:]
	raw, err := json.Marshal(cert)
	if err != nil {
		t.Fatal(err)
	}
	_, stderr := invokeCLI(t, string(raw), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(stderr, "discriminants count=14, expected 15") {
		t.Fatalf("expected discriminant count rejection, got stderr: %s", stderr)
	}
}

func TestNegativeControlNonFundamentalUnit(t *testing.T) {
	t.Parallel()
	cert, err := solveSpecCertificate(&solveSpec{ID: "smooth23", Primes: []int64{2, 3}})
	if err != nil {
		t.Fatal(err)
	}
	// For D=2: fundamental unit is (3, 2); second power is (x2, y2) = (17, 12).
	dc := &cert.Discriminants[0]
	if dc.D.Cmp(bigTwo) != 0 || dc.X1.String() != "3" || dc.Y1.String() != "2" {
		t.Fatalf("unexpected D=2 fundamental unit: (%s, %s)", dc.X1, dc.Y1)
	}

	// Variant 1: replace (x1, y1) with (x2, y2) = (17, 12) keeping original CF trace.
	certBad1 := *cert
	certBad1.Discriminants = slices.Clone(cert.Discriminants)
	certBad1.Discriminants[0].X1 = big.NewInt(17)
	certBad1.Discriminants[0].Y1 = big.NewInt(12)
	raw1, _ := json.Marshal(certBad1)
	_, stderr1 := invokeCLI(t, string(raw1), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(stderr1, "does not match") {
		t.Fatalf("expected mismatch rejection, got stderr: %s", stderr1)
	}

	// Variant 2: extend CF trace of sqrt(2) past (3, 2) to reach (17, 12) at step 3.
	// sqrt(2) = [1; 2, 2, 2, ...]
	// i=0: a=1, P=0, Q=1, num=1, den=1
	// i=1: a=2, P=1, Q=1, num=3, den=2   <-- fundamental solution!
	// i=2: a=2, P=1, Q=1, num=7, den=5
	// i=3: a=2, P=1, Q=1, num=17, den=12 <-- non-fundamental (x2, y2)!
	certBad2 := *cert
	certBad2.Discriminants = slices.Clone(cert.Discriminants)
	certBad2.Discriminants[0].X1 = big.NewInt(17)
	certBad2.Discriminants[0].Y1 = big.NewInt(12)
	certBad2.Discriminants[0].CFTrace = []cfStep{
		{Index: 0, A: big.NewInt(1), P: big.NewInt(0), Q: big.NewInt(1), Num: big.NewInt(1), Den: big.NewInt(1)},
		{Index: 1, A: big.NewInt(2), P: big.NewInt(1), Q: big.NewInt(1), Num: big.NewInt(3), Den: big.NewInt(2)},
		{Index: 2, A: big.NewInt(2), P: big.NewInt(1), Q: big.NewInt(1), Num: big.NewInt(7), Den: big.NewInt(5)},
		{Index: 3, A: big.NewInt(2), P: big.NewInt(1), Q: big.NewInt(1), Num: big.NewInt(17), Den: big.NewInt(12)},
	}
	raw2, _ := json.Marshal(certBad2)
	_, stderr2 := invokeCLI(t, string(raw2), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(stderr2, "not fundamental") {
		t.Fatalf("expected non-fundamental rejection, got stderr: %s", stderr2)
	}
}

func TestNegativeControlTruncatedLucasCutoff(t *testing.T) {
	t.Parallel()
	cert, err := solveSpecCertificate(&solveSpec{ID: "smooth7", Primes: []int64{2, 3, 5, 7}})
	if err != nil {
		t.Fatal(err)
	}
	// Variant 1: lower cutoff_k from 4 to 3 (below Lehmer bound K=4).
	certLowK := *cert
	certLowK.CutoffK = 3
	rawLowK, _ := json.Marshal(certLowK)
	_, stderr1 := invokeCLI(t, string(rawLowK), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(stderr1, "below Lehmer bound K=4") {
		t.Fatalf("expected Lehmer cutoff rejection, got stderr: %s", stderr1)
	}

	// Variant 2: keep cutoff_k=4 but truncate D=2's lucas trace to 3 entries.
	certShort := *cert
	certShort.Discriminants = slices.Clone(cert.Discriminants)
	certShort.Discriminants[0].Lucas = certShort.Discriminants[0].Lucas[:3]
	rawShort, _ := json.Marshal(certShort)
	_, stderr2 := invokeCLI(t, string(rawShort), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(stderr2, "lucas trace length=3, expected cutoff_k=4") {
		t.Fatalf("expected lucas trace length rejection, got stderr: %s", stderr2)
	}
}

func TestNegativeControlsWitnessAndSolutions(t *testing.T) {
	t.Parallel()
	cert, err := solveSpecCertificate(&solveSpec{ID: "smooth23", Primes: []int64{2, 3}})
	if err != nil {
		t.Fatal(err)
	}

	// Find a rejected Lucas entry and tamper with witness_prime.
	var rejDiscIdx, rejLucIdx int
	found := false
	for di, dc := range cert.Discriminants {
		for li, le := range dc.Lucas {
			if le.Status == "rejected" {
				rejDiscIdx, rejLucIdx, found = di, li, true
				break
			}
		}
		if found {
			break
		}
	}
	if !found {
		t.Fatal("expected at least one rejected entry in {2,3}")
	}

	// 1. Composite witness prime (e.g. 15 or n*(n+1) itself).
	c1 := *cert
	c1.Discriminants = slices.Clone(cert.Discriminants)
	c1.Discriminants[rejDiscIdx].Lucas = slices.Clone(cert.Discriminants[rejDiscIdx].Lucas)
	le := c1.Discriminants[rejDiscIdx].Lucas[rejLucIdx]
	nn1 := new(big.Int).Mul(le.N, new(big.Int).Add(le.N, bigOne))
	c1.Discriminants[rejDiscIdx].Lucas[rejLucIdx].WitnessPrime = nn1
	raw1, _ := json.Marshal(c1)
	_, err1 := invokeCLI(t, string(raw1), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(err1, "is not prime") {
		t.Fatalf("expected composite witness rejection, got: %s", err1)
	}

	// 2. Witness prime inside S (2 divides every n*(n+1)).
	c2 := *cert
	c2.Discriminants = slices.Clone(cert.Discriminants)
	c2.Discriminants[rejDiscIdx].Lucas = slices.Clone(cert.Discriminants[rejDiscIdx].Lucas)
	c2.Discriminants[rejDiscIdx].Lucas[rejLucIdx].WitnessPrime = big.NewInt(2)
	raw2, _ := json.Marshal(c2)
	_, err2 := invokeCLI(t, string(raw2), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(err2, "belongs to S") {
		t.Fatalf("expected in-S witness rejection, got: %s", err2)
	}

	// 3. Missing solution from solutions list.
	c3 := *cert
	c3.Solutions = cert.Solutions[:len(cert.Solutions)-1]
	raw3, _ := json.Marshal(c3)
	_, err3 := invokeCLI(t, string(raw3), 1, "-mode", "verify", "-spec", "-")
	if !strings.Contains(err3, "solutions count") {
		t.Fatalf("expected solutions count rejection, got: %s", err3)
	}
}

func TestStrictJSONAndLeanKeywordValidation(t *testing.T) {
	t.Parallel()
	badSpecs := []struct {
		name string
		body string
		want string
	}{
		{"duplicate_key", `{"id":"ok","id":"ok2","primes":[2]}`, "duplicate field"},
		{"case_insensitive_dup", `{"id":"ok","ID":"ok2","primes":[2]}`, "duplicate field"},
		{"unknown_field", `{"id":"ok","primes":[2],"extra":1}`, "unknown field"},
		{"trailing_token", `{"id":"ok","primes":[2]} {}`, "trailing"},
		{"null_primes", `{"id":"ok","primes":null}`, "must not be null"},
		{"float_prime", `{"id":"ok","primes":[2.0]}`, "non-negative integer"},
		{"composite_prime", `{"id":"ok","primes":[2,4]}`, "not prime"},
		{"prime_above_cap_999983", `{"id":"x","primes":[999983]}`, "must be in [2, 251]"},
		{"prime_above_cap_257", `{"id":"x","primes":[257]}`, "must be in [2, 251]"},
		{"unsorted_primes", `{"id":"ok","primes":[3,2]}`, "strictly increasing"},
		{"lean_keyword_Type", `{"id":"Type","primes":[2]}`, "reserved Lean keyword"},
		{"lean_keyword_sorry", `{"id":"sorry","primes":[2]}`, "reserved Lean keyword"},
		{"lean_keyword_theorem", `{"id":"theorem","primes":[2]}`, "reserved Lean keyword"},
		{"lean_keyword_native_decide", `{"id":"native_decide","primes":[2]}`, "reserved Lean keyword"},
		{"lean_keyword_macro", `{"id":"macro","primes":[2]}`, "reserved Lean keyword"},
		{"lean_reserved_solutions", `{"id":"solutions","primes":[2]}`, "collides with a generated Lean declaration"},
		{"lean_reserved_PellCert", `{"id":"PellCert","primes":[2]}`, "collides with a generated Lean declaration"},
		{"lean_reserved_prefix", `{"id":"disc_0","primes":[2]}`, "reserved internal prefix"},
	}
	for _, tc := range badSpecs {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			_, stderr := invokeCLI(t, tc.body, 2, "-mode", "solve", "-spec", "-")
			if !strings.Contains(stderr, tc.want) {
				t.Fatalf("stderr=%q, want substring %q", stderr, tc.want)
			}
		})
	}
}

func TestLargeFundamentalUnitD61(t *testing.T) {
	t.Parallel()
	// D=61 has fundamental solution (1766319049, 226153980).
	x1, y1, trace, err := solvePellCF(big.NewInt(61))
	if err != nil {
		t.Fatalf("solvePellCF(61) failed: %v", err)
	}
	if x1.String() != "1766319049" || y1.String() != "226153980" {
		t.Fatalf("D=61 unit = (%s, %s), want (1766319049, 226153980)", x1, y1)
	}
	if len(trace) != 22 {
		t.Fatalf("D=61 CF trace len = %d, want 22", len(trace))
	}

	// Solve {2, 61}: Go solver/verifier succeeds (including >= 2^64 deterministic
	// coprime-to-S rejection witnesses), Lean emission fails closed because y1 > maxLeanFundY.
	cert, err := solveSpecCertificate(&solveSpec{ID: "d61", Primes: []int64{2, 61}})
	if err != nil {
		t.Fatalf("solve {2,61} failed: %v", err)
	}
	// Verify that a >= 2^64 witness sharing a factor with S is deterministically rejected.
	for di := range cert.Discriminants {
		for li := range cert.Discriminants[di].Lucas {
			le := cert.Discriminants[di].Lucas[li]
			if le.Status == "rejected" && !le.WitnessPrime.IsUint64() {
				bad := *cert
				bad.Discriminants = slices.Clone(cert.Discriminants)
				bad.Discriminants[di].Lucas = slices.Clone(cert.Discriminants[di].Lucas)
				bad.Discriminants[di].Lucas[li].WitnessPrime = new(big.Int).Mul(le.WitnessPrime, bigTwo)
				if err := verifyCertificate(&bad); err == nil || !strings.Contains(err.Error(), "shares factor") {
					t.Fatalf("expected >= 2^64 factor-sharing witness rejection, got: %v", err)
				}
				break
			}
		}
	}
	if _, err := renderLean(cert, "deadbeef"); err == nil {
		t.Fatal("expected Lean emission to fail closed for D=61 with y1 > maxLeanFundY")
	}
}

func TestDeterministicUint64Primality(t *testing.T) {
	t.Parallel()
	primes := []uint64{2, 3, 5, 7, 101, 65537, 2147483647, 18446744073709551557}
	for _, p := range primes {
		if !isPrimeUint64(p) {
			t.Fatalf("isPrimeUint64(%d) = false, want true", p)
		}
	}
	// Composites including Carmichael numbers and strong pseudoprimes to small bases.
	composites := []uint64{0, 1, 4, 9, 15, 561, 1105, 1729, 341550071728321, 18446744073709551615}
	for _, c := range composites {
		if isPrimeUint64(c) {
			t.Fatalf("isPrimeUint64(%d) = true, want false", c)
		}
	}
}

func TestCLIFlagsAndSafeFileIO(t *testing.T) {
	t.Parallel()
	tmpDir := t.TempDir()
	specPath := filepath.Join(tmpDir, "spec.json")
	if err := os.WriteFile(specPath, []byte(`{"id":"s23","primes":[2,3]}`), 0o600); err != nil {
		t.Fatal(err)
	}

	// Positional arg rejected.
	invokeCLI(t, "", 2, "-spec", specPath, "extra")
	// Invalid max-bytes rejected.
	invokeCLI(t, "", 2, "-spec", specPath, "-max-bytes", "0")
	// -force without -emit rejected.
	invokeCLI(t, "", 2, "-spec", specPath, "-force")
	// -emit "" rejected.
	invokeCLI(t, "", 2, "-spec", specPath, "-emit", "")

	// Symlink input rejected.
	linkPath := filepath.Join(tmpDir, "link.json")
	if err := os.Symlink(specPath, linkPath); err != nil {
		t.Fatal(err)
	}
	invokeCLI(t, "", 1, "-spec", linkPath)

	// Alias output == input rejected.
	invokeCLI(t, "", 1, "-spec", specPath, "-emit", specPath, "-force")

	// Emit without -force fails if target already exists, succeeds with -force.
	outPath := filepath.Join(tmpDir, "S23.lean")
	invokeCLI(t, "", 0, "-spec", specPath, "-emit", outPath)
	raw, err := os.ReadFile(outPath)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(raw), "theorem s23_complete") {
		t.Fatalf("expected s23_complete theorem in emitted Lean")
	}
	leancore.Verify(t, "S23.lean", string(raw))
	invokeCLI(t, "", 1, "-spec", specPath, "-emit", outPath)
	invokeCLI(t, "", 0, "-spec", specPath, "-emit", outPath, "-force")

	// Markdown format works.
	md, _ := invokeCLI(t, "", 0, "-spec", specPath, "-format", "markdown")
	if !strings.Contains(md, "# Pell-Lucas smooth-pair certificate: s23") || !strings.Contains(md, "1, 2, 3, 8") {
		t.Fatalf("unexpected markdown output:\n%s", md)
	}
}

func TestS23BoundaryFundYAndTamperControls(t *testing.T) {
	t.Parallel()
	// {2, 23} has D = 46 with fundamental solution y1 = 3,588 (near maxLeanFundY = 4,096).
	specJSON := `{"id":"s23","primes":[2,23]}`
	tmpDir := t.TempDir()
	emitPath := filepath.Join(tmpDir, "S23Boundary.lean")

	certJSON, _ := invokeCLI(t, specJSON, 0, "-spec", "-", "-mode", "solve", "-emit", emitPath)
	rawLean, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatalf("read emitted Lean: %v", err)
	}
	leanSrc := string(rawLean)

	// Must omit the 3,588-element roots list and use kernel-checked Nat.sqrt brackets.
	wantFund := "noSmallPell_sound 46 3588 (by decide +kernel)"
	if !strings.Contains(leanSrc, wantFund) {
		t.Fatalf("expected %q in emitted Lean", wantFund)
	}
	if strings.Contains(leanSrc, "(roots : List Nat)") {
		t.Fatalf("emitted Lean must not contain legacy roots list parameter")
	}
	// Prior output with roots list was ~89,683 B; omitting roots shrinks it by > 20 KB (~66 KB).
	if len(rawLean) > 69_000 {
		t.Fatalf("expected emitted S23 Lean size <= 69000 B after removing roots list, got %d B", len(rawLean))
	}

	t.Run("lean_verify_s23_3588", func(t *testing.T) {
		t.Parallel()
		leancore.Verify(t, "S23Boundary.lean", leanSrc)
	})

	t.Run("lean_tamper_3589_rejected", func(t *testing.T) {
		t.Parallel()
		tampered := strings.Replace(
			leanSrc,
			"3588 ≤ y :=\n  noSmallPell_sound 46 3588 (by decide +kernel)",
			"3589 ≤ y :=\n  noSmallPell_sound 46 3589 (by decide +kernel)",
			1,
		)
		if tampered == leanSrc {
			t.Fatal("failed to construct tampered 3589 fundamentality bound")
		}
		ran, checkErr := leancore.Check(context.Background(), "", "S23BoundaryTamper3589.lean", tampered)
		if checkErr != nil && !ran {
			t.Fatalf("leancore.Check setup error: %v", checkErr)
		}
		if ran {
			var rej *leancore.KernelRejectionError
			if !errors.As(checkErr, &rej) {
				t.Fatalf("expected KernelRejectionError for tampered 3589 bound, got %v", checkErr)
			}
		}
	})

	t.Run("go_verify_tamper_rejected", func(t *testing.T) {
		t.Parallel()
		// Tamper y1 from "3588" to "3589" in the solved certificate JSON and verify Go -mode verify rejects it.
		tamperedJSON := strings.Replace(certJSON, `"y1": "3588"`, `"y1": "3589"`, 1)
		if tamperedJSON == certJSON {
			tamperedJSON = strings.Replace(certJSON, `"y1":"3588"`, `"y1":"3589"`, 1)
		}
		if tamperedJSON == certJSON {
			t.Fatalf("failed to locate y1=3588 in solved cert JSON")
		}
		invokeCLI(t, tamperedJSON, 1, "-spec", "-", "-mode", "verify")
	})
}
