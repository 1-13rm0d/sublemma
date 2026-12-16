package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

func pocklington207Spec() string {
	// n = 207 * 2^256 + 1
	n := new(big.Int).Lsh(big.NewInt(207), 256)
	n.Add(n, big.NewInt(1))
	return fmt.Sprintf(`{
	  "mode": "pocklington",
	  "theorem_name": "p207_2_256_plus_1",
	  "n": %q,
	  "base": 5,
	  "factors": [{"q": 2, "exp": 256}]
	}`, n.String())
}

func buildNaguraWitnesses(nMin, nCutoff uint64) []uint64 {
	var chain []uint64
	cur := nMin
	for cur < nCutoff {
		// Largest prime p with 5*p < 6*cur (so p <= (6*cur - 1)/5)
		hi := (6*cur - 1) / 5
		var best uint64
		for p := hi; p > cur; p-- {
			if isPrimeUint64(p) {
				best = p
				break
			}
		}
		if best == 0 {
			break
		}
		chain = append(chain, best)
		cur = best
	}
	return chain
}

func TestPocklington207AndLeanEmit(t *testing.T) {
	emitPath := filepath.Join(t.TempDir(), "P207.lean")
	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, strings.NewReader(pocklington207Spec()), &out, &errBuf)
	if code != exitOK {
		t.Fatalf("expected exit 0, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}
	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatal(err)
	}
	if !res.OK || res.Mode != "pocklington" || res.PrimeN == "" || res.FactorProdF == "" {
		t.Fatalf("unexpected pocklington result: %+v", res)
	}
	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatal(err)
	}
	lean := string(leanBytes)
	for _, want := range []string{
		"namespace PrimeBoundCert",
		"private theorem mod_pow_sq",
		"private theorem pocklington_criterion",
		"private theorem p207_2_256_plus_1_fermat",
		"Nat.coprime_of_mul_modeq_one",
		"theorem p207_2_256_plus_1_prime : Nat.Prime",
		"end PrimeBoundCert",
	} {
		if !strings.Contains(lean, want) {
			t.Fatalf("pocklington Lean missing %q:\n%s", want, lean)
		}
	}
	for _, tok := range leanlex.Lex(lean) {
		if tok.Unclosed {
			t.Fatalf("pocklington Lean has unclosed token at byte %d", tok.Start)
		}
	}
	for _, forbidden := range []string{"native_decide", "#eval", "sorry", "axiom "} {
		if strings.Contains(lean, forbidden) {
			t.Fatalf("pocklington Lean contains forbidden token %q", forbidden)
		}
	}
}

func TestRecursivePocklingtonAndEmptyBlockSieve(t *testing.T) {
	// 107 - 1 = 2 * 53; 53 - 1 = 4 * 13 (with F=13, 13^2 = 169 > 53).
	recSpec := `{
	  "mode": "pocklington",
	  "theorem_name": "rec_107",
	  "n": 107,
	  "base": 2,
	  "factors": [
	    {
	      "q": 53,
	      "exp": 1,
	      "proof": {
	        "n": 53,
	        "base": 2,
	        "factors": [{"q": 13, "exp": 1}]
	      }
	    }
	  ]
	}`
	emitPath := filepath.Join(t.TempDir(), "Rec107.lean")
	var out, errBuf bytes.Buffer
	if code := run([]string{"-spec", "-", "-emit", emitPath}, strings.NewReader(recSpec), &out, &errBuf); code != exitOK {
		t.Fatalf("recursive pocklington failed: code=%d stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}
	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(leanBytes), "theorem rec_107_sub_0_prime : Nat.Prime 53") {
		t.Fatalf("missing recursive sub-theorem in Lean output")
	}

	// Empty-prime sieve block [24, 28] (no primes).
	emptyBlockSpec := `{
	  "mode": "block_sieve",
	  "theorem_name": "empty_block",
	  "lo": 24,
	  "hi": 28,
	  "block_size": 5,
	  "claimed_count": 0,
	  "blocks": [{"lo": 24, "hi": 28, "count": 0, "first_prime": 0, "last_prime": 0, "marked_primes": []}]
	}`
	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-spec", "-"}, strings.NewReader(emptyBlockSpec), &out, &errBuf); code != exitOK {
		t.Fatalf("empty-prime block failed: code=%d stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}
}

func TestEnvLeanElaborate(t *testing.T) {
	leanDir := os.Getenv("PRIME_BOUND_LEAN_DIR")
	if leanDir == "" {
		t.Skip("set PRIME_BOUND_LEAN_DIR to a Lean 4 + Mathlib project to run full Lean elaboration")
	}
	emitPath := filepath.Join(t.TempDir(), "P207.lean")
	var out, errBuf bytes.Buffer
	if code := run([]string{"-spec", "-", "-emit", emitPath}, strings.NewReader(pocklington207Spec()), &out, &errBuf); code != exitOK {
		t.Fatalf("emit failed: code=%d stderr=%s", code, errBuf.String())
	}
	cmd := exec.Command("lake", "env", "lean", emitPath)
	cmd.Dir = leanDir
	if comb, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lake env lean failed: %v\n%s", err, string(comb))
	}
}

func TestBlockSievePi100kAndLeanEmit(t *testing.T) {
	specJSON := `{
	  "mode": "block_sieve",
	  "theorem_name": "pi_100k",
	  "lo": 2,
	  "hi": 100000,
	  "block_size": 10000,
	  "claimed_count": 9592
	}`
	emitPath := filepath.Join(t.TempDir(), "Pi100k.lean")
	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, strings.NewReader(specJSON), &out, &errBuf)
	if code != exitOK {
		t.Fatalf("expected exit 0, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}
	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatal(err)
	}
	if !res.OK || res.SieveCount != 9592 || len(res.Blocks) != 10 || res.MaxGap != 72 {
		t.Fatalf("unexpected sieve result: count=%d blocks=%d max_gap=%d", res.SieveCount, len(res.Blocks), res.MaxGap)
	}
	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(leanBytes), "theorem pi_100k_sieve_total_count") {
		t.Fatalf("sieve Lean missing total count theorem")
	}
}

func TestNaguraPrefixChainAndLeanEmit(t *testing.T) {
	chain := buildNaguraWitnesses(25, 2103)
	if len(chain) == 0 || chain[len(chain)-1] < 2103 {
		t.Fatalf("failed to build Nagura chain: %v", chain)
	}
	chainJSON, _ := json.Marshal(chain)
	specJSON := fmt.Sprintf(`{
	  "mode": "prefix_chain",
	  "theorem_name": "nagura_25_2103",
	  "n_min": 25,
	  "n_cutoff": 2103,
	  "ratio_num": 6,
	  "ratio_den": 5,
	  "witness_primes": %s
	}`, string(chainJSON))

	emitPath := filepath.Join(t.TempDir(), "Nagura.lean")
	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "markdown", "-emit", emitPath}, strings.NewReader(specJSON), &out, &errBuf)
	if code != exitOK {
		t.Fatalf("expected exit 0, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}
	if !strings.Contains(out.String(), "VERIFIED") {
		t.Fatalf("expected VERIFIED markdown, got:\n%s", out.String())
	}
	leanBytes, err := os.ReadFile(emitPath)
	if err != nil {
		t.Fatal(err)
	}
	lean := string(leanBytes)
	for _, want := range []string{
		"theorem nagura_25_2103_prefix_chain",
		"5 * p < 6 * n",
		"theorem nagura_25_2103_all",
	} {
		if !strings.Contains(lean, want) {
			t.Fatalf("nagura Lean missing %q:\n%s", want, lean)
		}
	}
}

func TestNegativeControlsFailClosed(t *testing.T) {
	chain := buildNaguraWitnesses(25, 2103)
	chainJSON, _ := json.Marshal(chain)

	cases := []struct {
		name       string
		spec       string
		wantReason string
	}{
		{
			name:       "carmichael_561_factor_bound_fail",
			spec:       `{"mode":"pocklington","n":561,"base":2,"factors":[{"q":2,"exp":4}]}`,
			wantReason: "factor_bound_fail",
		},
		{
			name:       "carmichael_561_gcd_fail",
			spec:       `{"mode":"pocklington","n":561,"base":2,"factors":[{"q":2,"exp":4},{"q":5,"exp":1},{"q":7,"exp":1}]}`,
			wantReason: "gcd_fail",
		},
		{
			name:       "composite_factor_rejected",
			spec:       `{"mode":"pocklington","n":17,"base":3,"factors":[{"q":4,"exp":2}]}`,
			wantReason: "composite_factor",
		},
		{
			name:       "nagura_n24_gap_uncovered",
			spec:       fmt.Sprintf(`{"mode":"prefix_chain","n_min":24,"n_cutoff":2103,"ratio_num":6,"ratio_den":5,"witness_primes":%s}`, string(chainJSON)),
			wantReason: "gap_uncovered",
		},
		{
			name:       "nagura_non_prime_witness",
			spec:       `{"mode":"prefix_chain","n_min":25,"n_cutoff":30,"ratio_num":6,"ratio_den":5,"witness_primes":[27,31]}`,
			wantReason: "non_prime_witness",
		},
		{
			name:       "sieve_suppress_composite_49",
			spec:       `{"mode":"block_sieve","lo":2,"hi":55,"block_size":54,"claimed_count":17,"blocks":[{"lo":2,"hi":55,"count":17,"first_prime":2,"last_prime":53,"marked_primes":[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,49,53]}]}`,
			wantReason: "composite_in_block",
		},
		{
			name:       "sieve_empty_marked_primes_nonempty_block",
			spec:       `{"mode":"block_sieve","lo":2,"hi":10,"block_size":9,"claimed_count":4,"blocks":[{"lo":2,"hi":10,"count":4,"first_prime":2,"last_prime":7,"marked_primes":[]}]}`,
			wantReason: "block_mismatch",
		},
		{
			name:       "sieve_count_mismatch",
			spec:       `{"mode":"block_sieve","lo":2,"hi":100,"block_size":50,"claimed_count":26}`,
			wantReason: "sieve_count_mismatch",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			emitPath := filepath.Join(t.TempDir(), "no_emit.lean")
			var out, errBuf bytes.Buffer
			code := run([]string{"-spec", "-", "-emit", emitPath}, strings.NewReader(tc.spec), &out, &errBuf)
			if code != exitRejected {
				t.Fatalf("expected exit 1, got %d stderr=%s stdout=%s", code, errBuf.String(), out.String())
			}
			var res Result
			if err := json.Unmarshal(out.Bytes(), &res); err != nil {
				t.Fatal(err)
			}
			if res.OK || res.Reason != tc.wantReason {
				t.Fatalf("got ok=%v reason=%q, want ok=false reason=%q (detail=%s)", res.OK, res.Reason, tc.wantReason, res.Detail)
			}
			if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
				t.Fatalf("emit file must not be written on rejected certificate")
			}
		})
	}
}

func TestStrictJSONAndCLISecurity(t *testing.T) {
	badSpecs := []struct {
		name string
		body string
	}{
		{"dup_key", `{"mode":"block_sieve","mode":"block_sieve","lo":2,"hi":10,"block_size":10,"claimed_count":4}`},
		{"lone_case_variant", `{"Mode":"block_sieve","lo":2,"hi":10,"block_size":10,"claimed_count":4}`},
		{"unicode_fold_key", `{"mode":"block_sieve","lo":2,"hi":10,"block_` + "\u017f" + `ize":10,"claimed_count":4}`},
		{"json_null_rejected", `{"mode":"block_sieve","theorem_name":null,"lo":2,"hi":10,"block_size":10,"claimed_count":4}`},
		{"cross_mode_empty_slice", `{"mode":"pocklington","n":17,"base":3,"factors":[{"q":2,"exp":4}],"blocks":[]}`},
		{"sieve_hi_over_cap", `{"mode":"block_sieve","lo":1000000000000,"hi":1000000000010,"block_size":10,"claimed_count":0}`},
		{"sieve_too_many_blocks", `{"mode":"block_sieve","lo":2,"hi":100000,"block_size":1,"claimed_count":9592}`},
		{"trailing_data", `{"mode":"block_sieve","lo":2,"hi":10,"block_size":10,"claimed_count":4} {"extra":1}`},
		{"unknown_field", `{"mode":"block_sieve","unknown":1,"lo":2,"hi":10,"block_size":10,"claimed_count":4}`},
		{"keyword_macro_thm", `{"mode":"block_sieve","theorem_name":"macro","lo":2,"hi":10,"block_size":10,"claimed_count":4}`},
	}
	for _, tc := range badSpecs {
		t.Run(tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			if code := run([]string{"-spec", "-"}, strings.NewReader(tc.body), &out, &errBuf); code != exitUsage {
				t.Fatalf("%s: expected exit 2, got %d stdout=%s stderr=%s", tc.name, code, out.String(), errBuf.String())
			}
		})
	}

	// Symlink and no-clobber -emit checks.
	dir := t.TempDir()
	realFile := filepath.Join(dir, "real.json")
	if err := os.WriteFile(realFile, []byte(`{"mode":"block_sieve","lo":2,"hi":10,"block_size":10,"claimed_count":4}`), 0o600); err != nil {
		t.Fatal(err)
	}
	linkFile := filepath.Join(dir, "link.json")
	if err := os.Symlink(realFile, linkFile); err != nil {
		t.Fatal(err)
	}
	var out, errBuf bytes.Buffer
	if code := run([]string{"-spec", linkFile}, strings.NewReader(""), &out, &errBuf); code != exitUsage {
		t.Fatalf("expected symlink spec to exit 2, got %d", code)
	}
	existing := filepath.Join(dir, "existing.lean")
	if err := os.WriteFile(existing, []byte("keep"), 0o600); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-spec", realFile, "-emit", existing}, strings.NewReader(""), &out, &errBuf); code != exitUsage {
		t.Fatalf("expected no-clobber -emit to exit 2, got %d", code)
	}
	got, _ := os.ReadFile(existing)
	if string(got) != "keep" {
		t.Fatalf("existing emit file clobbered: %q", string(got))
	}

	// Sanitized stderr strips ANSI/bidi runes.
	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-bogus-\x1b[31m\u202eflag"}, strings.NewReader(""), &out, &errBuf); code != exitUsage {
		t.Fatalf("expected exit 2 on unknown flag, got %d", code)
	}
	if strings.Contains(errBuf.String(), "\x1b") || strings.Contains(errBuf.String(), "\u202e") {
		t.Fatalf("unsanitized control/bidi rune in stderr: %q", errBuf.String())
	}
}

func TestIsPrimeUint64LargeAndPseudoprimes(t *testing.T) {
	cases := []struct {
		n    uint64
		want bool
	}{
		{0, false},
		{1, false},
		{2, true},
		{3, true},
		{4, false},
		{37, true},
		{341, false},
		{561, false},
		{341550071728321, false},      // strong pseudoprime to bases 2,3,5,7,11,13,17
		{18446744073709551557, true},  // 2^64 - 59, largest uint64 prime
		{18446744073709551615, false}, // 2^64 - 1
	}
	for _, tc := range cases {
		if got := isPrimeUint64(tc.n); got != tc.want {
			t.Fatalf("isPrimeUint64(%d) = %v, want %v", tc.n, got, tc.want)
		}
	}
}

func TestPocklingtonRejectsOversizedFactorExponentBeforeExp(t *testing.T) {
	specJSON := `{
	  "mode": "pocklington",
	  "theorem_name": "oversized_exp",
	  "n": "1000003",
	  "base": 2,
	  "factors": [{"q": 999999999989, "exp": 16384}]
	}`
	var out, errBuf bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(specJSON), &out, &errBuf)
	if code != exitRejected {
		t.Fatalf("expected exit %d, got %d stdout=%s stderr=%s", exitRejected, code, out.String(), errBuf.String())
	}
	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatal(err)
	}
	if res.OK || res.Reason != "factor_not_dividing" {
		t.Fatalf("expected factor_not_dividing, got %+v", res)
	}
}
