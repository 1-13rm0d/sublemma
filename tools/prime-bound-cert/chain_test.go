package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func chainTestWitness(t *testing.T, n *big.Int, factors []PockChainFactor) *big.Int {
	t.Helper()
	one := big.NewInt(1)
	nm1 := new(big.Int).Sub(n, one)
	for candidate := int64(2); candidate < 10000; candidate++ {
		a := big.NewInt(candidate)
		if a.Cmp(n) >= 0 {
			break
		}
		if new(big.Int).Exp(a, nm1, n).Cmp(one) != 0 {
			continue
		}
		valid := true
		for _, factor := range factors {
			exponent := new(big.Int).Quo(nm1, factor.Q)
			r := new(big.Int).Exp(a, exponent, n)
			if r.Sign() == 0 {
				valid = false
				break
			}
			r.Sub(r, one)
			if new(big.Int).GCD(nil, nil, r, n).Cmp(one) != 0 {
				valid = false
				break
			}
		}
		if valid {
			return a
		}
	}
	t.Fatalf("no Pocklington witness found for %s", n)
	return nil
}

// chainTestPrime constructs n = k*f + 1 with even k and f*f > n.
// The independently checked witness, rather than ProbablyPrime alone,
// establishes the arithmetic conditions used by the certificate.
func chainTestPrime(t *testing.T, f *big.Int, bits int, factors []PockChainFactor) PockChainCert {
	t.Helper()
	one := big.NewInt(1)
	two := big.NewInt(2)
	lower := new(big.Int).Lsh(big.NewInt(1), uint(bits-1))
	upper := new(big.Int).Lsh(big.NewInt(1), uint(bits))
	k := new(big.Int).Quo(lower, f)
	if k.Bit(0) != 0 {
		k.Add(k, one)
	}
	if k.Sign() == 0 {
		k.Set(two)
	}
	square := new(big.Int).Mul(f, f)
	for attempt := 0; attempt < 100000; attempt++ {
		n := new(big.Int).Mul(k, f)
		n.Add(n, one)
		if n.Cmp(upper) >= 0 || n.Cmp(square) >= 0 {
			t.Fatalf("exhausted %d-bit Pocklington search interval", bits)
		}
		if n.Cmp(lower) >= 0 && n.ProbablyPrime(32) {
			return PockChainCert{
				N:       n,
				Base:    chainTestWitness(t, n, factors),
				Factors: factors,
			}
		}
		k.Add(k, two)
	}
	t.Fatalf("failed to find a %d-bit prime", bits)
	return PockChainCert{}
}

func chainTestLargeFixture(t *testing.T, w int) *PockChainSpec {
	t.Helper()

	firstFactors := []PockChainFactor{{Q: big.NewInt(2), Exp: 40}}
	firstF := new(big.Int).Lsh(big.NewInt(1), 40)
	first := chainTestPrime(t, firstF, 60, firstFactors)
	first.StackUses = 1

	secondFactors := []PockChainFactor{{Q: new(big.Int).Set(first.N), Exp: 1}}
	second := chainTestPrime(t, first.N, 116, secondFactors)
	second.StackUses = 1

	thirdFactors := []PockChainFactor{{Q: new(big.Int).Set(second.N), Exp: 1}}
	third := chainTestPrime(t, second.N, 226, thirdFactors)
	third.IsTarget = true

	if third.N.BitLen() != 226 || len(third.N.String()) != 68 {
		t.Fatalf("unexpected target size: %d bits, %d digits", third.N.BitLen(), len(third.N.String()))
	}

	return &PockChainSpec{
		WindowBits:  w,
		BitmapBound: 256,
		Certs:       []PockChainCert{first, second, third},
	}
}

func chainTestCert(t *testing.T, n int64, uses int, factors ...PockChainFactor) PockChainCert {
	t.Helper()
	p := big.NewInt(n)
	if !p.ProbablyPrime(32) {
		t.Fatalf("fixture value %d is not prime", n)
	}
	return PockChainCert{
		N:         p,
		Base:      chainTestWitness(t, p, factors),
		Factors:   factors,
		StackUses: uses,
		IsTarget:  uses == 0,
	}
}

func chainTestDAGFixture(t *testing.T, w int) *PockChainSpec {
	t.Helper()
	root := chainTestCert(t, 257, 2, PockChainFactor{Q: big.NewInt(2), Exp: 8})
	certs := []PockChainCert{root}
	for k := int64(2); k < 256 && len(certs) < 3; k += 2 {
		n := 257*k + 1
		if big.NewInt(n).ProbablyPrime(32) {
			certs = append(certs, chainTestCert(t, n, 0, PockChainFactor{
				Q:   big.NewInt(257),
				Exp: 1,
			}))
		}
	}
	if len(certs) != 3 {
		t.Fatal("failed to construct shared-factor DAG")
	}
	return &PockChainSpec{
		WindowBits:  w,
		BitmapBound: 256,
		Certs:       certs,
	}
}

func chainTestStackFixture(t *testing.T) *PockChainSpec {
	t.Helper()
	first := chainTestCert(t, 257, 1, PockChainFactor{Q: big.NewInt(2), Exp: 8})
	second := chainTestCert(t, 769, 1, PockChainFactor{Q: big.NewInt(2), Exp: 8})

	makeTarget := func(q int64) PockChainCert {
		for k := int64(2); k < q; k += 2 {
			n := q*k + 1
			if big.NewInt(n).ProbablyPrime(32) {
				return chainTestCert(t, n, 0, PockChainFactor{Q: big.NewInt(q), Exp: 1})
			}
		}
		t.Fatalf("no target for factor %d", q)
		return PockChainCert{}
	}

	return &PockChainSpec{
		WindowBits:  4,
		BitmapBound: 256,
		Certs: []PockChainCert{
			first,
			second,
			makeTarget(769),
			makeTarget(257),
		},
	}
}

func chainTestClone(spec *PockChainSpec) *PockChainSpec {
	clone := *spec
	clone.Certs = make([]PockChainCert, len(spec.Certs))
	for i, cert := range spec.Certs {
		dst := &clone.Certs[i]
		*dst = cert
		dst.N = new(big.Int).Set(cert.N)
		dst.Base = new(big.Int).Set(cert.Base)
		dst.Factors = make([]PockChainFactor, len(cert.Factors))
		for j, factor := range cert.Factors {
			dst.Factors[j] = PockChainFactor{
				Q:   new(big.Int).Set(factor.Q),
				Exp: factor.Exp,
			}
		}
	}
	return &clone
}

func checkCoreSource(t *testing.T, src string) {
	t.Helper()
	if !strings.HasPrefix(src, "import Init\n") || len(src) > maxLeanFileBytes {
		t.Fatalf("expected an Init certificate of at most %d bytes", maxLeanFileBytes)
	}
	for _, forbidden := range []string{"sorry", "native_decide", "axiom", "unsafe", "import Mathlib"} {
		if strings.Contains(src, forbidden) {
			t.Errorf("generated proof contains %q", forbidden)
		}
	}
}

func chainTestSource(t *testing.T, chain *PockChainSpec) string {
	t.Helper()
	spec := &Spec{
		Mode:        "pocklington_chain",
		TheoremName: "chainCertificate",
		PockChain:   chain,
	}
	res := verifyPockChain(chain, Result{})
	if !res.OK {
		t.Fatalf("valid chain rejected: %+v", res)
	}
	src := emitPockChainLean(spec, res)
	if src == "" {
		t.Fatal("empty Lean source")
	}
	return src
}

func TestPockChainVerifyAndEmitLeanCore(t *testing.T) {
	fixtures := []struct {
		name    string
		build   func(*testing.T, int) *PockChainSpec
		targets int
	}{
		{"large", chainTestLargeFixture, 1},
		{"dag", chainTestDAGFixture, 2},
	}

	for _, fixture := range fixtures {
		fixture := fixture
		for _, w := range []int{4, 5} {
			w := w
			t.Run(fmt.Sprintf("%s/window%d", fixture.name, w), func(t *testing.T) {
				chain := fixture.build(t, w)
				spec := &Spec{
					Mode:        "pocklington_chain",
					TheoremName: "chainCertificate",
					PockChain:   chain,
				}
				res := Verify(spec, nil, "0000000000000000000000000000000000000000000000000000000000000000")
				if !res.OK {
					t.Fatalf("Verify rejected valid certificate: %+v", res)
				}
				if res.CertCount != len(chain.Certs) ||
					res.TargetCount != fixture.targets ||
					res.WindowBits != w ||
					res.BitmapBound != chain.BitmapBound {
					t.Fatalf("incorrect result metadata: %+v", res)
				}

				src := emitPockChainLean(spec, res)
				if src == "" {
					t.Fatal("empty Lean source")
				}
				for i := 0; i < len(src); i++ {
					if src[i] > 127 || src[i] == '"' {
						t.Fatalf("forbidden source byte at offset %d: %#x", i, src[i])
					}
				}
				for _, forbidden := range []string{
					"Mathlib", "WellFounded.fix", "Nat.log2", "Nat.sqrt",
					"sorry", "native_decide", "axiom", "unsafe",
				} {
					if strings.Contains(src, forbidden) {
						t.Errorf("generated proof contains %q", forbidden)
					}
				}
				other := 9 - w
				for _, required := range []string{
					fmt.Sprintf("private structure PowTable%d", w),
					fmt.Sprintf("private def pow%dMod", 1<<w),
					fmt.Sprintf("private def mkPowTable%d", w),
					fmt.Sprintf("private def lookupPow%d", w),
					fmt.Sprintf("private theorem lookupPow%d_eq", w),
					fmt.Sprintf("private def powMod%dGo", w),
					fmt.Sprintf("private theorem powMod%d_eq", w),
					"private theorem checkBitmapSound_spec",
					"private def noDivisorUpTo",
					"private def checkFactorsStack",
					"private def checkPockChain",
					"private def smallPrimeBitmap : Nat := 0x",
					"theorem chainCertificate",
					"decide +kernel",
				} {
					if !strings.Contains(src, required) {
						t.Errorf("generated proof lacks %q", required)
					}
				}
				for _, unwanted := range []string{
					fmt.Sprintf("PowTable%d", other),
					fmt.Sprintf("powMod%d", other),
					fmt.Sprintf("pow%dMod", 1<<other),
				} {
					if strings.Contains(src, unwanted) {
						t.Errorf("generated proof includes unused window helper %q", unwanted)
					}
				}
				if t.Failed() {
					return
				}

				checkCoreSource(t, src)
				leancore.Verify(t, "Chain.lean", src)
			})
		}
	}
}

func chainTestRequireFailure(t *testing.T, chain *PockChainSpec, reasons ...string) {
	t.Helper()
	res := verifyPockChain(chain, Result{OK: true})
	if res.OK {
		t.Fatalf("invalid certificate accepted; expected one of %v", reasons)
	}
	encoded, err := json.Marshal(res)
	if err != nil {
		t.Fatal(err)
	}
	for _, reason := range reasons {
		if bytes.Contains(encoded, []byte(reason)) || strings.Contains(fmt.Sprintf("%+v", res), reason) {
			return
		}
	}
	t.Fatalf("expected one of %v, got %+v", reasons, res)
}

func TestPockChainNegativeAndTamperControls(t *testing.T) {
	dag := chainTestDAGFixture(t, 4)
	stack := chainTestStackFixture(t)

	tests := []struct {
		name    string
		base    *PockChainSpec
		mutate  func(*PockChainSpec)
		reasons []string
	}{
		{
			name: "composite_factor",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Factors[0].Q.SetInt64(4)
			},
			reasons: []string{"composite_factor"},
		},
		{
			name: "out_of_order_stack",
			base: stack,
			mutate: func(s *PockChainSpec) {
				s.Certs[2], s.Certs[3] = s.Certs[3], s.Certs[2]
			},
			reasons: []string{"out_of_order_stack"},
		},
		{
			name: "unverified_large_factor",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs = s.Certs[1:]
			},
			reasons: []string{"unverified_large_factor"},
		},
		{
			name: "unconsumed_stack_entry",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].StackUses++
			},
			reasons: []string{"unconsumed_stack_entry"},
		},
		{
			name: "factor_not_dividing",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Factors[0].Exp = 9
			},
			reasons: []string{"factor_not_dividing"},
		},
		{
			name: "factor_not_dividing_remainder",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Factors = []PockChainFactor{{Q: big.NewInt(3), Exp: 4}}
			},
			reasons: []string{"factor_not_dividing"},
		},
		{
			name: "factor_bound_fail",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Factors[0].Exp = 4
			},
			reasons: []string{"factor_bound_fail"},
		},
		{
			name: "composite_n",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0] = PockChainCert{
					N:         big.NewInt(65),
					Base:      big.NewInt(2),
					Factors:   []PockChainFactor{{Q: big.NewInt(2), Exp: 6}},
					StackUses: 2,
				}
			},
			reasons: []string{"fermat_fail", "gcd_fail"},
		},
		{
			name: "gcd_fail",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Base.SetInt64(2)
			},
			reasons: []string{"gcd_fail"},
		},
		{
			name: "duplicate_factor",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Factors = []PockChainFactor{
					{Q: big.NewInt(2), Exp: 4},
					{Q: big.NewInt(2), Exp: 4},
				}
			},
			reasons: []string{"duplicate_factor"},
		},
		{
			name: "no_targets",
			base: dag,
			mutate: func(s *PockChainSpec) {
				for i := range s.Certs {
					s.Certs[i].IsTarget = false
				}
			},
			reasons: []string{"no_targets"},
		},
		{
			name: "invalid_n",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].N.SetInt64(1)
			},
			reasons: []string{"invalid_n"},
		},
		{
			name: "invalid_base",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Base.SetInt64(1)
			},
			reasons: []string{"invalid_base"},
		},
		{
			name: "invalid_exp",
			base: dag,
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Factors[0].Exp = 0
			},
			reasons: []string{"invalid_exp"},
		},
	}

	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			chain := chainTestClone(tc.base)
			tc.mutate(chain)
			chainTestRequireFailure(t, chain, tc.reasons...)
		})
	}

	src := chainTestSource(t, stack)
	leancore.Verify(t, "ChainControl.lean", src)

	t.Run("tamper_bitmap", func(t *testing.T) {
		bitmap := buildSmallPrimeBitmap(stack.BitmapBound)
		old := "private def smallPrimeBitmap : Nat := 0x" + bitmap.Text(16)
		if bitmap.Bit(4) != 0 {
			t.Fatal("composite 4 marked prime in reference bitmap")
		}
		bitmap.SetBit(bitmap, 4, 1)
		replacement := "private def smallPrimeBitmap : Nat := 0x" + bitmap.Text(16)
		leancore.AssertTamperRejected(t, src, old, replacement)
	})

	t.Run("tamper_base", func(t *testing.T) {
		root := stack.Certs[0]
		old := fmt.Sprintf("  (%s, (%s, (1, [", root.N, root.Base)
		replacement := fmt.Sprintf("  (%s, (2, (1, [", root.N)
		leancore.AssertTamperRejected(t, src, old, replacement)
	})

	t.Run("tamper_product", func(t *testing.T) {
		root := stack.Certs[0]
		old := fmt.Sprintf("  (%s, (%s, (1, [(2, 8)])))", root.N, root.Base)
		replacement := fmt.Sprintf("  (%s, (%s, (1, [(2, 9)])))", root.N, root.Base)
		leancore.AssertTamperRejected(t, src, old, replacement)
	})

	t.Run("tamper_stack_order", func(t *testing.T) {
		lines := strings.Split(src, "\n")
		first, second := -1, -1
		for i, line := range lines {
			if strings.HasPrefix(line, fmt.Sprintf("  (%s, (", stack.Certs[2].N)) {
				first = i
			}
			if strings.HasPrefix(line, fmt.Sprintf("  (%s, (", stack.Certs[3].N)) {
				second = i
			}
		}
		if first < 0 || second < 0 || first == second {
			t.Fatal("cannot locate target entries in emitted chain")
		}
		oldBlock := lines[first] + "\n" + lines[second]
		left := strings.TrimSuffix(lines[first], ",")
		right := strings.TrimSuffix(lines[second], ",")
		newBlock := right + ",\n" + left
		leancore.AssertTamperRejected(t, src, oldBlock, newBlock)
	})
}

func chainTestJSON(t *testing.T, chain *PockChainSpec) []byte {
	t.Helper()

	type factorJSON struct {
		Q   string `json:"q"`
		Exp int    `json:"exp"`
	}
	type certJSON struct {
		N         string       `json:"n"`
		Base      string       `json:"base"`
		Factors   []factorJSON `json:"factors"`
		StackUses int          `json:"stack_uses"`
		IsTarget  bool         `json:"is_target"`
	}
	type specJSON struct {
		Mode        string     `json:"mode"`
		TheoremName string     `json:"theorem_name"`
		WindowBits  int        `json:"window_bits"`
		BitmapBound uint64     `json:"bitmap_bound"`
		Certs       []certJSON `json:"certs"`
	}

	raw := specJSON{
		Mode:        "pocklington_chain",
		TheoremName: "chainCertificate",
		WindowBits:  chain.WindowBits,
		BitmapBound: chain.BitmapBound,
		Certs:       make([]certJSON, len(chain.Certs)),
	}
	for i, cert := range chain.Certs {
		c := &raw.Certs[i]
		c.N = cert.N.String()
		c.Base = cert.Base.String()
		c.StackUses = cert.StackUses
		c.IsTarget = cert.IsTarget
		c.Factors = make([]factorJSON, len(cert.Factors))
		for j, factor := range cert.Factors {
			c.Factors[j] = factorJSON{Q: factor.Q.String(), Exp: factor.Exp}
		}
	}
	data, err := json.Marshal(raw)
	if err != nil {
		t.Fatal(err)
	}
	return data
}

func TestPockChainCLIRoundTrip(t *testing.T) {
	t.Parallel()

	fixture := chainTestDAGFixture(t, 4)
	tests := []struct {
		name   string
		mutate func(*PockChainSpec)
		exit   int
	}{
		{
			name: "valid_window4",
			exit: 0,
		},
		{
			name: "valid_window5",
			mutate: func(s *PockChainSpec) {
				s.WindowBits = 5
			},
			exit: 0,
		},
		{
			name: "rejected_certificate",
			mutate: func(s *PockChainSpec) {
				s.Certs[0].Factors[0].Q.SetInt64(4)
			},
			exit: 1,
		},
		{
			name: "invalid_window",
			mutate: func(s *PockChainSpec) {
				s.WindowBits = 3
			},
			exit: 2,
		},
		{
			name: "invalid_bitmap_bound",
			mutate: func(s *PockChainSpec) {
				s.BitmapBound = 2048
			},
			exit: 2,
		},
	}

	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			chain := chainTestClone(fixture)
			if tc.mutate != nil {
				tc.mutate(chain)
			}

			dir := t.TempDir()
			specPath := filepath.Join(dir, "spec.json")
			emitPath := filepath.Join(dir, "Chain.lean")
			if err := os.WriteFile(specPath, chainTestJSON(t, chain), 0o600); err != nil {
				t.Fatal(err)
			}

			var stdout, stderr bytes.Buffer
			exit := run(
				[]string{"-spec", specPath, "-emit", emitPath, "-format", "json"},
				strings.NewReader(""),
				&stdout,
				&stderr,
			)
			if exit != tc.exit {
				t.Fatalf("exit = %d, want %d\nstdout: %s\nstderr: %s",
					exit, tc.exit, stdout.String(), stderr.String())
			}

			if tc.exit != 0 {
				if data, err := os.ReadFile(emitPath); err == nil && len(data) != 0 {
					t.Fatal("rejected input emitted a nonempty proof")
				} else if err != nil && !os.IsNotExist(err) {
					t.Fatal(err)
				}
				return
			}

			var result Result
			if err := json.Unmarshal(stdout.Bytes(), &result); err != nil {
				t.Fatalf("invalid result JSON: %v\n%s", err, stdout.String())
			}
			if !result.OK || result.CertCount != len(chain.Certs) ||
				result.TargetCount != 2 || result.WindowBits != chain.WindowBits ||
				result.BitmapBound != chain.BitmapBound {
				t.Fatalf("unexpected CLI result: %+v", result)
			}

			proof, err := os.ReadFile(emitPath)
			if err != nil {
				t.Fatal(err)
			}
			expected := chainTestSource(t, chain)
			if strings.TrimSpace(string(proof)) != strings.TrimSpace(expected) {
				t.Fatal("CLI proof differs from independently emitted proof")
			}
		})
	}
}

func TestPockChainBitmapExact(t *testing.T) {
	t.Parallel()

	for _, bound := range []uint64{4, 5, 17, 256, 257, 1024} {
		bitmap := buildSmallPrimeBitmap(bound)
		if bitmap.Sign() < 0 || bitmap.BitLen() > int(bound) {
			t.Fatalf("bitmap exceeds bound %d", bound)
		}
		for p := uint64(0); p <= bound+2; p++ {
			want := p >= 2 && p < bound && new(big.Int).SetUint64(p).ProbablyPrime(32)
			got := bitmap.Bit(int(p)) == 1
			if got != want {
				t.Fatalf("bound=%d bit=%d: got %v, want %v", bound, p, got, want)
			}
		}
	}
}

func TestParsePockChainValidation(t *testing.T) {
	t.Parallel()

	intPtr := func(v int) *int { return &v }
	uintPtr := func(v uint64) *uint64 { return &v }
	boolPtr := func(v bool) *bool { return &v }
	valid := func() []rawPockChainCert {
		return []rawPockChainCert{{
			N:    json.RawMessage(`"257"`),
			Base: json.RawMessage(`"3"`),
			Factors: []rawPockChainFactor{{
				Q:   json.RawMessage(`"2"`),
				Exp: intPtr(8),
			}},
		}}
	}

	defaults, err := parsePockChain(nil, nil, valid())
	if err != nil {
		t.Fatal(err)
	}
	if defaults.WindowBits != defaultChainWindowBits ||
		defaults.BitmapBound != defaultChainBitmapBound ||
		defaults.Certs[0].StackUses != 0 ||
		!defaults.Certs[0].IsTarget {
		t.Fatalf("incorrect defaults: %+v", defaults)
	}

	raw := valid()
	raw[0].StackUses = intPtr(2)
	parsed, err := parsePockChain(intPtr(5), uintPtr(4), raw)
	if err != nil {
		t.Fatal(err)
	}
	if parsed.Certs[0].IsTarget || parsed.Certs[0].StackUses != 2 {
		t.Fatalf("incorrect intermediate certificate defaults: %+v", parsed.Certs[0])
	}
	raw[0].IsTarget = boolPtr(true)
	parsed, err = parsePockChain(intPtr(4), uintPtr(1024), raw)
	if err != nil || !parsed.Certs[0].IsTarget {
		t.Fatalf("explicit target not preserved: %+v, %v", parsed, err)
	}

	tests := []struct {
		name   string
		window *int
		bound  *uint64
		mutate func([]rawPockChainCert) []rawPockChainCert
	}{
		{"window_low", intPtr(3), nil, nil},
		{"window_high", intPtr(6), nil, nil},
		{"bound_low", nil, uintPtr(3), nil},
		{"bound_high", nil, uintPtr(1025), nil},
		{"no_certs", nil, nil, func([]rawPockChainCert) []rawPockChainCert {
			return nil
		}},
		{"too_many_certs", nil, nil, func([]rawPockChainCert) []rawPockChainCert {
			return make([]rawPockChainCert, maxChainCerts+1)
		}},
		{"missing_n", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].N = nil
			return r
		}},
		{"negative_base", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].Base = json.RawMessage(`"-1"`)
			return r
		}},
		{"missing_q", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].Factors[0].Q = nil
			return r
		}},
		{"missing_exp", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].Factors[0].Exp = nil
			return r
		}},
		{"zero_exp", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].Factors[0].Exp = intPtr(0)
			return r
		}},
		{"large_exp", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].Factors[0].Exp = intPtr(maxChainExp + 1)
			return r
		}},
		{"no_factors", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].Factors = nil
			return r
		}},
		{"too_many_factors", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].Factors = make([]rawPockChainFactor, maxChainFactorsPerCert+1)
			return r
		}},
		{"negative_stack_uses", nil, nil, func(r []rawPockChainCert) []rawPockChainCert {
			r[0].StackUses = intPtr(-1)
			return r
		}},
	}

	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			raw := valid()
			if tc.mutate != nil {
				raw = tc.mutate(raw)
			}
			if parsed, err := parsePockChain(tc.window, tc.bound, raw); err == nil || parsed != nil {
				t.Fatalf("invalid input accepted: %+v, %v", parsed, err)
			}
		})
	}
}
