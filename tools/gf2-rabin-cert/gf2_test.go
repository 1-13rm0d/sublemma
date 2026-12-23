package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func testSpec(exps ...[]int) Spec {
	s := Spec{Polys: make([]PolySpec, len(exps))}
	for i, e := range exps {
		s.Polys[i] = PolySpec{Exponents: append([]int(nil), e...)}
	}
	return s
}

func mustWitness(t *testing.T, exps []int) *GF2Witness {
	t.Helper()
	w, err := BuildWitness(exps)
	if err != nil {
		t.Fatalf("BuildWitness(%v): %v", exps, err)
	}
	if w == nil {
		t.Fatalf("BuildWitness(%v) returned a nil witness", exps)
	}
	if err := VerifyWitness(exps, w); err != nil {
		t.Fatalf("VerifyWitness(%v): %v", exps, err)
	}
	return w
}

func mustJSON(t *testing.T, v any) string {
	t.Helper()
	raw, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return string(raw)
}

func cloneWitness(t *testing.T, w *GF2Witness) *GF2Witness {
	t.Helper()
	var copy GF2Witness
	if err := json.Unmarshal([]byte(mustJSON(t, w)), &copy); err != nil {
		t.Fatal(err)
	}
	return &copy
}

func findIrreduciblePentanomial(t *testing.T, d int) []int {
	t.Helper()
	for a := 3; a < d; a++ {
		for b := 2; b < a; b++ {
			for c := 1; c < b; c++ {
				exps := []int{d, a, b, c, 0}
				w, err := BuildWitness(exps)
				if errors.Is(err, ErrReducible) {
					continue
				}
				if err != nil {
					t.Fatalf("search degree %d, %v: %v", d, exps, err)
				}
				if err := VerifyWitness(exps, w); err != nil {
					t.Fatalf("search produced invalid witness for %v: %v", exps, err)
				}
				return exps
			}
		}
	}
	t.Fatalf("no irreducible pentanomial found at degree %d", d)
	return nil
}

func TestBuildAndVerifyWitness(t *testing.T) {
	tests := []struct {
		exps    []int
		factors []int
	}{
		{[]int{2, 1, 0}, []int{2}},
		{[]int{3, 1, 0}, []int{3}},
		{[]int{5, 2, 0}, []int{5}},
		{[]int{6, 1, 0}, []int{2, 3}},
		{[]int{8, 4, 3, 1, 0}, []int{2}},
		{[]int{12, 6, 4, 1, 0}, []int{2, 3}},
		{findIrreduciblePentanomial(t, 30), []int{2, 3, 5}},
		{findIrreduciblePentanomial(t, 60), []int{2, 3, 5}},
	}

	for _, tc := range tests {
		t.Run(fmt.Sprintf("degree_%d", tc.exps[0]), func(t *testing.T) {
			before := append([]int(nil), tc.exps...)
			w := mustWitness(t, tc.exps)
			if w.Degree != tc.exps[0] {
				t.Fatalf("degree = %d, want %d", w.Degree, tc.exps[0])
			}
			if len(w.Inverses) != len(tc.factors) {
				t.Fatalf("got %d inverses, want %d", len(w.Inverses), len(tc.factors))
			}
			for i, inv := range w.Inverses {
				if inv.PrimeFactor != uint64(tc.factors[i]) {
					t.Errorf("factor[%d] = %d, want %d", i, inv.PrimeFactor, tc.factors[i])
				}
				if inv.InverseHex == "" {
					t.Errorf("empty inverse for factor %d", inv.PrimeFactor)
				}
			}
			if !reflect.DeepEqual(before, tc.exps) {
				t.Fatal("witness construction or verification mutated exponents")
			}
			again := mustWitness(t, tc.exps)
			if !reflect.DeepEqual(w, again) {
				t.Fatal("witness construction is not deterministic")
			}
			roundTrip := cloneWitness(t, w)
			if err := VerifyWitness(tc.exps, roundTrip); err != nil {
				t.Fatalf("JSON round-trip: %v", err)
			}
		})
	}
}

func TestSpreadMulFold(t *testing.T) {
	polys := [][]int{
		{2, 1, 0},
		{3, 1, 0},
		{5, 2, 0},
		{6, 1, 0},
		{8, 4, 3, 1, 0},
		{12, 6, 4, 1, 0},
		{30, 6, 4, 1, 0},
		{60, 7, 4, 1, 0},
		{127, 7, 0},
	}

	if kroneckerStride != 15 {
		t.Fatalf("Kronecker stride = %d, want 15", kroneckerStride)
	}

	rng := rand.New(rand.NewSource(1715))
	for _, exps := range polys {
		t.Run(fmt.Sprintf("degree_%d", exps[0]), func(t *testing.T) {
			f := polyFromExponents(exps)
			limit := new(big.Int).Lsh(big.NewInt(1), uint(exps[0]))
			dense := new(big.Int).Sub(limit, big.NewInt(1))
			top := new(big.Int).Rsh(new(big.Int).Set(limit), 1)

			check := func(a, b *big.Int) {
				t.Helper()
				origA := new(big.Int).Set(a)
				origB := new(big.Int).Set(b)
				want := gf2Mod(gf2Mul(a, b), f)
				got := gf2SpreadMulFold(a, b, exps)
				if got.Cmp(want) != 0 {
					t.Fatalf("f=%v, a=%x, b=%x: got %x, want %x", exps, a, b, got, want)
				}
				if got.Sign() < 0 || got.BitLen() > exps[0] {
					t.Fatalf("noncanonical residue %x for degree %d", got, exps[0])
				}
				if a.Cmp(origA) != 0 || b.Cmp(origB) != 0 {
					t.Fatal("multiplication mutated an operand")
				}
			}

			edges := []*big.Int{big.NewInt(0), big.NewInt(1), top, dense}
			for _, a := range edges {
				for _, b := range edges {
					check(a, b)
				}
			}

			if exps[0] <= 6 {
				for a := int64(0); a < limit.Int64(); a++ {
					for b := int64(0); b < limit.Int64(); b++ {
						check(big.NewInt(a), big.NewInt(b))
					}
				}
			}

			for i := 0; i < 100; i++ {
				a := new(big.Int).Rand(rng, limit)
				b := new(big.Int).Rand(rng, limit)
				check(a, b)
				check(a, a)
			}
		})
	}
}

func invokeCLI(t *testing.T, input string, args ...string) (int, string, string) {
	t.Helper()
	var stdout, stderr bytes.Buffer
	code := run(args, strings.NewReader(input), &stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

func invokeJSON(t *testing.T, input string, wantCode int, args ...string) report {
	t.Helper()
	args = append([]string{"-spec", "-"}, args...)
	code, out, diag := invokeCLI(t, input, args...)
	if code != wantCode {
		t.Fatalf("exit = %d, want %d; stdout=%q stderr=%q", code, wantCode, out, diag)
	}
	var result report
	if err := json.Unmarshal([]byte(out), &result); err != nil {
		t.Fatalf("invalid report: %v; stdout=%q stderr=%q", err, out, diag)
	}
	if result.OK != (wantCode == 0) {
		t.Fatalf("inconsistent ok field: %+v", result)
	}
	wantHash := fmt.Sprintf("%x", sha256.Sum256([]byte(input)))
	if result.SpecSHA256 != wantHash {
		t.Fatalf("spec hash = %q, want %q", result.SpecSHA256, wantHash)
	}
	return result
}

func TestReducible(t *testing.T) {
	for _, exps := range [][]int{
		{5, 4, 0},
		{6, 0},
		{4, 2, 0},
	} {
		t.Run(fmt.Sprint(exps), func(t *testing.T) {
			if _, err := BuildWitness(exps); !errors.Is(err, ErrReducible) {
				t.Fatalf("BuildWitness(%v): got %v, want ErrReducible", exps, err)
			}

			path := filepath.Join(t.TempDir(), "reducible.lean")
			result := invokeJSON(t, mustJSON(t, testSpec(exps)), 1, "-emit", path)
			if result.Status != "reducible" || result.Error == "" || result.EmittedPath != "" {
				t.Fatalf("unexpected report: %+v", result)
			}
			if _, err := os.Stat(path); !errors.Is(err, os.ErrNotExist) {
				t.Fatalf("unexpected output after failure: %v", err)
			}
		})
	}
}

func mutateInverseHex(t *testing.T, s string) string {
	t.Helper()
	if len(s) == 0 {
		t.Fatal("cannot mutate empty inverse")
	}
	last := len(s) - 1
	replacement := byte('1')
	if s[last] == replacement {
		replacement = '2'
	}
	return s[:last] + string(replacement)
}

func TestInvalidWitness(t *testing.T) {
	exps := []int{6, 1, 0}
	valid := mustWitness(t, exps)
	if len(valid.Inverses) != 2 {
		t.Fatalf("expected two inverses, got %d", len(valid.Inverses))
	}

	tests := []struct {
		name   string
		mutate func(*GF2Witness)
	}{
		{"degree", func(w *GF2Witness) {
			w.Degree++
		}},
		{"inverse", func(w *GF2Witness) {
			w.Inverses[0].InverseHex = mutateInverseHex(t, w.Inverses[0].InverseHex)
		}},
		{"missing_factor", func(w *GF2Witness) {
			w.Inverses = w.Inverses[:1]
		}},
		{"extra_factor", func(w *GF2Witness) {
			extra := w.Inverses[1]
			extra.PrimeFactor = 5
			w.Inverses = append(w.Inverses, extra)
		}},
		{"out_of_order", func(w *GF2Witness) {
			w.Inverses[0], w.Inverses[1] = w.Inverses[1], w.Inverses[0]
		}},
		{"duplicate_factor", func(w *GF2Witness) {
			w.Inverses[1].PrimeFactor = w.Inverses[0].PrimeFactor
		}},
		{"composite_factor", func(w *GF2Witness) {
			w.Inverses[1].PrimeFactor = 6
		}},
		{"wrong_prime", func(w *GF2Witness) {
			w.Inverses[1].PrimeFactor = 5
		}},
		{"empty_inverses", func(w *GF2Witness) {
			w.Inverses = []InverseWitness{}
		}},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			w := cloneWitness(t, valid)
			tc.mutate(w)
			if err := VerifyWitness(exps, w); !errors.Is(err, ErrInvalidWitness) {
				t.Fatalf("got %v, want ErrInvalidWitness", err)
			}

			if tc.name == "inverse" {
				spec := testSpec(exps)
				spec.Polys[0].Witness = w
				path := filepath.Join(t.TempDir(), "rejected.lean")
				result := invokeJSON(t, mustJSON(t, spec), 1, "-emit", path)
				if result.Status != "rejected" || result.Error == "" {
					t.Fatalf("unexpected report: %+v", result)
				}
				if _, err := os.Stat(path); !errors.Is(err, os.ErrNotExist) {
					t.Fatalf("rejected witness produced output: %v", err)
				}
			}
		})
	}

	if err := VerifyWitness(exps, valid); err != nil {
		t.Fatalf("original witness was modified: %v", err)
	}
}

func TestInvalidSpecs(t *testing.T) {
	tests := []struct {
		name string
		raw  string
	}{
		{"empty", ""},
		{"malformed", `{"polys":[`},
		{"null", `null`},
		{"null_polys", `{"polys":null}`},
		{"empty_polys", `{"polys":[]}`},
		{"null_poly", `{"polys":[null]}`},
		{"null_exponents", `{"polys":[{"exponents":null}]}`},
		{"missing_exponents", `{"polys":[{}]}`},
		{"duplicate_field", `{"polys":[],"polys":[{"exponents":[2,1,0]}]}`},
		{"duplicate_nested_field", `{"polys":[{"exponents":[2,1,0],"exponents":[3,1,0]}]}`},
		{"unknown_field", `{"polys":[{"exponents":[2,1,0]}],"unknown":true}`},
		{"unknown_nested_field", `{"polys":[{"exponents":[2,1,0],"unknown":true}]}`},
		{"trailing_json", `{"polys":[{"exponents":[2,1,0]}]} {}`},
		{"ascending", `{"polys":[{"exponents":[0,1,2]}]}`},
		{"unordered", `{"polys":[{"exponents":[5,1,2,0]}]}`},
		{"duplicate_exponent", `{"polys":[{"exponents":[5,2,2,0]}]}`},
		{"missing_constant", `{"polys":[{"exponents":[5,2]}]}`},
		{"degree_one", `{"polys":[{"exponents":[1,0]}]}`},
		{"negative_exponent", `{"polys":[{"exponents":[5,-1,0]}]}`},
		{"fractional_exponent", `{"polys":[{"exponents":[5,1.5,0]}]}`},
		{"oversized_degree", fmt.Sprintf(`{"polys":[{"exponents":[%d,1,0]}]}`, maxDegree+1)},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			code, out, diag := invokeCLI(t, tc.raw, "-spec", "-")
			if code != 2 || diag == "" {
				t.Fatalf("exit=%d stdout=%q stderr=%q", code, out, diag)
			}
		})
	}
}

func TestCLISpecSizeLimit(t *testing.T) {
	raw := `{"polys":[{"exponents":[2,1,0]}]}`
	input := ioLimitTestReader{
		prefix: strings.NewReader(raw),
		left:   maxSpecBytes + 1 - int64(len(raw)),
	}
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-"}, &input, &stdout, &stderr)
	if code != 2 || !strings.Contains(stderr.String(), "exceeds") {
		t.Fatalf("exit=%d stdout=%q stderr=%q", code, stdout.String(), stderr.String())
	}
}

// ioLimitTestReader supplies otherwise valid JSON followed by whitespace.
type ioLimitTestReader struct {
	prefix *strings.Reader
	left   int64
}

func (r *ioLimitTestReader) Read(p []byte) (int, error) {
	if r.prefix.Len() != 0 {
		return r.prefix.Read(p)
	}
	if r.left == 0 {
		return r.prefix.Read(p)
	}
	if int64(len(p)) > r.left {
		p = p[:r.left]
	}
	for i := range p {
		p[i] = ' '
	}
	r.left -= int64(len(p))
	return len(p), nil
}

func TestCLIUsage(t *testing.T) {
	for _, args := range [][]string{
		{},
		{"-spec", "-", "unexpected"},
		{"-spec", "-", "-format", "xml"},
		{"-spec", "-", "-wrapper", "other"},
		{"-spec", "-", "-unknown"},
		{"-spec", filepath.Join(t.TempDir(), "missing.json")},
	} {
		t.Run(strings.Join(args, "_"), func(t *testing.T) {
			code, out, diag := invokeCLI(t, "", args...)
			if code != 2 || diag == "" {
				t.Fatalf("args=%v exit=%d stdout=%q stderr=%q", args, code, out, diag)
			}
		})
	}
}

func TestCLIReports(t *testing.T) {
	spec := testSpec([]int{2, 1, 0}, []int{6, 1, 0}, []int{8, 4, 3, 1, 0})
	witnesses := make([]*GF2Witness, len(spec.Polys))
	for i, poly := range spec.Polys {
		witnesses[i] = mustWitness(t, poly.Exponents)
	}

	raw := mustJSON(t, spec)
	result := invokeJSON(t, raw, 0)
	if result.Status != "certified" || result.PolyCount != 3 || result.TotalInverses != 4 {
		t.Fatalf("unexpected certification report: %+v", result)
	}
	if result.EstimatedLeanBytes != EstimateLeanBytes(spec, witnesses) || result.EstimatedLeanBytes <= 0 {
		t.Fatalf("unexpected Lean size estimate: %+v", result)
	}
	if result.EmittedPath != "" || result.Error != "" {
		t.Fatalf("unexpected optional fields: %+v", result)
	}

	spec.Polys[0].Witness = witnesses[0]
	mixed := invokeJSON(t, mustJSON(t, spec), 0)
	if mixed.Status != "certified" || mixed.TotalInverses != 4 {
		t.Fatalf("unexpected mixed report: %+v", mixed)
	}

	for i := range spec.Polys {
		spec.Polys[i].Witness = witnesses[i]
	}
	verified := invokeJSON(t, mustJSON(t, spec), 0)
	if verified.Status != "verified" || verified.TotalInverses != 4 {
		t.Fatalf("unexpected verification report: %+v", verified)
	}

	code, out, diag := invokeCLI(t, raw, "-spec", "-", "-format", "markdown", "-timing")
	if code != 0 || !strings.Contains(out, "certified") ||
		!strings.Contains(out, "Total inverses: 4") ||
		!strings.Contains(out, result.SpecSHA256) ||
		!strings.Contains(diag, "elapsed:") {
		t.Fatalf("exit=%d stdout=%q stderr=%q", code, out, diag)
	}

	inputPath := filepath.Join(t.TempDir(), "input.json")
	if err := os.WriteFile(inputPath, []byte(raw), 0o600); err != nil {
		t.Fatal(err)
	}
	code, out, diag = invokeCLI(t, "not the input", "-spec", inputPath)
	if code != 0 {
		t.Fatalf("file input: exit=%d stdout=%q stderr=%q", code, out, diag)
	}
	var fromFile report
	if err := json.Unmarshal([]byte(out), &fromFile); err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(fromFile, result) {
		t.Fatalf("file and stdin reports differ: %+v vs %+v", fromFile, result)
	}
}

func TestCLIEmitAtomic(t *testing.T) {
	spec := testSpec([]int{6, 1, 0})
	raw := mustJSON(t, spec)
	witnesses := []*GF2Witness{mustWitness(t, spec.Polys[0].Exponents)}

	for _, wrapper := range []string{"standalone"} {
		t.Run(wrapper, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "certificate.lean")
			args := []string{"-emit", path, "-wrapper", wrapper}
			want, err := EmitLean(spec, witnesses, wrapper)
			if err != nil {
				t.Fatal(err)
			}

			result := invokeJSON(t, raw, 0, args...)
			if result.EmittedPath != path || result.EstimatedLeanBytes != len(want) {
				t.Fatalf("unexpected emission report: %+v", result)
			}

			checkFile := func(want string) {
				t.Helper()
				got, err := os.ReadFile(path)
				if err != nil {
					t.Fatal(err)
				}
				if string(got) != want {
					t.Fatalf("unexpected contents of %s", path)
				}
			}
			checkFile(want)

			const sentinel = "do not overwrite\n"
			if err := os.WriteFile(path, []byte(sentinel), 0o644); err != nil {
				t.Fatal(err)
			}

			noClobber := invokeJSON(t, raw, 1, args...)
			if noClobber.Status != "error" || noClobber.Error == "" || noClobber.EmittedPath != "" {
				t.Fatalf("unexpected no-clobber report: %+v", noClobber)
			}
			checkFile(sentinel)

			forced := invokeJSON(t, raw, 0, append(args, "-force")...)
			if forced.EmittedPath != path {
				t.Fatalf("unexpected forced emission report: %+v", forced)
			}
			checkFile(want)
		})
	}
}

func TestCLIBatchFailureDoesNotPublish(t *testing.T) {
	spec := testSpec([]int{2, 1, 0}, []int{5, 4, 0})
	path := filepath.Join(t.TempDir(), "existing.lean")
	const sentinel = "existing certificate\n"
	if err := os.WriteFile(path, []byte(sentinel), 0o644); err != nil {
		t.Fatal(err)
	}

	result := invokeJSON(t, mustJSON(t, spec), 1, "-emit", path, "-force")
	if result.Status != "reducible" || result.EmittedPath != "" {
		t.Fatalf("unexpected report: %+v", result)
	}
	got, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != sentinel {
		t.Fatal("failed batch replaced existing output")
	}
}

func TestMarkdownEscaping(t *testing.T) {
	var out bytes.Buffer
	err := writeReport(&out, "markdown", report{
		Status:      "error",
		EmittedPath: "[link](bad)`*|<tag>",
		Error:       "failure\n# injected\x1b[31m",
	})
	if err != nil {
		t.Fatal(err)
	}
	for _, unsafe := range []string{"[link](bad)", "<tag>", "\n# injected", "\x1b"} {
		if strings.Contains(out.String(), unsafe) {
			t.Fatalf("unsafe Markdown field %q in %q", unsafe, out.String())
		}
	}
}

func assertLeanSurface(t *testing.T, src string) {
	t.Helper()
	if src == "" {
		t.Fatal("empty Lean source")
	}
	for i := 0; i < len(src); i++ {
		if src[i] >= 0x80 {
			t.Fatalf("non-ASCII byte at offset %d", i)
		}
	}
	for _, forbidden := range []string{`"`, "sorry", "axiom", "native_decide", "Elab.async"} {
		if strings.Contains(src, forbidden) {
			t.Fatalf("forbidden Lean source fragment %q", forbidden)
		}
	}
}

func TestEmitLeanCore(t *testing.T) {
	spec := testSpec(
		[]int{2, 1, 0},
		[]int{3, 1, 0},
		[]int{5, 2, 0},
		[]int{6, 1, 0},
		[]int{8, 4, 3, 1, 0},
		[]int{12, 6, 4, 1, 0},
		findIrreduciblePentanomial(t, 30),
		findIrreduciblePentanomial(t, 60),
	)
	witnesses := make([]*GF2Witness, len(spec.Polys))
	for i, poly := range spec.Polys {
		witnesses[i] = mustWitness(t, poly.Exponents)
	}

	for _, wrapper := range []string{"standalone"} {
		t.Run(wrapper, func(t *testing.T) {
			src, err := EmitLean(spec, witnesses, wrapper)
			if err != nil {
				t.Fatal(err)
			}
			assertLeanSurface(t, src)

			again, err := EmitLean(spec, witnesses, wrapper)
			if err != nil {
				t.Fatal(err)
			}
			if src != again {
				t.Fatal("Lean emission is not deterministic")
			}

			leancore.Verify(t, "GF2Rabin_"+wrapper+".lean", src)
		})
	}
}

func TestLeanRejectsTamperedInverse(t *testing.T) {
	exps := []int{8, 4, 3, 1, 0}
	spec := testSpec(exps)
	w := mustWitness(t, exps)
	if len(w.Inverses) != 1 {
		t.Fatalf("AES polynomial should have one inverse, got %d", len(w.Inverses))
	}

	src, err := EmitLean(spec, []*GF2Witness{w}, "standalone")
	if err != nil {
		t.Fatal(err)
	}
	assertLeanSurface(t, src)

	hex := strings.TrimPrefix(strings.TrimPrefix(w.Inverses[0].InverseHex, "0x"), "0X")
	inverse, ok := new(big.Int).SetString(hex, 16)
	if !ok || inverse.Sign() == 0 {
		t.Fatalf("invalid inverse hex %q", hex)
	}

	literals := regexp.MustCompile(`\b0[xX][0-9a-fA-F]+\b`).FindAllStringIndex(src, -1)
	var target string
	for _, bounds := range literals {
		literal := src[bounds[0]:bounds[1]]
		n, ok := new(big.Int).SetString(literal[2:], 16)
		if ok && n.Cmp(inverse) == 0 {
			target = literal
			break
		}
	}
	if target == "" {
		t.Fatalf("inverse %s is not present as a Lean hex literal", hex)
	}

	replacement := mutateInverseHex(t, target)
	if strings.Count(src, target) != 1 {
		t.Fatalf("expected a unique inverse literal %q", target)
	}
	leancore.Verify(t, "GF2RabinValidInverse.lean", src)
	leancore.AssertTamperRejected(t, src, target, replacement)
}

func TestLeanIsPrimeCertRejectsComposites(t *testing.T) {
	src := leanCore + `theorem test_isPrimeCert_sound :
    isPrimeCert 2 1 = true /\
    isPrimeCert 3 1 = true /\
    isPrimeCert 5 2 = true /\
    isPrimeCert 7 2 = true /\
    isPrimeCert 11 3 = true /\
    isPrimeCert 4 1 = false /\
    isPrimeCert 4 2 = false /\
    isPrimeCert 6 2 = false /\
    isPrimeCert 9 2 = false /\
    isPrimeCert 9 3 = false /\
    isPrimeCert 15 3 = false /\
    isPrimeCert 25 5 = false /\
    isPrimeCert 49 7 = false := by
  decide +kernel
`
	leancore.Verify(t, "GF2RabinPrimeCert.lean", src)
	leancore.AssertTamperRejected(t, src, "isPrimeCert 4 2 = false", "isPrimeCert 4 2 = true")
}
