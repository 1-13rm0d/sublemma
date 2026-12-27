package main

import (
	"bytes"
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

const affine = `{"mode":"quadratic","dim":2,"q":[["1/2","1"],["1","2"]],"b":["-1","-2"],"c":"2"}`

// With t=x1, this is (x0+x2+t+1)^2 + (t^2-1)^2.
// u=t^4-t^2-1 and the remaining quadratic each take negative values.
const split = `{"mode":"schur_split","n":3,"k":1,"u_coeffs":["-1","0","-1","0","1"],"q_terms":[
 {"coeff":"3","exponents":[0,0,0]}, {"coeff":"2","exponents":[0,1,0]},
 {"coeff":"1","exponents":[2,0,0]}, {"coeff":"1","exponents":[0,0,2]},
 {"coeff":"2","exponents":[1,0,1]}, {"coeff":"2","exponents":[1,1,0]},
 {"coeff":"2","exponents":[0,1,1]}, {"coeff":"2","exponents":[1,0,0]},
 {"coeff":"2","exponents":[0,0,1]}]}`

func fromJSON(t *testing.T, src string) *VerifiedCert {
	t.Helper()
	s, err := decodeSpec(strings.NewReader(src))
	if err != nil {
		t.Fatal(err)
	}
	v, err := Certify(s)
	if err != nil {
		t.Fatal(err)
	}
	return v
}

func TestPositive(t *testing.T) {
	for _, tc := range []struct {
		name, src string
		rank      int
	}{
		{"PD", `{"mode":"quadratic","dim":2,"q":[["2","-1"],["-1","2"]]}`, 2},
		{"empty", `{"mode":"quadratic","dim":0,"q":[]}`, 0},
		{"zero", `{"mode":"quadratic","dim":1,"q":[["0"]],"b":[]}`, 0},
		{"affine", affine, 1}, {"singular", split, 1},
		{"univariate", `{"mode":"schur_split","n":1,"k":0,"u_coeffs":["0","0","1"],"q_terms":[]}`, 0},
		{"mixed", `{"mode":"schur_split","n":2,"k":0,"u_coeffs":["0","0","1/4"],"q_terms":[{"coeff":"1","exponents":[1,1]},{"coeff":"1","exponents":[0,2]}]}`, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			v := fromJSON(t, tc.src)
			if !v.Result.OK || v.Result.Rank != tc.rank {
				t.Fatal(v.Result)
			}
			if tc.src == split && len(upolySub(v.UTilde, upoly{rat(1), rat(0), rat(-2), rat(0), rat(1)})) != 0 {
				t.Fatal(v.UTilde)
			}
			src, err := v.EmitLean()
			if err != nil {
				t.Fatal(err)
			}
			if err := leanlex.LintArtifact(src, leanlex.LintOptions{RequireASCII: true, AllowDataDecls: true}); err != nil {
				t.Fatal(err)
			}
			leancore.Verify(t, "Cert.lean", src)
		})
	}
}

func TestRefutations(t *testing.T) {
	const univ = `{"mode":"schur_split","n":1,"k":0,"q_terms":[],"u_coeffs":`
	const mixed = `{"mode":"schur_split","n":2,"k":1,"u_coeffs":["50"],"q_terms":`
	for _, tc := range []struct{ src, reason, detail string }{
		{`{"mode":"quadratic","dim":2,"q":[["1","2"],["2","1"]],"c":"200"}`, "Q_NOT_PSD", ""},
		{`{"mode":"quadratic","dim":3,"q":[["1","3","1"],["3","1","1"],["1","1","1"]]}`, "Q_NOT_PSD", ""},
		{`{"mode":"quadratic","dim":2,"q":[["0","-1"],["-1","0"]]}`, "Q_NOT_PSD", ""},
		{`{"mode":"quadratic","dim":2,"q":[["1","1"],["1","1"]],"b":["0","1"]}`, "B_NOT_IN_IMAGE_Q", ""},
		{strings.Replace(affine, `"c":"2"`, `"c":"1"`, 1), "CONSTANT_NEGATIVE", ""},
		{`{"mode":"quadratic","dim":0,"q":[],"c":"-1"}`, "CONSTANT_NEGATIVE", ""},
		{mixed + `[{"coeff":"-1","exponents":[2,0]}]}`, "Q_NOT_PSD", ""},
		{mixed + `[{"coeff":"2","exponents":[1,1]}]}`, "A_NOT_IN_IMAGE_Q", ""},
		{mixed + `[{"coeff":"-2","exponents":[1,0]}]}`, "B_NOT_IN_IMAGE_Q", ""},
		{strings.Replace(split, `"3"`, `"2"`, 1), "U_TILDE_NOT_NONNEG", "ODD_MULTIPLICITY_REAL_ROOT"},
		{univ + `["10000000000000000000","0","0","1"]}`, "U_TILDE_NOT_NONNEG", "ODD_DEGREE"},
		{univ + `["20","0","-1/3"]}`, "U_TILDE_NOT_NONNEG", "NEGATIVE_LEADING_COEFF"},
		{univ + `["1/5000","-3/100","1"]}`, "U_TILDE_NOT_NONNEG", "ODD_MULTIPLICITY_REAL_ROOT"},
		{univ + `["0","-1","1"]}`, "U_TILDE_NOT_NONNEG", "ODD_MULTIPLICITY_REAL_ROOT"},
	} {
		s, err := decodeSpec(strings.NewReader(tc.src))
		if err != nil {
			t.Fatal(err)
		}
		v, err := Certify(s)
		if err != nil {
			t.Fatal(err)
		}
		r := v.Result
		if r.OK || r.Reason != tc.reason || r.Detail != tc.detail || len(r.Witness) != max(s.N, s.Dim) {
			t.Fatal(tc.src, r)
		}
		w := zeros(len(r.Witness))
		for i, str := range r.Witness {
			if _, ok := w[i].SetString(str); !ok {
				t.Fatal(str)
			}
		}
		if x := s.original(w); x.Sign() >= 0 || x.RatString() != r.WitnessValue {
			t.Fatal(r)
		}
		if _, err := v.EmitLean(); err == nil {
			t.Fatal("emitted refutation")
		}
	}
}

func TestMalformed(t *testing.T) {
	const q = `{"mode":"quadratic","dim":1,"q":[["1"]],`
	const schur = `{"mode":"schur_split","n":1,"k":0,"u_coeffs":[],"q_terms":[{"coeff":"1","exponents":[`
	for _, src := range []string{
		`{}`, `{"mode":"quadratic","q":[]}`, `{"mode":"quadratic","dim":257,"q":[]}`,
		`{"mode":"quadratic","dim":2,"q":[["0","1"],["0","1"]]}`,
		q + `"b":["1","2"]}`, q + `"k":0}`, q + `"bad":1}`, q + `"dim":1}`, q + `"Dim":2}`, q + `"b":[null]}`, q + `"c":null}`,
		q + `"c":0.1}`, q + `"c":"01"}`, q + `"c":"1/0"}`, q + `"c":"1.2"}`, q + `"c":""}`, q + `"c":"` + strings.Repeat("1", 257) + `"}`,
		q + `"namespace":"A..B"}`, q + `"theorem":"by"}`, q + `"theorem":"a.b"}`,
		schur + `-1]}]}`, schur + `3]}]}`, schur + `9223372036854775807]}]}`,
		strings.Replace(split, `"k":1`, `"k":3`, 1), strings.Replace(split, `"n":3`, `"n":0`, 1),
		strings.Replace(split, `"k":1,`, "", 1), strings.Replace(split, `"coeff"`, `"Coeff"`, 1),
	} {
		var out, stderr bytes.Buffer
		if run([]string{"-spec", "-"}, strings.NewReader(src), &out, &stderr) != 2 || out.Len() != 0 {
			t.Fatal(src, out.String(), stderr.String())
		}
		if src == schur+`3]}]}` && !strings.Contains(stderr.String(), "Q_DEGREE_EXCEEDS_2") {
			t.Fatal(stderr.String())
		}
	}
}

func TestCLI(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "spec")
	dst := filepath.Join(dir, "Result.lean")
	if err := os.WriteFile(path, []byte(affine), 0600); err != nil {
		t.Fatal(err)
	}
	var out, stderr bytes.Buffer
	invoke := func(code int, input string, args ...string) {
		t.Helper()
		out.Reset()
		stderr.Reset()
		if got := run(args, strings.NewReader(input), &out, &stderr); got != code {
			t.Fatalf("exit %d: %s %s", got, out.String(), stderr.String())
		}
	}
	invoke(2, "")
	invoke(2, affine, "-spec", "-", "-format", "bad")
	invoke(2, "", "-spec", path, "-emit", path)
	if b, err := os.ReadFile(path); err != nil || string(b) != affine {
		t.Fatal("input clobbered")
	}
	neg := strings.Replace(affine, `"c":"2"`, `"c":"0"`, 1)
	invoke(1, neg, "-spec", "-", "-emit", dst)
	var res Result
	if json.Unmarshal(out.Bytes(), &res) != nil || res.OK || res.WitnessValue != "-2" || stderr.Len() == 0 {
		t.Fatal(out.String())
	}
	if _, err := os.Stat(dst); !os.IsNotExist(err) {
		t.Fatal(err)
	}
	invoke(1, neg, "-spec", "-", "-format", "text")
	if !strings.Contains(out.String(), "value=-2") {
		t.Fatal(out.String())
	}
	invoke(0, "", "-spec", path, "-emit", dst)
	if err := json.Unmarshal(out.Bytes(), &res); err != nil || !res.OK || res.EmittedPath != dst {
		t.Fatal(out.String())
	}
	if b, err := os.ReadFile(dst); err != nil || len(b) != res.EmittedBytes {
		t.Fatal(err)
	}
	invoke(2, "", "-spec", path, "-emit", dst)
}

func TestBounds(t *testing.T) {
	s := Spec{Mode: "schur_split", N: maxDim + 1, K: maxDim, UCoeffs: make([]string, maxDeg+1)}
	for i := range s.UCoeffs {
		s.UCoeffs[i] = "0"
	}
	s.UCoeffs[maxDeg] = strings.Repeat("9", maxRatLen)
	if _, err := s.prepare(); err != nil {
		t.Fatal(err)
	}
	s.UCoeffs = append(s.UCoeffs, "1")
	if _, err := s.prepare(); err == nil {
		t.Fatal("degree overflow")
	}
	s.UCoeffs = nil
	s.QTerms = make([]TermSpec, maxTerms+1)
	if _, err := s.prepare(); err == nil {
		t.Fatal("term overflow")
	}
	if _, err := decodeSpec(strings.NewReader(affine + strings.Repeat(" ", maxSpecBytes))); err == nil {
		t.Fatal("oversized JSON")
	}
}

func TestAliasedStdin(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "spec")
	if err := os.WriteFile(path, []byte(affine), 0600); err != nil {
		t.Fatal(err)
	}
	f, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	alias := filepath.Join(dir, "alias")
	if err := os.Link(path, alias); err != nil {
		t.Fatal(err)
	}
	var out, stderr bytes.Buffer
	if run([]string{"-spec", "-", "-emit", alias}, f, &out, &stderr) != 2 || out.Len() != 0 {
		t.Fatal(stderr.String())
	}
	if b, err := os.ReadFile(alias); err != nil || string(b) != affine {
		t.Fatal("alias clobbered")
	}
}

func TestLeanNames(t *testing.T) {
	for _, name := range []string{"Type", "Prop", "calc", "exists", "include_str", "by_elab", "_root_", "sorryAx", "admit", "native_decide"} {
		for _, s := range []Spec{{Mode: "quadratic", Theorem: name}, {Mode: "quadratic", Namespace: "Example." + name}} {
			if _, err := Certify(s); err == nil {
				t.Fatalf("accepted reserved name %q", name)
			}
		}
	}
	v := fromJSON(t, `{"mode":"quadratic","namespace":"Example.SOS","theorem":"positive'","dim":0,"q":[]}`)
	src, err := v.EmitLean()
	if err != nil {
		t.Fatal(err)
	}
	leancore.Verify(t, "Custom.lean", src)
}

func TestSingularNullDirectionRegression2764(t *testing.T) {
	// Regression from m66se/mathematical#2764:
	// p_d(t, u, v) = (u + 2v + t)^2 + (t - 1)^2 + d*v for d in {0, 1}.
	// Both share singular PSD Q = [[1, 2], [2, 4]] with null direction (2, -1).
	baseTerms := []TermSpec{
		{Exponents: []int{2, 0, 0}, Coeff: "1"},
		{Exponents: []int{0, 2, 0}, Coeff: "1"},
		{Exponents: []int{0, 0, 2}, Coeff: "4"},
		{Exponents: []int{1, 1, 0}, Coeff: "2"},
		{Exponents: []int{1, 0, 1}, Coeff: "4"},
		{Exponents: []int{0, 1, 1}, Coeff: "4"},
	}
	spec0 := Spec{
		Mode:    "schur_split",
		N:       3,
		K:       0,
		UCoeffs: []string{"1", "-2", "1"},
		QTerms:  baseTerms,
	}
	v0, err := Certify(spec0)
	if err != nil {
		t.Fatalf("d=0 Certify failed: %v", err)
	}
	if !v0.Result.OK || v0.Result.Rank != 1 {
		t.Fatalf("d=0 want OK rank=1, got %+v", v0.Result)
	}
	// Verify p_0 attains 0 at (t, u, v) = (1, -1, 0).
	if val := spec0.original([]*big.Rat{rat(1), rat(-1), rat(0)}); val.Sign() != 0 {
		t.Fatalf("p_0(1, -1, 0) = %s, want 0", val.RatString())
	}
	src0, err := v0.EmitLean()
	if err != nil {
		t.Fatalf("d=0 EmitLean failed: %v", err)
	}
	leancore.Verify(t, "Regression2764.lean", src0)
	// Tamper control: altering linear v-coefficient b from 0 (d=0) to nonzero (d>0) must fail kernel check.
	leancore.NewTamperGroup(src0).AssertRejected(t, "def b : List Int := [0, 0]", "def b : List Int := [0, 1]")

	// d = 1: linear null-direction term v makes p_1 unbounded below.
	spec1 := Spec{
		Mode:    "schur_split",
		N:       3,
		K:       0,
		UCoeffs: []string{"1", "-2", "1"},
		QTerms:  append(append([]TermSpec(nil), baseTerms...), TermSpec{Exponents: []int{0, 0, 1}, Coeff: "1"}),
	}
	v1, err := Certify(spec1)
	if err != nil {
		t.Fatalf("d=1 Certify returned unexpected error: %v", err)
	}
	if v1.Result.OK || v1.Result.Reason != "B_NOT_IN_IMAGE_Q" || len(v1.Result.Witness) != 3 {
		t.Fatalf("d=1 want B_NOT_IN_IMAGE_Q refutation witness, got %+v", v1.Result)
	}
	wv, ok := new(big.Rat).SetString(v1.Result.WitnessValue)
	if !ok || wv.Sign() >= 0 {
		t.Fatalf("d=1 witness value %q not negative", v1.Result.WitnessValue)
	}
}
