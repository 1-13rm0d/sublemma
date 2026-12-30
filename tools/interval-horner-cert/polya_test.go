package main

import (
	"fmt"
	"math"
	"strings"
	"testing"
)

func binaryForm(cs ...string) Spec {
	d := len(cs) - 1
	s := Spec{Mode: modePolya, PolyaNumVars: 2, PolyaDegree: &d}
	for i, c := range cs {
		s.PolyaTerms = append(s.PolyaTerms, PolyaTerm{[]int{i, d - i}, c})
	}
	return s
}

func quadratic() Spec { s := binaryForm("6/5", "-8/5", "6/5"); s.PolyaLambda = ptr("1/5"); return s }

func TestPolyaThreshold(t *testing.T) {
	s := quadratic()
	r := certified(t, s)
	if r.L != "6/5" || r.Threshold != "4" || r.RecommendedN != "5" || *r.ElevationN != 5 || r.MinElevatedCoeff != "6/5" {
		t.Fatal(r)
	}
	s.PolyaElevationN = ptr(5)
	certified(t, s)
	s.PolyaElevationN = ptr(2)
	rejected(t, s, "positivity")
	s.PolyaElevationN = nil
	s.PolyaMaxElevation = ptr(4)
	rejected(t, s, "positivity")
	s.Relation = ">="
	if *certified(t, s).ElevationN != 3 {
		t.Fatal("not minimal")
	}
	s.PolyaTerms = nil
	s.Coeffs = []string{"6/5", "-4", "4"}
	if *certified(t, s).ElevationN != 3 {
		t.Fatal("homogenization mismatch")
	}
	s = binaryForm("0", "1")
	s.Relation = ">="
	certified(t, s)
	s = binaryForm("2")
	s.PolyaLambda = ptr("1")
	r = certified(t, s)
	if r.BernsteinErrSimple != "0" || r.MaxBernsteinGridError != "0" {
		t.Fatal(r)
	}
}

func TestPolyaGrid(t *testing.T) {
	for _, k := range []int{4, 8, 16, 24} {
		s := binaryForm("1", "2", "-2", "1")
		s.PolyaElevationN = ptr(k - 3)
		r, e := verifyExact(s)
		if e != nil || r.OK != (k > 4) {
			t.Fatal(k, e, r)
		}
		exact := quotient(integer(2*(3*k-2)), integer(k*k))
		if exact.RatString() != r.BernsteinErrExact || quotient(integer(6), integer(k)).RatString() != r.BernsteinErrSimple || rational(r.MaxBernsteinGridError).Cmp(exact) > 0 {
			t.Fatal(k, r)
		}
	}
	for N := 0; N <= 15; N++ {
		s := binaryForm("1/4", "-1/2", "1/4")
		s.PolyaElevationN = &N
		r, e := verifyExact(s)
		k := N + 2
		if e != nil || r.OK || len(r.BernsteinCoeffs) != k+1 {
			t.Fatal(k, r, e)
		}
		if k%2 == 0 && r.BernsteinCoeffs[k/2] != fmt.Sprintf("-1/%d", 4*(k-1)) {
			t.Fatal(k, r)
		}
	}
}

func TestPolyaSimplex(t *testing.T) {
	s := Spec{Mode: modePolya, PolyaNumVars: 3, PolyaDegree: ptr(2), PolyaTerms: []PolyaTerm{
		{[]int{2, 0, 0}, "1"}, {[]int{0, 2, 0}, "1"}, {[]int{0, 0, 2}, "1"}, {[]int{1, 1, 0}, "-1/2"}, {[]int{1, 0, 1}, "1"}, {[]int{0, 1, 1}, "1"}}}
	r := certified(t, s)
	if *r.ElevationN != 1 || len(r.ElevatedTerms) != 10 {
		t.Fatal(r)
	}
}

func TestPolyaReplay(t *testing.T) {
	s := quadratic()
	r := certified(t, s)
	s.PolyaElevationN = r.ElevationN
	s.PolyaElevatedTerms = r.ElevatedTerms
	s.PolyaBernsteinCoeffs = r.BernsteinCoeffs
	certified(t, s)
	for _, mutate := range []func(*Spec){
		func(v *Spec) { v.PolyaElevatedTerms[0].Coeff = "2" },
		func(v *Spec) { v.PolyaElevatedTerms = v.PolyaElevatedTerms[1:] },
		func(v *Spec) { v.PolyaElevatedTerms = append(v.PolyaElevatedTerms, v.PolyaElevatedTerms[0]) },
		func(v *Spec) { v.PolyaBernsteinCoeffs[1] = "42" },
		func(v *Spec) { v.PolyaBernsteinCoeffs = []string{} },
		func(v *Spec) { v.PolyaTerms[0].Exps[0] = 1 },
		func(v *Spec) { v.PolyaTerms[0].Exps[1] = math.MaxInt },
		func(v *Spec) { v.PolyaDegree = ptr(17) }, func(v *Spec) { v.PolyaNumVars = 7 },
		func(v *Spec) { v.PolyaElevationN = ptr(65) }, func(v *Spec) { v.PolyaElevationN = ptr(-1) },
		func(v *Spec) { v.PolyaLambda = ptr("0") }, func(v *Spec) { v.Coeffs = []string{"1"} },
		func(v *Spec) { v.PolyaNumVars = 6; v.PolyaDegree = ptr(16) },
	} {
		v := roundSpec(t, s)
		mutate(&v)
		rejected(t, v, "")
	}
}

func TestModePresence(t *testing.T) {
	for _, raw := range []string{
		`{"mode":"polya_bernstein","taylor_domain":{}}`,
		`{"mode":"taylor_positivity","polya_num_vars":0}`,
		`{"mode":"bernstein_positivity","polya_terms":[]}`,
		`{"mode":"taylor_positivity","strict":false}`,
		`{"mode":"taylor_positivity","\u017Ftrict":false,"taylor_domain":{"x":["0","1"]},"taylor_dag":[{"op":"const","value":"1"}]}`,
		`{"mode":"taylor_positivity","\u017Fcale":""}`,
		`{"mode":"polya_bernstein","\u017Fubintervals":[]}`,
		`{"terms":[],"\u017Feed":""}`,
		`{"mode":"polya_bernstein","coeffs":[],"subintervals":[]}`,
		`{"horner_coeffs":["1"],"taylor_dag":[]}`,
		`{"terms":[],"polya_degree":0}`,
		`{"terms":[],"horner_coeffs":[]}`,
	} {
		s, e := decodeSpec(strings.NewReader(raw))
		if e != nil || checkFields(s) == nil {
			t.Fatal(raw, e)
		}
	}
}

func TestPolyaIndependentClaims(t *testing.T) {
	s := quadratic()
	r := certified(t, s)
	s.PolyaBernsteinCoeffs = r.BernsteinCoeffs
	certified(t, s)
	s.PolyaBernsteinCoeffs = nil
	s.PolyaElevatedTerms = r.ElevatedTerms
	certified(t, s)
	s.PolyaElevatedTerms = nil
	s.PolyaLambda = ptr("1/" + strings.Repeat("9", 100))
	// The exact recommendation exceeds machine range. Search starts at zero.
	if *certified(t, s).ElevationN != 5 {
		t.Fatal("unexpected elevation")
	}
	s.PolyaTerms[0].Coeff = strings.Repeat("9", 1300)
	rejected(t, s, "rational")
}
