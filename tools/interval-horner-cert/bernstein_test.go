package main

import (
	"bytes"
	"encoding/json"
	"math/big"
	"path/filepath"
	"strings"
	"testing"
)

const bernsteinExampleSpec = `{
  "id": "example_bernstein",
  "mode": "bernstein_positivity",
  "relation": ">",
  "coeffs": ["1", "1"],
  "bernstein_domain": {"lower": "0", "upper": "2"},
  "subintervals": [
    {"lower": "0", "upper": "1"},
    {"lower": "1", "upper": "2"}
  ]
}`

func TestBernsteinPositivityVerifiedAndPolynomials(t *testing.T) {
	t.Parallel()

	// Construct four degree 3..5 rational polynomials via exact convolution.
	type poly []*big.Rat
	constant := func(n, d int64) poly { return poly{big.NewRat(n, d)} }
	zeros := func(n int) poly {
		r := make(poly, n)
		for i := range r {
			r[i] = new(big.Rat)
		}
		return r
	}
	add := func(a, b poly) poly {
		r := zeros(max(len(a), len(b)))
		for i, v := range a {
			r[i].Set(v)
		}
		for i, v := range b {
			r[i].Add(r[i], v)
		}
		return r
	}
	mul := func(a, b poly) poly {
		r := zeros(len(a) + len(b) - 1)
		for i, x := range a {
			for j, y := range b {
				r[i+j].Add(r[i+j], new(big.Rat).Mul(x, y))
			}
		}
		return r
	}
	sub := func(a, b poly) poly { return add(a, mul(constant(-1, 1), b)) }

	s, one, p := constant(13, 20), constant(1, 1), poly{big.NewRat(0, 1), big.NewRat(1, 1)}
	a := poly{one[0], big.NewRat(-1, 3), big.NewRat(1, 12)}
	z := sub(one, p)
	r := add(one, mul(constant(29, 50), mul(z, poly{one[0], big.NewRat(1, 2), big.NewRat(1, 6)})))
	e, term := one, one
	for j := int64(1); j <= 4; j++ {
		term = mul(mul(term, z), constant(1, j))
		e = add(e, term)
	}
	pr := mul(p, r)
	third := sub(mul(constant(77, 1000), mul(sub(add(s, s), p), e)), mul(p, sub(a, pr)))

	for _, tc := range []struct {
		name   string
		coeff  poly
		degree int
		ends   []string
	}{
		{"deg3", sub(mul(s, r), a), 3, []string{"0", "13/20"}},
		{"deg4_a", sub(pr, a), 4, []string{"13/20", "1"}},
		{"deg5_split", third, 5, []string{"0", "2/5", "13/20"}},
		{"deg4_b", sub(sub(pr, a), constant(11, 200)), 4, []string{"7/10", "1"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			coeffs := make([]string, len(tc.coeff))
			for i, c := range tc.coeff {
				coeffs[i] = c.RatString()
			}
			var subs []BernsteinSubintervalSpec
			for i := 1; i < len(tc.ends); i++ {
				subs = append(subs, BernsteinSubintervalSpec{Lower: tc.ends[i-1], Upper: tc.ends[i]})
			}
			deg := tc.degree
			spec := Spec{
				ID:              "poly_" + tc.name,
				Mode:            modeBernsteinPositivity,
				Relation:        ">",
				Degree:          &deg,
				Coeffs:          coeffs,
				BernsteinDomain: &BernsteinDomainSpec{Lower: tc.ends[0], Upper: tc.ends[len(tc.ends)-1]},
				Subintervals:    subs,
			}
			raw, err := json.Marshal(spec)
			if err != nil {
				t.Fatal(err)
			}
			var stdout, stderr bytes.Buffer
			code := run([]string{"-spec", "-"}, bytes.NewReader(raw), &stdout, &stderr)
			if code != 0 {
				t.Fatalf("run exited %d: stderr=%s stdout=%s", code, stderr.String(), stdout.String())
			}
			var res CertResult
			if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
				t.Fatalf("unmarshal result: %v", err)
			}
			if !res.OK || !res.CoverageOK || res.VerifiedCount != len(subs) || res.Degree == nil || *res.Degree != tc.degree {
				t.Fatalf("unexpected result: %+v", res)
			}
			for _, row := range res.BernsteinSubintervals {
				if !row.OK || len(row.BernsteinCoeffs) != tc.degree+1 {
					t.Fatalf("bad row: %+v", row)
				}
			}
		})
	}
}

func TestBernsteinPositivityControlsAndErrors(t *testing.T) {
	t.Parallel()

	// Non-strict >= passes when a boundary Bernstein coefficient is exactly 0 (P(x) = x on [0, 1]).
	{
		raw := `{"id":"ge_zero","mode":"bernstein_positivity","relation":">=","coeffs":["0","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1","bernstein_coeffs":["0","1"]}]}`
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-", "-format", "text"}, strings.NewReader(raw), &stdout, &stderr); code != 0 {
			t.Fatalf("expected >= 0 to pass, got code=%d stderr=%s", code, stderr.String())
		}
		if !strings.Contains(stdout.String(), "verified=1/1") {
			t.Fatalf("unexpected text output: %s", stdout.String())
		}
	}

	// Strict > is inconclusive (exit 1) when minimum Bernstein coefficient is 0.
	{
		raw := `{"id":"gt_zero","mode":"bernstein_positivity","relation":">","coeffs":["0","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1"}]}`
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-"}, strings.NewReader(raw), &stdout, &stderr); code != 1 {
			t.Fatalf("expected inconclusive exit 1, got %d stdout=%s stderr=%s", code, stdout.String(), stderr.String())
		}
		var res CertResult
		if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
			t.Fatalf("expected JSON report on inconclusive run: %v", err)
		}
		if res.OK || res.VerifiedCount != 0 || res.MinBernsteinCoeff != "0" {
			t.Fatalf("unexpected inconclusive result: %+v", res)
		}
	}

	// -emit must fail closed with exit 2 in bernstein_positivity mode.
	{
		outPath := filepath.Join(t.TempDir(), "Out.lean")
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-", "-emit", outPath}, strings.NewReader(bernsteinExampleSpec), &stdout, &stderr); code != 2 {
			t.Fatalf("expected exit 2 for -emit in bernstein_positivity mode, got %d stderr=%s", code, stderr.String())
		}
	}

	// Negative controls: rejected specs must exit 1.
	badSpecs := []struct {
		name string
		raw  string
	}{
		{"tampered_bernstein_coeff", `{"id":"bad","mode":"bernstein_positivity","relation":">","coeffs":["1","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1","bernstein_coeffs":["1","3"]}]}`},
		{"coverage_gap", `{"id":"gap","mode":"bernstein_positivity","relation":">","coeffs":["1","1"],"bernstein_domain":{"lower":"0","upper":"2"},"subintervals":[{"lower":"0","upper":"1"},{"lower":"3/2","upper":"2"}]}`},
		{"zero_leading_coeff", `{"id":"lead0","mode":"bernstein_positivity","relation":">","coeffs":["1","0"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1"}]}`},
		{"degree_mismatch", `{"id":"deg","mode":"bernstein_positivity","relation":">","degree":2,"coeffs":["1","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1"}]}`},
		{"mixed_horner_field", `{"id":"mix","mode":"bernstein_positivity","scale":"10","relation":">","coeffs":["1","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1"}]}`},
		{"mixed_empty_horner_slice", `{"id":"mix_empty","mode":"bernstein_positivity","horner_coeffs":[],"relation":">","coeffs":["1","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1"}]}`},
		{"mixed_lean_namespace", `{"id":"mix_ns","mode":"bernstein_positivity","namespace":"Foo","relation":">","coeffs":["1","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1"}]}`},
		{"horner_with_empty_bernstein_coeffs", `{"id":"h_mix","scale":"10","domain":{"q":["0","10"]},"horner_coeffs":["10"],"sense":"ge","target":"0","coeffs":[]}`},
		{"bad_relation", `{"id":"rel","mode":"bernstein_positivity","relation":"<","coeffs":["1","1"],"bernstein_domain":{"lower":"0","upper":"1"},"subintervals":[{"lower":"0","upper":"1"}]}`},
	}
	for _, tc := range badSpecs {
		t.Run(tc.name, func(t *testing.T) {
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-"}, strings.NewReader(tc.raw), &stdout, &stderr); code != 1 {
				t.Fatalf("%s: expected exit 1, got %d stdout=%s stderr=%s", tc.name, code, stdout.String(), stderr.String())
			}
		})
	}

	// Workload cap: len(subintervals)*(degree+1)^2 > 500_000 must be rejected.
	{
		coeffs := make([]string, 65) // degree 64 -> (d+1)^2 = 4225
		for i := range coeffs {
			coeffs[i] = "1"
		}
		subs := make([]BernsteinSubintervalSpec, 120) // 120 * 4225 = 507,000 > 500,000
		for i := range subs {
			subs[i] = BernsteinSubintervalSpec{
				Lower: big.NewRat(int64(i), 120).RatString(),
				Upper: big.NewRat(int64(i+1), 120).RatString(),
			}
		}
		spec := Spec{
			ID:              "overwork",
			Mode:            modeBernsteinPositivity,
			Relation:        ">",
			Coeffs:          coeffs,
			BernsteinDomain: &BernsteinDomainSpec{Lower: "0", Upper: "1"},
			Subintervals:    subs,
		}
		if _, err := VerifyBernstein(spec); err == nil || !strings.Contains(err.Error(), "workload") {
			t.Fatalf("expected workload cap error, got %v", err)
		}
	}
}
