package main

import (
	"bytes"
	"encoding/json"
	"math"
	"math/big"
	"testing"
)

func TestReferenceLemmaGValues(t *testing.T) {
	t.Parallel()
	b0s := []int{500000, 1000000, 2000000, 3000000, 4000000}
	rep, err := runSweep(35, 80, b0s, 2000)
	if err != nil {
		t.Fatalf("runSweep: %v", err)
	}
	if !rep.LemmaBSamplePass || rep.LemmaBTrials != 2000 {
		t.Fatalf("expected LemmaBSamplePass=true LemmaBTrials=2000, got %v/%d", rep.LemmaBSamplePass, rep.LemmaBTrials)
	}
	want := []struct {
		b0     int
		first0 string
		first1 string
		theta  float64
		m      float64
		c      float64
	}{
		{500000, "30673", "48941", 0.298320, 2.28471, 6.3797},
		{1000000, "48941", "74993", 0.236974, 2.40521, 6.3165},
		{2000000, "74993", "118354", 0.188033, 2.52591, 6.3166},
		{3000000, "98107", "157899", 0.165368, 2.59646, 6.3476},
		{4000000, "118354", "190449", 0.150537, 2.64651, 6.3747},
	}
	if len(rep.Results) != len(want) {
		t.Fatalf("got %d results, want %d", len(rep.Results), len(want))
	}
	for i, tc := range want {
		got := rep.Results[i]
		if got.B0 != tc.b0 || len(got.First) != 2 || got.First[0].M != tc.first0 || got.First[1].M != tc.first1 {
			t.Errorf("B0=%d: got first=%+v, want %s/%s", tc.b0, got.First, tc.first0, tc.first1)
		}
		if math.Abs(got.Theta-tc.theta) > 1e-5 {
			t.Errorf("B0=%d: theta=%.6f, want %.6f", tc.b0, got.Theta, tc.theta)
		}
		if math.Abs(got.M-tc.m) > 1e-4 {
			t.Errorf("B0=%d: M=%.5f, want %.5f", tc.b0, got.M, tc.m)
		}
		if math.Abs(got.C-tc.c) > 5e-4 {
			t.Errorf("B0=%d: C=%.4f, want %.4f", tc.b0, got.C, tc.c)
		}
	}
	if rep.Best == nil || rep.Best.B0 != 1000000 || math.Abs(rep.Best.C-6.316509) > 1e-3 {
		t.Fatalf("unexpected best: %+v", rep.Best)
	}
}

func TestBigLogAccuracy(t *testing.T) {
	t.Parallel()
	for _, s := range []string{"0.1", "0.5", "1", "2", "10", "1e12"} {
		z := parseBF(s)
		got, err := bigLog(z)
		if err != nil {
			t.Fatalf("bigLog(%s): %v", s, err)
		}
		gf, _ := got.Float64()
		zf, _ := z.Float64()
		want := math.Log(zf)
		if math.Abs(gf-want) > 1e-13 {
			t.Errorf("bigLog(%s)=%.15f, want %.15f", s, gf, want)
		}
	}
	if _, err := bigLog(newBF(0)); err == nil {
		t.Errorf("expected error for bigLog(0)")
	}
}

func TestCLIValidationAndSweep(t *testing.T) {
	t.Parallel()
	var out, errBuf bytes.Buffer
	if code := run([]string{"-sweep-k", "30,35", "-b0", "1000000", "-steps", "40", "-lemma-b-trials", "50"}, &out, &errBuf); code != 0 {
		t.Fatalf("sweep failed (%d): %s", code, errBuf.String())
	}
	var rep Report
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatalf("unmarshal: %v", err)
	}
	if len(rep.Results) != 2 || rep.Results[0].K != 30 || rep.Results[1].K != 35 {
		t.Fatalf("unexpected sweep results: %+v", rep.Results)
	}

	for _, bad := range [][]string{
		{"-k", "0"},
		{"-k", "1001"},
		{"-steps", "0"},
		{"-steps", "1"},
		{"-steps", "10001"},
		{"-b0", "100"},
		{"-b0", "1000000,"},
		{"-sweep-k", "0"},
		{"-lemma-b-trials", "0"},
		{"-format", "yaml"},
		{"extra"},
	} {
		out.Reset()
		errBuf.Reset()
		if code := run(bad, &out, &errBuf); code == 0 {
			t.Errorf("expected non-zero exit for %v", bad)
		}
	}

	if smallQOK(1e6, 50000, 1, 35, 1.0, 80) {
		t.Errorf("expected smallQOK to reject empty q range (qInt=1)")
	}
	if smallQOK(1e6, 50000, 100, 35, 1.0, 1) {
		t.Errorf("expected smallQOK to reject steps=1")
	}
	if _, err := mstarV2(big.NewInt(1000000), 35, 1, map[string]*big.Int{}); err == nil {
		t.Errorf("expected mstarV2 to fail closed for steps=1")
	}
	// Borderline q=1 threshold equal to raw (1/30)^2*(m-1) must be rejected under loPad.
	if lowerRiemann(1e6, 50000, 1, 1.0, 35, (1.0/30.0)*(1.0/30.0)*49999.0, 80) {
		t.Errorf("expected lowerRiemann to reject exact unpadded q=1 threshold")
	}
	// Interval upper bound must dominate every integer denominator q in [qLo, qHi].
	qLo, qHi := 2501.0, 2525.0
	qop := qOverPhiRS(2525, 2501)
	for _, tVal := range []float64{0.0005, 0.002, 0.01} {
		ivLt1 := cntUpperBetaLt1Interval(1e8, qLo, qHi, qop, tVal)
		ivBox := cntUpperBetaBoxInterval(1e8, qLo, qHi, qop, tVal, 1.0/16.0, 35.0)
		for q := 2501.0; q <= 2525.0; q++ {
			ptLt1 := cntUpperBetaLt1(1e8, q, 1.0/q, qop, tVal)
			ptBox := cntUpperBetaBox(1e8, q, 1.0/q, qop, tVal, 1.0/16.0, 35.0)
			if ivLt1 < ptLt1 {
				t.Errorf("t=%g q=%g: interval lt1=%g < point=%g", tVal, q, ivLt1, ptLt1)
			}
			if ivBox < ptBox {
				t.Errorf("t=%g q=%g: interval box=%g < point=%g", tVal, q, ivBox, ptBox)
			}
		}
	}
}

func TestCLIMarkdown(t *testing.T) {
	t.Parallel()
	var out, errBuf bytes.Buffer
	if code := run([]string{"-k", "35", "-b0", "1000000", "-steps", "40", "-lemma-b-trials", "50", "-format", "markdown"}, &out, &errBuf); code != 0 {
		t.Fatalf("markdown failed (%d): %s", code, errBuf.String())
	}
}
