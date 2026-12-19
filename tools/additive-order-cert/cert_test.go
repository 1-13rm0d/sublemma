package main

import (
	"bytes"
	"encoding/json"
	"math"
	"strings"
	"testing"
)

func TestEvalWeightsKnownWitnesses(t *testing.T) {
	cases := []struct {
		name    string
		w       []int64
		wantF   int
		wantGap int64
	}{
		{"k1", []int64{1}, 1, 1},
		{"k5", []int64{4, 8, 11, 14, 16}, 13, 1},
		{"k6", []int64{10, 17, 22, 34, 42, 48}, 22, 1},
		{"k7", []int64{77, 127, 158, 258, 321, 358, 383}, 38, 2},
		{"k8", []int64{86, 172, 217, 287, 318, 333, 342, 351}, 62, 1},
		{"k9", []int64{8668, 11390, 15777, 16140, 17575, 19489, 21603, 22601, 23715}, 101, 6},
		{"k10", []int64{3683, 4318, 5806, 6357, 6874, 7386, 7760, 8184, 8635, 8957}, 165, 2},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := EvalWeights(tc.w)
			if err != nil {
				t.Fatalf("EvalWeights failed: %v", err)
			}
			if res.F != tc.wantF {
				t.Fatalf("got F=%d, want %d", res.F, tc.wantF)
			}
			if res.MinGap != tc.wantGap {
				t.Fatalf("got min_gap=%d, want %d", res.MinGap, tc.wantGap)
			}
		})
	}
}

func TestEvalWeightsNegativeControls(t *testing.T) {
	tooBig := make([]int64, MaxWeightDim+1)
	for i := range tooBig {
		tooBig[i] = int64(i + 1)
	}
	bad := []struct {
		name string
		w    []int64
	}{
		{"empty", nil},
		{"too_large_dim", tooBig},
		{"zero_weight", []int64{0, 1}},
		{"neg_weight", []int64{-1, 2}},
		{"tied_sums", []int64{1, 2, 3}},
		{"overflow", []int64{math.MaxInt64, 1}},
	}
	for _, tc := range bad {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := EvalWeights(tc.w); err == nil {
				t.Fatalf("expected error for %s, got nil", tc.name)
			}
		})
	}
}

func TestEvalAmplificationWitnesses(t *testing.T) {
	cases := []struct {
		name     string
		a        []int64
		eps      []int64
		wantL    int
		wantCIn  int
		wantCBt  int
		wantBoth int
	}{
		{"m2", []int64{1, 1}, []int64{0, 1}, 2, 1, 1, 2},
		{"m3", []int64{1, 1, 2}, []int64{0, 1, -1}, 3, 2, 2, 4},
		{
			"m9",
			[]int64{21, 24, 42, 20, 46, 33, 38, 40, 10},
			[]int64{-384044, -343245, 380788, -31868, -13218, 35279, -344830, 19117, 44981},
			45, 31, 34, 65,
		},
		{
			"m10",
			[]int64{43, 34, 64, 78, 58, 70, 60, 86, 3, 62},
			[]int64{-10570083, 412430, -846675, 16096696, -4814562, -13379251, -10105872, 2390542, 10055514, 8065476},
			72, 48, 55, 103,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := EvalAmplification(tc.a, tc.eps)
			if err != nil {
				t.Fatalf("EvalAmplification failed: %v", err)
			}
			if res.L != tc.wantL || res.CIn != tc.wantCIn || res.CBt != tc.wantCBt || res.C != tc.wantBoth {
				t.Fatalf("got (%d,%d,%d,%d), want (%d,%d,%d,%d)",
					res.L, res.CIn, res.CBt, res.C, tc.wantL, tc.wantCIn, tc.wantCBt, tc.wantBoth)
			}
		})
	}
}

func TestEvalAmplificationNegativeControls(t *testing.T) {
	tooBigA := make([]int64, MaxAmpDim+1)
	tooBigE := make([]int64, MaxAmpDim+1)
	for i := range tooBigA {
		tooBigA[i] = int64(i + 1)
		tooBigE[i] = int64(i)
	}
	cases := []struct {
		name string
		a    []int64
		eps  []int64
	}{
		{"tied_eps", []int64{1, 1}, []int64{0, 0}},
		{"length_mismatch", []int64{1, 2}, []int64{0}},
		{"non_positive_a", []int64{0, 1}, []int64{0, 1}},
		{"a_overflow", []int64{math.MaxInt64, 1}, []int64{0, 1}},
		{"pos_eps_overflow", []int64{1, 2}, []int64{math.MaxInt64, 1}},
		{"neg_eps_overflow", []int64{1, 2}, []int64{math.MinInt64, -1}},
		{"too_large_dim", tooBigA, tooBigE},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := EvalAmplification(tc.a, tc.eps); err == nil {
				t.Fatalf("expected error for %s, got nil", tc.name)
			}
		})
	}
}

func TestBinaryAmplifierFormulaAndBounds(t *testing.T) {
	for n := 1; n <= 10; n++ {
		a, eps, _, err := BuildBinaryAmplifier(n)
		if err != nil {
			t.Fatalf("n=%d BuildBinaryAmplifier failed: %v", n, err)
		}
		res, err := EvalAmplification(a, eps)
		if err != nil {
			t.Fatalf("n=%d EvalAmplification failed: %v", n, err)
		}
		want := 2 * int(Fib(n+1).Int64())
		if n%2 == 1 {
			want++
		}
		if res.L != want {
			t.Fatalf("n=%d got L=%d, want %d", n, res.L, want)
		}
	}
	// Valid upper boundary n=18 must construct cleanly
	if _, _, _, err := BuildBinaryAmplifier(MaxAmpDim - 2); err != nil {
		t.Fatalf("n=%d should be valid: %v", MaxAmpDim-2, err)
	}
	// Invalid and overflowing boundaries must be rejected with range errors
	for _, badN := range []int{0, -1, MaxAmpDim - 1, math.MaxInt - 1, math.MaxInt} {
		if _, _, _, err := BuildBinaryAmplifier(badN); err == nil || !strings.Contains(err.Error(), "out of range") {
			t.Fatalf("expected out-of-range error for n=%d, got %v", badN, err)
		}
	}
}

func TestEnumerateAdditiveMatchesKnownAndBounds(t *testing.T) {
	cases := []struct {
		k         int
		target    int
		useIS     bool
		wantFound uint64
		wantMaxF  int
	}{
		{2, 0, true, 1, 2},
		{3, 0, true, 2, 4},
		{4, 0, true, 14, 7},
		{5, 0, true, 546, 13},
		{6, 22, false, 124, 22},
		{6, 22, true, 124, 22},
		{6, 23, false, 0, 0},
		{6, 23, true, 0, 0},
		// Exercises k=7 128-bit upper word and cross-64-bit shifts (465 nodes)
		{7, 64, true, 0, 0},
	}
	for _, tc := range cases {
		res, err := EnumerateAdditive(tc.k, tc.target, tc.useIS)
		if err != nil {
			t.Fatalf("k=%d T=%d useIS=%v error: %v", tc.k, tc.target, tc.useIS, err)
		}
		if res.Found != tc.wantFound || res.MaxF != tc.wantMaxF {
			t.Fatalf("k=%d T=%d useIS=%v got (found=%d, maxF=%d), want (%d, %d)",
				tc.k, tc.target, tc.useIS, res.Found, res.MaxF, tc.wantFound, tc.wantMaxF)
		}
		if tc.k == 7 && tc.target == 64 && res.Nodes != 465 {
			t.Fatalf("k=7 T=64 got nodes=%d, want 465", res.Nodes)
		}
	}
	for _, bad := range [][2]int{{1, 0}, {8, 0}, {6, -1}} {
		if _, err := EnumerateAdditive(bad[0], bad[1], true); err == nil {
			t.Fatalf("expected error for k=%d target=%d", bad[0], bad[1])
		}
	}
}

func TestParseInt64CSVNegative(t *testing.T) {
	for _, s := range []string{"", "1,,2", "1,abc", "99999999999999999999"} {
		if _, err := ParseInt64CSV(s); err == nil {
			t.Fatalf("expected parse error for %q", s)
		}
	}
}

func TestCLINegativeControls(t *testing.T) {
	badCases := [][]string{
		{},
		{"unknown"},
		{"weights", "-w", "1,2,3"},
		{"weights", "-w", "4,8", "extra"},
		{"weights", "-w", "4,8", "--", "extra"},
		{"weights", "-w", "4,8", "-w", "1,2"},
		{"amp", "-a", "1,1", "-eps", "0,1", "extra"},
		{"binary"},
		{"binary", "-n", "010"},
		{"binary", "-n", "+010"},
		{"binary", "-n", "+4"},
		{"binary", "-n", "-0"},
		{"binary", "-n", "0x4"},
		{"binary", "-n", "1_0"},
		{"binary", "-n", "4", "-n", "5"},
		{"binary", "-n", "4", "extra"},
		{"binary", "-n", "19"},
		{"enum"},
		{"enum", "-k", "6", "unexpected", "-target", "22"},
		{"enum", "-k", "6", "-target", "022"},
		{"enum", "-k", "6", "-target", "22", "-k", "5"},
		{"enum", "-k", "6", "-no-is", "-no-is"},
	}
	for _, args := range badCases {
		var out, errBuf bytes.Buffer
		code := runCLI(args, &out, &errBuf)
		if code == 0 {
			t.Fatalf("expected non-zero exit for args=%v, got 0 (stdout=%s)", args, out.String())
		}
	}
}

func TestEvalMDWitnessesAndNegativeControls(t *testing.T) {
	cases := []struct {
		name       string
		a          []int64
		eps        []int64
		d          int64
		wantLevels int
		wantMD     int
	}{
		{"tiny", []int64{1, 2, 2}, []int64{1, 10, -10}, 1, 6, 3},
		{"interior_tie_allowed", []int64{1, 1, 1, 1}, []int64{0, 1, 2, 3}, 1, 5, 2},
		{
			"d3_n7_h12",
			[]int64{6, 12, 24, 48, 96, 192, 384, 510, 516, 85, 170, 340},
			[]int64{1, 2, 4, 8, 16, 32, 64, 25600, -25600, 2560, -2560, 2560},
			3, 1964, 325,
		},
		{
			"d25_n2_h9",
			[]int64{50, 100, 8, 16, 32, 48, 48, 51, 102},
			[]int64{1, 2, 32, 64, 128, 1600000, -1600000, 16000, -48000},
			25, 286, 56,
		},
		{
			"d11_n7_h14",
			[]int64{22, 44, 88, 176, 352, 704, 1408, 1870, 1892, 85, 170, 340, 680, 1360},
			[]int64{1, 2, 4, 8, 16, 32, 64, 25600, -25600, 2560, -2560, 2560, -2560, 2560},
			11, 7428, 865,
		},
		{"shift_max_exact", []int64{math.MaxInt64}, []int64{0}, math.MaxInt64, 2, 1},
		{"shift_overflow_safe", []int64{math.MaxInt64 - 1, 1}, []int64{0, 1}, 5, 4, 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := EvalMD(tc.a, tc.eps, tc.d)
			if err != nil {
				t.Fatalf("EvalMD failed: %v", err)
			}
			if res.Levels != tc.wantLevels || res.MD != tc.wantMD {
				t.Fatalf("got (levels=%d, M_d=%d), want (%d, %d)", res.Levels, res.MD, tc.wantLevels, tc.wantMD)
			}
		})
	}

	bad := []struct {
		name    string
		a       []int64
		eps     []int64
		d       int64
		wantErr string
	}{
		{"empty", nil, nil, 1, "out of range"},
		{"length_mismatch", []int64{1, 2}, []int64{0}, 1, "length mismatch"},
		{"non_positive_d", []int64{1, 2}, []int64{0, 1}, 0, "strictly positive"},
		{"neg_d", []int64{1, 2}, []int64{0, 1}, -3, "strictly positive"},
		{"non_positive_a", []int64{0, 1}, []int64{0, 1}, 1, "strictly positive"},
		{"tied_min_max", []int64{1, 1}, []int64{5, 5}, 1, "non-unique minimum"},
		{"tied_min_only", []int64{1, 1, 1}, []int64{0, 0, 1}, 1, "non-unique minimum"},
		{"tied_max_only", []int64{1, 1, 1}, []int64{0, 1, 1}, 1, "non-unique maximum"},
		{"too_large_dim", make([]int64, MaxAmpDim+1), make([]int64, MaxAmpDim+1), 1, "out of range"},
		{"a_overflow", []int64{math.MaxInt64, 1}, []int64{0, 1}, 1, "overflow"},
		{"pos_eps_overflow", []int64{1, 2}, []int64{math.MaxInt64, 1}, 1, "overflow"},
		{"neg_eps_overflow", []int64{1, 2}, []int64{math.MinInt64, -1}, 1, "overflow"},
	}
	for _, tc := range bad {
		t.Run("bad_"+tc.name, func(t *testing.T) {
			_, err := EvalMD(tc.a, tc.eps, tc.d)
			if err == nil {
				t.Fatalf("expected error for %s, got nil", tc.name)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("error %q does not contain %q", err.Error(), tc.wantErr)
			}
		})
	}

	var okOut, okErr bytes.Buffer
	if code := runCLI([]string{"md", "-a", "1,2,2", "-eps", "1,10,-10", "-d", "1"}, &okOut, &okErr); code != 0 {
		t.Fatalf("expected exit 0 for valid md CLI, got %d (stderr=%s)", code, okErr.String())
	}
	var got MDResult
	if err := json.Unmarshal(okOut.Bytes(), &got); err != nil {
		t.Fatalf("invalid md JSON %q: %v", okOut.String(), err)
	}
	if got.H != 3 || got.D != 1 || got.Levels != 6 || got.MD != 3 || math.Abs(got.Base-math.Pow(3, 1.0/3.0)) > 1e-12 {
		t.Fatalf("unexpected md CLI JSON: %+v", got)
	}

	badCLI := [][]string{
		{"md"},
		{"md", "-a", "1,2", "-eps", "1,2"},
		{"md", "-a", "1,2", "-eps", "1,2", "-d", "0"},
		{"md", "-a", "1,2", "-eps", "1,2", "-d", "03"},
		{"md", "-a", "1,2", "-eps", "1,2", "-d", "+1"},
		{"md", "-a", "1,2", "-eps", "1,2", "-d", "abc"},
		{"md", "-a", "1,2", "-eps", "1,2", "-d", "9223372036854775808"},
		{"md", "-a", "1,2", "-eps", "1,2", "-d", "1", "-d", "2"},
		{"md", "-a", "1,2", "-a", "1,2", "-eps", "1,2", "-d", "1"},
		{"md", "-a", "1,2", "-eps", "1,2", "-eps", "1,2", "-d", "1"},
		{"md", "-a", "01,2", "-eps", "1,2", "-d", "1"},
		{"md", "-a", "1,2", "-eps", "+1,2", "-d", "1"},
		{"md", "-a", "1,1", "-eps", "5,5", "-d", "1"},
		{"md", "-a", "1,2", "-eps", "1,2", "-d", "1", "extra"},
	}
	for _, args := range badCLI {
		var out, errBuf bytes.Buffer
		if code := runCLI(args, &out, &errBuf); code == 0 {
			t.Fatalf("expected non-zero exit for args=%v", args)
		}
		if args[len(args)-1] == "extra" && !strings.Contains(errBuf.String(), "unexpected positional") {
			t.Fatalf("expected positional diagnostic in stderr, got %q", errBuf.String())
		}
	}
}

func TestEvalPairShiftAndCyclic(t *testing.T) {
	// a = [1, 2, 4] achieves every level s in [0, 7] uniquely with mask == s.
	a := []int64{1, 2, 4}
	eps := []int64{1, 2, 4}

	// For c = 2:
	// M_{-2}: s in [2..7] with (s & (s-2)) == 0 -> s=2 (2&0=0), s=3 (3&1=1), s=4 (4&2=0), s=5 (5&3=1), s=6 (6&4=4), s=7 (7&5=5) => 2.
	// M_{+3}: s in [0..4] with (s & (s+3)) == 0 -> s=0 (0&3=0), s=1 (1&4=0), s=2 (2&5=0), s=3 (3&6=2), s=4 (4&7=4) => 3.
	ps, err := EvalPairShift(a, eps, 2)
	if err != nil {
		t.Fatalf("EvalPairShift: %v", err)
	}
	if ps.H != 3 || ps.Levels != 8 || ps.MNegC != 2 || ps.MPosC1 != 3 || ps.PairShiftTotal != 5 {
		t.Fatalf("unexpected PairShiftResult: %+v", ps)
	}

	// For m = 8, r = 3:
	// Pairs (u, (u+3)%8) with (u & ((u+3)%8)) == 0:
	// u=0 -> 3 (0), u=1 -> 4 (0), u=2 -> 5 (0), u=3 -> 6 (2), u=4 -> 7 (4), u=5 -> 0 (0), u=6 -> 1 (0), u=7 -> 2 (2) => 5.
	cy, err := EvalCyclicCount(a, eps, 8, 3)
	if err != nil {
		t.Fatalf("EvalCyclicCount: %v", err)
	}
	if cy.H != 3 || cy.Levels != 8 || !cy.Complete || cy.C != 5 {
		t.Fatalf("unexpected CyclicCountResult: %+v", cy)
	}

	// Incomplete residue coverage (m = 10 > max level 7) still computes accurately and reports Complete=false.
	cyInc, err := EvalCyclicCount(a, eps, 10, 3)
	if err != nil {
		t.Fatalf("EvalCyclicCount incomplete: %v", err)
	}
	if cyInc.Complete || cyInc.Levels != 8 {
		t.Fatalf("expected Complete=false, got %+v", cyInc)
	}
	// Negative controls
	if _, err := EvalPairShift(a, eps, 0); err == nil {
		t.Fatalf("expected error for c=0")
	}
	if _, err := EvalPairShift(a, eps, -1); err == nil {
		t.Fatalf("expected error for c=-1")
	}
	if _, err := EvalPairShift(a, eps, math.MaxInt64); err == nil {
		t.Fatalf("expected overflow error for c=MaxInt64")
	}
	if _, err := EvalCyclicCount(a, eps, 0, 0); err == nil {
		t.Fatalf("expected error for m=0")
	}
	if _, err := EvalCyclicCount(a, eps, 8, -1); err == nil {
		t.Fatalf("expected error for r=-1")
	}
	if _, err := EvalCyclicCount(a, eps, 8, 8); err == nil {
		t.Fatalf("expected error for r=m")
	}
	if _, err := EvalCyclicCount(a, eps, 7, 1); err == nil {
		t.Fatalf("expected out-of-range level error for m=7")
	}
	if _, err := EvalPairShift([]int64{1, 1}, []int64{5, 5}, 1); err == nil {
		t.Fatalf("expected non-unique extrema error")
	}
}

func TestPairShiftCyclicCLI(t *testing.T) {
	var out, errBuf bytes.Buffer
	if code := runCLI([]string{"pair-shift", "-a", "1,2,4", "-eps", "1,2,4", "-c", "2"}, &out, &errBuf); code != 0 {
		t.Fatalf("pair-shift exited %d: %s", code, errBuf.String())
	}
	if !strings.Contains(out.String(), `"total": 5`) {
		t.Fatalf("unexpected pair-shift JSON: %s", out.String())
	}
	out.Reset()
	errBuf.Reset()
	if code := runCLI([]string{"cyclic", "-a", "1,2,4", "-eps", "1,2,4", "-m", "8", "-r", "3"}, &out, &errBuf); code != 0 {
		t.Fatalf("cyclic exited %d: %s", code, errBuf.String())
	}
	if !strings.Contains(out.String(), `"C_m_r": 5`) {
		t.Fatalf("unexpected cyclic JSON: %s", out.String())
	}
	for _, bad := range [][]string{
		{"pair-shift", "-a", "1,2,4", "-eps", "1,2,4"},
		{"pair-shift", "-a", "1,2,4", "-eps", "1,2,4", "-c", "0"},
		{"cyclic", "-a", "1,2,4", "-eps", "1,2,4", "-m", "8"},
		{"cyclic", "-a", "1,2,4", "-eps", "1,2,4", "-r", "3"},
		{"cyclic", "-a", "1,2,4", "-eps", "1,2,4", "-m", "8", "-r", "8"},
	} {
		out.Reset()
		errBuf.Reset()
		if code := runCLI(bad, &out, &errBuf); code == 0 {
			t.Fatalf("expected non-zero exit for %v", bad)
		}
	}
}
