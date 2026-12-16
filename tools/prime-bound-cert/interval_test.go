package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"strings"
	"testing"
)

func TestIntervalWitnessesMath133BrocardFrozen(t *testing.T) {
	// Independently build the first 201 primes (p_0 = 2 .. p_200 = 1229) and
	// the 199 Brocard open intervals (p_i^2, p_{i+1}^2) for 1 <= i <= 199
	// (total span 1,510,432 > maxSieveSpan).
	primes201 := smallPrimesUpTo(1229)
	if len(primes201) != 201 || primes201[0] != 2 || primes201[1] != 3 || primes201[200] != 1229 {
		t.Fatalf("unexpected 201-prime prefix: len=%d first=%d last=%d", len(primes201), primes201[0], primes201[len(primes201)-1])
	}

	intervals := make([]OpenInterval, 0, 199)
	for i := 1; i <= 199; i++ {
		p := primes201[i]
		q := primes201[i+1]
		intervals = append(intervals, OpenInterval{Lo: p * p, Hi: q * q})
	}
	if intervals[0] != (OpenInterval{Lo: 9, Hi: 25}) {
		t.Fatalf("unexpected first interval: %+v", intervals[0])
	}
	if intervals[198] != (OpenInterval{Lo: 1495729, Hi: 1510441}) {
		t.Fatalf("unexpected last interval: %+v", intervals[198])
	}

	payload, err := json.Marshal(map[string]any{
		"mode":         "interval_witnesses",
		"theorem_name": "brocard_133_witnesses",
		"k":            4,
		"intervals":    intervals,
	})
	if err != nil {
		t.Fatalf("marshal spec: %v", err)
	}

	var out1, err1, out2, err2 bytes.Buffer
	code1 := run([]string{"-spec", "-", "-format", "json"}, bytes.NewReader(payload), &out1, &err1)
	if code1 != exitOK {
		t.Fatalf("run 1 exit=%d stderr=%s stdout=%s", code1, err1.String(), out1.String())
	}
	code2 := run([]string{"-spec", "-", "-format", "json", "-timing"}, bytes.NewReader(payload), &out2, &err2)
	if code2 != exitOK {
		t.Fatalf("run 2 exit=%d stderr=%s", code2, err2.String())
	}

	// Identical reruns must produce byte-for-byte identical deterministic stdout.
	if !bytes.Equal(out1.Bytes(), out2.Bytes()) {
		t.Fatalf("stdout bytes differed across identical reruns")
	}
	if !strings.Contains(err2.String(), "generation_ms=") {
		t.Fatalf("expected generation_ms= on stderr with -timing, got %q", err2.String())
	}

	var res Result
	if err := json.Unmarshal(out1.Bytes(), &res); err != nil {
		t.Fatalf("unmarshal result: %v", err)
	}
	if !res.OK || len(res.IntervalRows) != 199 || res.WitnessCount != 796 {
		t.Fatalf("unexpected summary: ok=%v rows=%d witnesses=%d", res.OK, len(res.IntervalRows), res.WitnessCount)
	}

	wantFirst := []uint64{11, 13, 17, 19}
	wantLast := []uint64{1495751, 1495771, 1495777, 1495783}
	for j, w := range wantFirst {
		if res.IntervalRows[0].Witnesses[j] != w {
			t.Fatalf("first row[%d] = %d, want %d (row=%v)", j, res.IntervalRows[0].Witnesses[j], w, res.IntervalRows[0].Witnesses)
		}
	}
	for j, w := range wantLast {
		if res.IntervalRows[198].Witnesses[j] != w {
			t.Fatalf("last row[%d] = %d, want %d (row=%v)", j, res.IntervalRows[198].Witnesses[j], w, res.IntervalRows[198].Witnesses)
		}
	}

	// Independently verify every single one of the 796 values is exact "first 4 primes" in (lo, hi).
	var canonical strings.Builder
	for i, row := range res.IntervalRows {
		if len(row.Witnesses) != 4 {
			t.Fatalf("row %d len = %d, want 4", i, len(row.Witnesses))
		}
		var expected []uint64
		for x := row.Lo + 1; x < row.Hi && len(expected) < 4; x++ {
			if isPrimeUint64(x) {
				expected = append(expected, x)
			}
		}
		for j := 0; j < 4; j++ {
			if row.Witnesses[j] != expected[j] {
				t.Fatalf("row %d witness[%d] = %d, want %d", i, j, row.Witnesses[j], expected[j])
			}
			fmt.Fprintf(&canonical, "%d,", row.Witnesses[j])
		}
	}
	sum := sha256.Sum256([]byte(canonical.String()))
	gotDigest := hex.EncodeToString(sum[:])
	// Re-check against a second direct ExportIntervalWitnesses call with smaller block_size
	// to prove block_size invariance across all 796 values.
	rowsSmallBlock, _, reason, detail := ExportIntervalWitnesses(intervals, 4, 4096)
	if reason != "" {
		t.Fatalf("small-block export failed: %s (%s)", reason, detail)
	}
	var canonicalSmall strings.Builder
	for _, row := range rowsSmallBlock {
		for _, w := range row.Witnesses {
			fmt.Fprintf(&canonicalSmall, "%d,", w)
		}
	}
	sumSmall := sha256.Sum256([]byte(canonicalSmall.String()))
	if hex.EncodeToString(sumSmall[:]) != gotDigest {
		t.Fatalf("796-value stream digest changed under block_size=4096: %s != %s", hex.EncodeToString(sumSmall[:]), gotDigest)
	}
}

func TestIntervalWitnessesCrossBlockSplit(t *testing.T) {
	// Force (10, 20) to split right after 14 using block_size=4:
	// blocks are [11, 14] (primes 11, 13), [15, 18] (prime 17), [19, 19] (prime 19).
	specJSON := `{"mode":"interval_witnesses","k":4,"block_size":4,"intervals":[{"lo":10,"hi":20}]}`
	var out, errout bytes.Buffer
	code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(specJSON), &out, &errout)
	if code != exitOK {
		t.Fatalf("exit=%d stderr=%s stdout=%s", code, errout.String(), out.String())
	}
	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatalf("unmarshal: %v", err)
	}
	want := []uint64{11, 13, 17, 19}
	if !res.OK || len(res.IntervalRows) != 1 || len(res.IntervalRows[0].Witnesses) != 4 {
		t.Fatalf("unexpected result: %+v", res)
	}
	for i, w := range want {
		if res.IntervalRows[0].Witnesses[i] != w {
			t.Fatalf("witness[%d] = %d, want %d (got %v)", i, res.IntervalRows[0].Witnesses[i], w, res.IntervalRows[0].Witnesses)
		}
	}
}

func TestIntervalWitnessesShortfall(t *testing.T) {
	cases := []struct {
		name string
		spec string
	}{
		{"only_four_primes_need_five", `{"mode":"interval_witnesses","k":5,"block_size":4,"intervals":[{"lo":10,"hi":20}]}`},
		{"empty_open_interval", `{"mode":"interval_witnesses","k":1,"intervals":[{"lo":10,"hi":11}]}`},
		{"empty_before_nonempty", `{"mode":"interval_witnesses","k":1,"intervals":[{"lo":10,"hi":11},{"lo":100,"hi":200}]}`},
		{"second_interval_shortfall", `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":9,"hi":25},{"lo":25,"hi":30}]}`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var out, errout bytes.Buffer
			code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(tc.spec), &out, &errout)
			if code != exitRejected {
				t.Fatalf("exit = %d, want %d (stderr=%s stdout=%s)", code, exitRejected, errout.String(), out.String())
			}
			var res Result
			if err := json.Unmarshal(out.Bytes(), &res); err != nil {
				t.Fatalf("unmarshal: %v", err)
			}
			if res.OK || res.Reason != "insufficient_witnesses" {
				t.Fatalf("got ok=%v reason=%q, want ok=false reason=insufficient_witnesses", res.OK, res.Reason)
			}
		})
	}
}

func TestIntervalWitnessesInvalidAndOutOfCap(t *testing.T) {
	cases := []struct {
		name string
		spec string
	}{
		{"zero_k", `{"mode":"interval_witnesses","k":0,"intervals":[{"lo":10,"hi":20}]}`},
		{"over_cap_k", `{"mode":"interval_witnesses","k":65,"intervals":[{"lo":10,"hi":2000}]}`},
		{"empty_intervals", `{"mode":"interval_witnesses","k":2,"intervals":[]}`},
		{"inverted_interval", `{"mode":"interval_witnesses","k":2,"intervals":[{"lo":20,"hi":20}]}`},
		{"overlapping_intervals", `{"mode":"interval_witnesses","k":2,"intervals":[{"lo":10,"hi":20},{"lo":19,"hi":30}]}`},
		{"over_cap_hi", `{"mode":"interval_witnesses","k":1,"intervals":[{"lo":1000000000000,"hi":1000000000010}]}`},
		{"over_cap_total_span", `{"mode":"interval_witnesses","k":1,"intervals":[{"lo":2,"hi":10},{"lo":10000020,"hi":10000050}]}`},
		{"zero_block_size", `{"mode":"interval_witnesses","k":2,"block_size":0,"intervals":[{"lo":10,"hi":20}]}`},
		{"over_cap_block_size", `{"mode":"interval_witnesses","k":2,"block_size":1000001,"intervals":[{"lo":10,"hi":20}]}`},
		{"too_many_blocks", `{"mode":"interval_witnesses","k":1,"block_size":1,"intervals":[{"lo":2,"hi":10000}]}`},
		{"too_many_blocks_across_ranges", `{"mode":"interval_witnesses","k":1,"block_size":2442,"intervals":[{"lo":2,"hi":10000000}]}`},
		{"cross_mode_field", `{"mode":"interval_witnesses","k":2,"n_min":1,"intervals":[{"lo":10,"hi":20}]}`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var out, errout bytes.Buffer
			code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(tc.spec), &out, &errout)
			if code != exitUsage {
				t.Fatalf("exit = %d, want %d (stderr=%s stdout=%s)", code, exitUsage, errout.String(), out.String())
			}
		})
	}

	t.Run("emit_rejected_in_interval_witnesses", func(t *testing.T) {
		var out, errout bytes.Buffer
		spec := `{"mode":"interval_witnesses","k":2,"intervals":[{"lo":10,"hi":20}]}`
		code := run([]string{"-spec", "-", "-emit", t.TempDir() + "/out.lean"}, strings.NewReader(spec), &out, &errout)
		if code != exitUsage {
			t.Fatalf("exit = %d, want %d (stderr=%s)", code, exitUsage, errout.String())
		}
	})
}

func TestIntervalWitnessesValidatorRejectsBadWitnesses(t *testing.T) {
	cases := []struct {
		name       string
		spec       string
		wantReason string
	}{
		{
			name:       "composite_witness",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":10,"hi":20}],"claimed_rows":[[11,13,15,17]]}`,
			wantReason: "composite_witness",
		},
		{
			name:       "lower_endpoint_witness",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":11,"hi":25}],"claimed_rows":[[11,13,17,19]]}`,
			wantReason: "endpoint_witness",
		},
		{
			name:       "upper_endpoint_witness",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":10,"hi":19}],"claimed_rows":[[11,13,17,19]]}`,
			wantReason: "endpoint_witness",
		},
		{
			name:       "out_of_bounds_witness",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":10,"hi":20}],"claimed_rows":[[11,13,17,23]]}`,
			wantReason: "out_of_bounds_witness",
		},
		{
			name:       "duplicate_witness",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":10,"hi":20}],"claimed_rows":[[11,13,13,17]]}`,
			wantReason: "duplicate_witness",
		},
		{
			name:       "unsorted_witnesses",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":10,"hi":20}],"claimed_rows":[[11,17,13,19]]}`,
			wantReason: "unsorted_witnesses",
		},
		{
			name:       "short_row",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":10,"hi":20}],"claimed_rows":[[11,13,17]]}`,
			wantReason: "insufficient_witnesses",
		},
		{
			name:       "excess_row",
			spec:       `{"mode":"interval_witnesses","k":3,"intervals":[{"lo":10,"hi":20}],"claimed_rows":[[11,13,17,19]]}`,
			wantReason: "excess_witnesses",
		},
		{
			name:       "row_count_mismatch",
			spec:       `{"mode":"interval_witnesses","k":2,"intervals":[{"lo":10,"hi":20},{"lo":20,"hi":30}],"claimed_rows":[[11,13]]}`,
			wantReason: "row_count_mismatch",
		},
		{
			name:       "valid_claimed_rows_pass",
			spec:       `{"mode":"interval_witnesses","k":4,"intervals":[{"lo":10,"hi":20}],"claimed_rows":[[11,13,17,19]]}`,
			wantReason: "",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var out, errout bytes.Buffer
			code := run([]string{"-spec", "-", "-format", "json"}, strings.NewReader(tc.spec), &out, &errout)
			var res Result
			if err := json.Unmarshal(out.Bytes(), &res); err != nil {
				t.Fatalf("unmarshal: %v (stdout=%s stderr=%s)", err, out.String(), errout.String())
			}
			if tc.wantReason == "" {
				if code != exitOK || !res.OK {
					t.Fatalf("expected OK, got code=%d res=%+v", code, res)
				}
				return
			}
			if code != exitRejected || res.OK || res.Reason != tc.wantReason {
				t.Fatalf("got code=%d ok=%v reason=%q, want code=%d ok=false reason=%q", code, res.OK, res.Reason, exitRejected, tc.wantReason)
			}
		})
	}
}
