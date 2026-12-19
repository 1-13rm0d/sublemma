package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// buildLMeta42701Spec reconstructs the exact L-meta-42701 vertex-cover + parity
// multi-output specification from #455:
//   - 8 input wires x0..x7 plus declared constants [false, true] (wires 8, 9)
//   - graph mask 134067336 decoded by edge index j*(j-1)/2 + i for 0 <= i < j < 8
//   - target "cover": total decision (true iff assignment covers all edges, 25 covers)
//   - target "xor_05": x0 XOR x5 on cover rows only
//   - target "xor_52": x5 XOR x2 on cover rows only
func buildLMeta42701Spec() MultiOutputSpec {
	const mask uint32 = 134067336
	type edge struct{ i, j int }
	var edges []edge
	for j := 1; j < 8; j++ {
		for i := 0; i < j; i++ {
			idx := j*(j-1)/2 + i
			if (mask>>idx)&1 != 0 {
				edges = append(edges, edge{i, j})
			}
		}
	}

	var coverBits, xor05Bits, xor52Bits, careBits strings.Builder
	for row := 0; row < 256; row++ {
		isCover := true
		for _, e := range edges {
			if ((row>>e.i)&1) == 0 && ((row>>e.j)&1) == 0 {
				isCover = false
				break
			}
		}
		if isCover {
			coverBits.WriteByte('1')
			careBits.WriteByte('1')
		} else {
			coverBits.WriteByte('0')
			careBits.WriteByte('0')
		}
		x0 := (row >> 0) & 1
		x2 := (row >> 2) & 1
		x5 := (row >> 5) & 1
		if (x0 ^ x5) == 1 {
			xor05Bits.WriteByte('1')
		} else {
			xor05Bits.WriteByte('0')
		}
		if (x5 ^ x2) == 1 {
			xor52Bits.WriteByte('1')
		} else {
			xor52Bits.WriteByte('0')
		}
	}

	return MultiOutputSpec{
		Inputs:    8,
		Constants: []bool{false, true},
		SourcePin: "f4d038e5eb33af65dc8dc86057051bdfb7ea8c85",
		Targets: []TargetColumn{
			{Name: "cover", Values: coverBits.String()},
			{Name: "xor_05", Values: xor05Bits.String(), CareMask: careBits.String()},
			{Name: "xor_52", Values: xor52Bits.String(), CareMask: careBits.String()},
		},
	}
}

// exactLMeta42701Control17 returns the exact 17-gate positive control from #455
// (wires numbered from 10 in order; outputs 24, 25, 26).
func exactLMeta42701Control17() MultiCircuit {
	return MultiCircuit{
		Gates: []gate{
			{op: "and", a: 0, b: 5},   // 10
			{op: "and", a: 2, b: 5},   // 11
			{op: "and", a: 0, b: 2},   // 12
			{op: "and", a: 5, b: 7},   // 13
			{op: "and", a: 3, b: 4},   // 14
			{op: "and", a: 6, b: 7},   // 15
			{op: "and", a: 4, b: 15},  // 16
			{op: "and", a: 3, b: 15},  // 17
			{op: "or", a: 1, b: 16},   // 18
			{op: "or", a: 12, b: 13},  // 19
			{op: "or", a: 10, b: 17},  // 20
			{op: "or", a: 14, b: 15},  // 21
			{op: "and", a: 18, b: 19}, // 22
			{op: "and", a: 22, b: 20}, // 23
			{op: "and", a: 23, b: 21}, // 24 (cover)
			{op: "not", a: 10, b: 10}, // 25 (xor_05 on covers)
			{op: "not", a: 11, b: 11}, // 26 (xor_52 on covers)
		},
		Outputs: []int{24, 25, 26},
	}
}

func TestMultiOutputLMeta42701PositiveAndNegativeControls(t *testing.T) {
	spec := buildLMeta42701Spec()
	if err := spec.Validate(); err != nil {
		t.Fatalf("spec.Validate() failed: %v", err)
	}
	counts := spec.careCounts()
	if counts["cover"] != 256 || counts["xor_05"] != 25 || counts["xor_52"] != 25 {
		t.Fatalf("unexpected care counts: %v, want cover=256 xor_05=25 xor_52=25", counts)
	}

	ctrl := exactLMeta42701Control17()
	ctx := context.Background()

	// 1. Accept exact 17-gate control across all 256 rows.
	if target, row, err := spec.Verify(ctx, 17, ctrl); err != nil || row >= 0 {
		t.Fatalf("17-gate positive control failed: target=%q row=%d err=%v", target, row, err)
	}

	// Find one cover row (e.g. 255) and one non-cover row (e.g. 0).
	coverRow := 255
	nonCoverRow := 0
	if !spec.cares(1, coverRow) || spec.cares(1, nonCoverRow) {
		t.Fatalf("expected row 255 to be a cover and row 0 to be a non-cover")
	}

	flipBit := func(s string, idx int) string {
		b := []byte(s)
		if b[idx] == '0' {
			b[idx] = '1'
		} else {
			b[idx] = '0'
		}
		return string(b)
	}

	// 2. Reject a deliberate wrong marked bit on a cover row, reporting exact failing output & row.
	specWrongCover := buildLMeta42701Spec()
	specWrongCover.Targets[1].Values = flipBit(specWrongCover.Targets[1].Values, coverRow)
	target, row, err := specWrongCover.Verify(ctx, 17, ctrl)
	if err != nil {
		t.Fatalf("Verify error: %v", err)
	}
	if target != "xor_05" || row != coverRow {
		t.Fatalf("wrong cover bit: got target=%q row=%d, want xor_05 row %d", target, row, coverRow)
	}

	// 3. Ignore the same wrong marked bit on a non-cover row while continuing to check decision there.
	specWrongNonCover := buildLMeta42701Spec()
	specWrongNonCover.Targets[1].Values = flipBit(specWrongNonCover.Targets[1].Values, nonCoverRow)
	if target, row, err := specWrongNonCover.Verify(ctx, 17, ctrl); err != nil || row >= 0 {
		t.Fatalf("non-cover marked bit should be ignored, got target=%q row=%d err=%v", target, row, err)
	}
	// Flipping the total decision output on the non-cover row MUST still fail!
	specWrongNonCover.Targets[0].Values = flipBit(specWrongNonCover.Targets[0].Values, nonCoverRow)
	target, row, err = specWrongNonCover.Verify(ctx, 17, ctrl)
	if err != nil || target != "cover" || row != nonCoverRow {
		t.Fatalf("decision on non-cover row must still be checked: got target=%q row=%d err=%v", target, row, err)
	}
}

// tinyDPLL solves small CNFs in pure Go so multi-output CEGAR tests run without external binaries.
func tinyDPLL(ctx context.Context, f *formula) ([]int8, bool, error) {
	if err := ctx.Err(); err != nil {
		return nil, false, err
	}
	var clauses [][]int
	var cur []int
	for _, lit := range f.data {
		if lit == 0 {
			cl := make([]int, len(cur))
			copy(cl, cur)
			clauses = append(clauses, cl)
			cur = cur[:0]
		} else {
			cur = append(cur, lit)
		}
	}
	assign := make([]int8, f.vars+1)
	var dfs func() bool
	dfs = func() bool {
		if ctx.Err() != nil {
			return false
		}
		var trail []int
		undo := func() {
			for _, v := range trail {
				assign[v] = 0
			}
		}
		for {
			prog := false
			for _, cl := range clauses {
				sat := false
				un := 0
				unit := 0
				for _, lit := range cl {
					v := lit
					s := int8(1)
					if v < 0 {
						v = -v
						s = -1
					}
					if assign[v] == s {
						sat = true
						break
					}
					if assign[v] == 0 {
						un++
						unit = lit
					}
				}
				if sat {
					continue
				}
				if un == 0 {
					undo()
					return false
				}
				if un == 1 {
					v := unit
					s := int8(1)
					if v < 0 {
						v = -v
						s = -1
					}
					assign[v] = s
					trail = append(trail, v)
					prog = true
				}
			}
			if !prog {
				break
			}
		}
		pick := 0
		for v := 1; v <= f.vars; v++ {
			if assign[v] == 0 {
				pick = v
				break
			}
		}
		if pick == 0 {
			return true
		}
		for _, val := range []int8{1, -1} {
			assign[pick] = val
			if dfs() {
				return true
			}
		}
		assign[pick] = 0
		undo()
		return false
	}
	if !dfs() {
		if ctx.Err() != nil {
			return nil, false, ctx.Err()
		}
		return nil, false, nil
	}
	return assign, true, nil
}

func TestSynthesizeMultiOutputSharedTapeAndBoundedUnknown(t *testing.T) {
	// 2-input shared multi-output spec:
	//   out1 (total):     x0 AND x1        -> rows 00:0, 01:0, 10:0, 11:1 -> "0001"
	//   out2 (care 1110): NOT (x0 AND x1)  -> rows 00:1, 01:1, 10:1, 11:don't-care -> "1110" with mask "1110"
	// With shared gate 2 = AND(0,1) and gate 3 = NOT(2), 2 gates satisfy both outputs (outputs [2, 3])!
	spec := MultiOutputSpec{
		Inputs:    2,
		SourcePin: "test-pin-455",
		Targets: []TargetColumn{
			{Name: "and01", Values: "0001"},
			{Name: "nand01_partial", Values: "1110", CareMask: "1110"},
		},
	}

	res, err := synthesizeMultiOutput(context.Background(), spec, 2, searchOptions{}, tinyDPLL)
	if err != nil {
		t.Fatalf("synthesizeMultiOutput failed: %v", err)
	}
	if res.Status != "SAT" || res.Circuit == nil || res.SourcePin != "test-pin-455" {
		t.Fatalf("unexpected SAT result: %+v", res)
	}
	if target, row, err := spec.Verify(context.Background(), 2, *res.Circuit); err != nil || row >= 0 {
		t.Fatalf("synthesized multi-output circuit failed Verify: target=%q row=%d err=%v", target, row, err)
	}

	// Bounded timeout must remain UNKNOWN (never UNSAT).
	timeoutSolve := func(_ context.Context, _ *formula) ([]int8, bool, error) {
		return nil, false, context.DeadlineExceeded
	}
	resUnknown, err := synthesizeMultiOutput(context.Background(), spec, 2, searchOptions{}, timeoutSolve)
	if err != nil {
		t.Fatalf("timeout should return nil error with UNKNOWN status, got err=%v", err)
	}
	if resUnknown.Status != "UNKNOWN" {
		t.Fatalf("bounded timeout status = %q, want UNKNOWN", resUnknown.Status)
	}

	// JSON serialization of MultiResult must include gate op/a fields (not empty structs) and clean SAT metadata.
	raw, err := json.Marshal(res)
	if err != nil {
		t.Fatalf("json.Marshal(res): %v", err)
	}
	if !strings.Contains(string(raw), `"op":"and"`) || !strings.Contains(string(raw), `"source_pin":"test-pin-455"`) {
		t.Fatalf("unexpected MultiResult JSON: %s", string(raw))
	}
	if res.FailingOutput != "" || res.FailingRow != nil {
		t.Fatalf("SAT result leaked failing metadata: output=%q row=%v", res.FailingOutput, res.FailingRow)
	}
}

func TestMultiOutputFailClosedUNSATAndCLI(t *testing.T) {
	// 1. Invalid specs must fail closed without panicking (regression for careCounts before Validate).
	badSpecs := []MultiOutputSpec{
		{Inputs: -1, Targets: []TargetColumn{{Name: "a", Values: "01"}}},
		{Inputs: 2, Targets: []TargetColumn{{Name: "a", Values: "0001", CareMask: "10"}}},
		{Inputs: 2, Targets: []TargetColumn{{Name: " a ", Values: "0001"}}},
	}
	for i, bad := range badSpecs {
		res, err := synthesizeMultiOutput(context.Background(), bad, 1, searchOptions{}, tinyDPLL)
		if err == nil || res.Status != "UNKNOWN" {
			t.Fatalf("badSpec[%d] expected error + UNKNOWN, got status=%q err=%v", i, res.Status, err)
		}
	}

	// 2. Unknown JSON fields and trailing JSON data must be rejected by readMultiOutputSpec.
	dir := t.TempDir()
	unknownFieldPath := filepath.Join(dir, "unknown.json")
	if err := os.WriteFile(unknownFieldPath, []byte(`{"inputs":2,"targets":[{"name":"a","values":"0001","careMask":"1111"}]}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := readMultiOutputSpec(unknownFieldPath); err == nil {
		t.Fatal("expected readMultiOutputSpec to reject unknown field careMask")
	}
	trailingPath := filepath.Join(dir, "trailing.json")
	if err := os.WriteFile(trailingPath, []byte(`{"inputs":2,"targets":[{"name":"a","values":"0001"}]}{}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := readMultiOutputSpec(trailingPath); err == nil {
		t.Fatal("expected readMultiOutputSpec to reject trailing JSON data")
	}

	// 3. UNSAT after CEGAR refinement must return Status="UNSAT" with clean FailingOutput/FailingRow.
	// 2-input XOR cannot be realized in 2 gates (minimum is 4).
	unsatSpec := MultiOutputSpec{
		Inputs: 2,
		Targets: []TargetColumn{
			{Name: "xor", Values: "0110"},
		},
	}
	resUnsat, err := synthesizeMultiOutput(context.Background(), unsatSpec, 2, searchOptions{}, tinyDPLL)
	if err != nil {
		t.Fatalf("UNSAT run returned unexpected error: %v", err)
	}
	if resUnsat.Status != "UNSAT" || resUnsat.FailingOutput != "" || resUnsat.FailingRow != nil {
		t.Fatalf("unexpected UNSAT result: %+v", resUnsat)
	}

	// 4. Context canceled during solver non-SAT return must report UNKNOWN (never UNSAT).
	canceledCtx, cancel := context.WithCancel(context.Background())
	cancel()
	resCanceled, err := synthesizeMultiOutput(canceledCtx, unsatSpec, 2, searchOptions{}, func(_ context.Context, _ *formula) ([]int8, bool, error) {
		return nil, false, nil
	})
	if err != nil || resCanceled.Status != "UNKNOWN" {
		t.Fatalf("canceled context should return UNKNOWN with nil err, got status=%q err=%v", resCanceled.Status, err)
	}

	// 5. CLI -multi-spec rejects incompatible flags (-no-graph, -max-not -2, -examples, positional args).
	validPath := filepath.Join(dir, "valid.json")
	if err := os.WriteFile(validPath, []byte(`{"inputs":2,"targets":[{"name":"a","values":"0001"}]}`), 0o600); err != nil {
		t.Fatal(err)
	}
	badArgs := [][]string{
		{"-k", "1", "-multi-spec", validPath, "-no-graph"},
		{"-k", "1", "-multi-spec", validPath, "-max-not", "-2"},
		{"-k", "1", "-multi-spec", validPath, "-max-not", "0"},
		{"-k", "1", "-multi-spec", validPath, "-examples"},
		{"-k", "1", "-multi-spec", validPath, "extra.table"},
	}
	for _, args := range badArgs {
		var out, errBuf bytes.Buffer
		if code := run(args, strings.NewReader(""), &out, &errBuf); code != 2 {
			t.Fatalf("run(%v) = %d, want 2 (stderr=%s)", args, code, errBuf.String())
		}
	}
}
