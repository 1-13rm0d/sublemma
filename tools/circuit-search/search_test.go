package main

import (
	"bytes"
	"context"
	"encoding/json"
	"strings"
	"testing"
	"time"
)

func TestSearchFastPathInputWire(t *testing.T) {
	res, err := Search(context.Background(), Config{
		Target:   SixInputMasks[2],
		CareMask: ^uint64(0),
		MaxGates: 0,
		MaxNot:   0,
		Workers:  1,
		Timeout:  time.Second,
		Seed:     1,
		Shrink:   true,
	})
	if err != nil {
		t.Fatalf("Search failed: %v", err)
	}
	if !res.Found || res.Gates != 0 || res.Witness == nil || res.Witness.Output != 2 || res.CircuitLean != "⟨[], 2⟩" {
		t.Fatalf("unexpected fast-path result: %+v", res)
	}
}

func TestSearchXORAndRestrictedNot(t *testing.T) {
	// x0 XOR x1 = 0x6666666666666666; solvable in 4 gates with 1 NOT:
	// (x0 | x1) & ~(x0 & x1)
	target := SixInputMasks[0] ^ SixInputMasks[1]
	res, err := Search(context.Background(), Config{
		Target:   target,
		CareMask: ^uint64(0),
		MaxGates: 4,
		MaxNot:   1,
		Workers:  2,
		Timeout:  3 * time.Second,
		Seed:     42,
		Shrink:   true,
	})
	if err != nil {
		t.Fatalf("Search failed: %v", err)
	}
	if !res.Found {
		t.Fatalf("expected to synthesize x0 XOR x1 in <=4 gates with 1 NOT (bestE=%d steps=%d)", res.BestEnergy, res.Steps)
	}
	nc, err := VerifyCircuit(*res.Witness, target, ^uint64(0), 4, 1)
	if err != nil {
		t.Fatalf("VerifyCircuit failed: %v", err)
	}
	if nc > 1 || res.Gates > 4 {
		t.Fatalf("bounds violated: gates=%d not=%d", res.Gates, nc)
	}
	if !strings.HasPrefix(res.CircuitLean, "⟨[") || !strings.HasSuffix(res.CircuitLean, "⟩") {
		t.Errorf("unexpected Lean literal format: %q", res.CircuitLean)
	}
}

func TestSearchMonotoneMajorityAndNonMonotoneNegative(t *testing.T) {
	// Majority(x0, x1, x2) is monotone and solvable in 4 gates with 0 NOTs.
	maj3 := (SixInputMasks[0] & SixInputMasks[1]) | (SixInputMasks[0] & SixInputMasks[2]) | (SixInputMasks[1] & SixInputMasks[2])
	res, err := Search(context.Background(), Config{
		Target:   maj3,
		CareMask: ^uint64(0),
		MaxGates: 5,
		MaxNot:   0,
		Workers:  2,
		Timeout:  3 * time.Second,
		Seed:     7,
		Shrink:   true,
	})
	if err != nil {
		t.Fatalf("Search failed: %v", err)
	}
	if !res.Found || res.NotCount != 0 {
		t.Fatalf("expected monotone Maj3 witness, got %+v", res)
	}

	// Negative control: NOT x0 is non-monotone, impossible with MaxNot=0.
	resNeg, err := Search(context.Background(), Config{
		Target:   ^SixInputMasks[0],
		CareMask: ^uint64(0),
		MaxGates: 6,
		MaxNot:   0,
		Workers:  1,
		MaxSteps: 5000,
		Seed:     1,
		Shrink:   true,
	})
	if err != nil {
		t.Fatalf("Search negative failed: %v", err)
	}
	if resNeg.Found {
		t.Fatalf("monotone circuit cannot compute NOT x0, yet got %+v", resNeg)
	}
}

func TestSearchPromiseTableWithDontCares(t *testing.T) {
	// Care only on rows where x0=0, x1=0 (row 0 -> 0) and x0=1, x1=1 (row 3 -> 1) and row 1 -> 1.
	// x0 | x1 matches all care rows in 1 gate with 0 NOTs.
	var sb strings.Builder
	for r := 0; r < 64; r++ {
		switch r {
		case 0:
			sb.WriteByte('0')
		case 1, 2, 3:
			sb.WriteByte('1')
		default:
			sb.WriteByte('-')
		}
	}
	target, care, err := parseTruthBin(sb.String())
	if err != nil {
		t.Fatalf("parseTruthBin: %v", err)
	}
	res, err := Search(context.Background(), Config{
		Target:   target,
		CareMask: care,
		MaxGates: 2,
		MaxNot:   0,
		Workers:  1,
		Timeout:  2 * time.Second,
		Seed:     3,
		Shrink:   true,
	})
	if err != nil {
		t.Fatalf("Search failed: %v", err)
	}
	if !res.Found {
		t.Fatalf("expected promise table witness, got %+v", res)
	}
	if _, err := VerifyCircuit(*res.Witness, target, care, 2, 0); err != nil {
		t.Fatalf("VerifyCircuit failed: %v", err)
	}
}

func TestSearchDeterministicMultiWorker(t *testing.T) {
	cfg := Config{
		Target:   SixInputMasks[0] ^ SixInputMasks[1],
		CareMask: ^uint64(0),
		MaxGates: 5,
		MaxNot:   1,
		Workers:  4,
		Timeout:  0,
		MaxSteps: 200000,
		Seed:     123,
		Shrink:   true,
	}
	r1, err := Search(context.Background(), cfg)
	if err != nil {
		t.Fatalf("run 1 failed: %v", err)
	}
	r2, err := Search(context.Background(), cfg)
	if err != nil {
		t.Fatalf("run 2 failed: %v", err)
	}
	if !r1.Found {
		t.Fatalf("expected deterministic run to find XOR witness, got %+v", r1)
	}
	if r1.Found != r2.Found || r1.CircuitLean != r2.CircuitLean || r1.Gates != r2.Gates ||
		r1.NotCount != r2.NotCount || r1.BestEnergy != r2.BestEnergy || r1.Steps != r2.Steps {
		t.Fatalf("multi-worker deterministic run diverged:\n  r1=%+v\n  r2=%+v", r1, r2)
	}

	// Config.Validate must reject unbounded runs (Timeout == 0 && MaxSteps == 0)
	if _, err := Search(context.Background(), Config{
		Target:   SixInputMasks[0] ^ SixInputMasks[1],
		CareMask: ^uint64(0),
		MaxGates: 4,
		MaxNot:   -1,
		Workers:  1,
		Timeout:  0,
		MaxSteps: 0,
	}); err == nil {
		t.Errorf("expected Search to reject Timeout==0 && MaxSteps==0")
	}
}

func TestPruneDeadGatesAndVerifyNegativeControls(t *testing.T) {
	// Gate 0: x0 & x1 (dead)
	// Gate 1: x2 | x3 (used by gate 2)
	// Gate 2: ~(wire 7) (output = wire 8)
	c := Circuit{
		Gates: []Gate{
			{Op: "and", Inputs: []int{0, 1}},
			{Op: "or", Inputs: []int{2, 3}},
			{Op: "not", Inputs: []int{7}},
		},
		Output: 8,
	}
	target := ^(SixInputMasks[2] | SixInputMasks[3])
	pruned := pruneDeadGates(c)
	if len(pruned.Gates) != 2 || pruned.Output != 7 {
		t.Fatalf("expected 2 pruned gates with output 7, got %+v", pruned)
	}
	if _, err := VerifyCircuit(pruned, target, ^uint64(0), 2, 1); err != nil {
		t.Fatalf("pruned circuit failed verification: %v", err)
	}

	// VerifyCircuit negative controls
	badCircuits := []struct {
		name   string
		c      Circuit
		maxG   int
		maxNot int
	}{
		{"wrong_arity_and", Circuit{Gates: []Gate{{Op: "and", Inputs: []int{0}}}, Output: 6}, 2, -1},
		{"wrong_arity_not", Circuit{Gates: []Gate{{Op: "not", Inputs: []int{0, 1}}}, Output: 6}, 2, -1},
		{"reads_forward", Circuit{Gates: []Gate{{Op: "and", Inputs: []int{0, 6}}}, Output: 6}, 2, -1},
		{"bad_op", Circuit{Gates: []Gate{{Op: "xor", Inputs: []int{0, 1}}}, Output: 6}, 2, -1},
		{"exceeds_max_not", Circuit{Gates: []Gate{{Op: "not", Inputs: []int{0}}}, Output: 6}, 2, 0},
		{"out_of_range_output", Circuit{Gates: []Gate{{Op: "not", Inputs: []int{0}}}, Output: 9}, 2, 1},
		{"wrong_truth_table", Circuit{Gates: []Gate{{Op: "and", Inputs: []int{0, 1}}}, Output: 6}, 2, 0},
	}
	for _, tc := range badCircuits {
		if _, err := VerifyCircuit(tc.c, target, ^uint64(0), tc.maxG, tc.maxNot); err == nil {
			t.Errorf("expected VerifyCircuit error for %s", tc.name)
		}
	}
}

func TestCLIValidationAndOutputModes(t *testing.T) {
	// Valid JSON output for x0 & x1
	var stdout, stderr bytes.Buffer
	code := run([]string{
		"-truth-hex", "0x8888888888888888",
		"-max-gates", "2",
		"-max-not", "0",
		"-workers", "1",
		"-timeout", "2s",
		"-format", "json",
	}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("expected exit 0, got %d: %s", code, stderr.String())
	}
	var res Result
	if err := json.Unmarshal(stdout.Bytes(), &res); err != nil {
		t.Fatalf("unmarshal json: %v", err)
	}
	if !res.Found || res.Gates != 1 {
		t.Fatalf("expected 1-gate witness for x0&x1, got %+v", res)
	}

	// Valid Lean output
	stdout.Reset()
	stderr.Reset()
	code = run([]string{
		"-truth-hex", "0xeeeeeeeeeeeeeeee",
		"-max-gates", "1",
		"-max-not", "0",
		"-workers", "1",
		"-timeout", "2s",
		"-format", "lean",
	}, &stdout, &stderr)
	if code != 0 || !strings.HasPrefix(strings.TrimSpace(stdout.String()), "⟨[⟨.or,") {
		t.Fatalf("expected lean .or literal, got code=%d out=%q err=%q", code, stdout.String(), stderr.String())
	}

	// Unsolvable returns exit 1
	stdout.Reset()
	stderr.Reset()
	code = run([]string{
		"-truth-hex", "0x5555555555555555",
		"-max-gates", "2",
		"-max-not", "0",
		"-workers", "1",
		"-timeout", "0",
		"-max-steps", "500",
	}, &stdout, &stderr)
	if code != 1 {
		t.Fatalf("expected exit 1 for unsolvable monotone NOT, got %d (stderr=%q)", code, stderr.String())
	}

	// Invalid CLI invocations must exit 2
	badArgs := [][]string{
		{},
		{"-truth-hex", "0x1", "-truth-bin", strings.Repeat("0", 64)},
		{"-truth-bin", strings.Repeat("0", 64), "-care-hex", "0x1"},
		{"-truth-hex", "0x1", "-timeout", "0", "-max-steps", "0"},
		{"-truth-hex", "nothex"},
		{"-truth-hex", "0x0X1"},
		{"-truth-bin", "0101"},
		{"-truth-hex", "0x1", "-format", "yaml"},
		{"-truth-hex", "0x1", "-max-gates", "100"},
		{"-truth-hex", "0x1", "-workers", "0"},
	}
	for _, args := range badArgs {
		stdout.Reset()
		stderr.Reset()
		if c := run(args, &stdout, &stderr); c != 2 {
			t.Errorf("expected exit 2 for %v, got %d", args, c)
		}
	}
}
