package main

import (
	"bytes"
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// tinyDPLL is a self-contained pure-Go DPLL solver for hermetic unit tests.
func tinyDPLL(ctx context.Context, f *cnfBuilder) ([]int8, bool, error) {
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

// isMonotone3 returns true iff the 8-bit truth table tt is monotone on 3 inputs.
func isMonotone3(tt uint8) bool {
	for a := 0; a < 8; a++ {
		if (tt>>a)&1 == 0 {
			continue
		}
		for b := 0; b < 8; b++ {
			if (a&b) == a && (tt>>b)&1 == 0 {
				return false
			}
		}
	}
	return true
}

// exactMinMonotone3 computes the exact minimum monotone AND/OR gate count (0..4)
// and one witness circuit for every non-constant 3-input monotone function via BFS.
func exactMinMonotone3() (map[uint8]int, map[uint8]Circuit) {
	// Primary inputs x0=0xaa, x1=0xcc, x2=0xf0.
	minK := map[uint8]int{0xaa: 0, 0xcc: 0, 0xf0: 0}
	wit := map[uint8]Circuit{
		0xaa: {Output: 0},
		0xcc: {Output: 1},
		0xf0: {Output: 2},
	}
	var enum func(k int, tts []uint8, gates []Gate)
	enum = func(k int, tts []uint8, gates []Gate) {
		if k > 4 {
			return
		}
		m := len(tts)
		for a := 0; a < m; a++ {
			for b := a + 1; b < m; b++ {
				for _, op := range []string{"and", "or"} {
					var v uint8
					if op == "and" {
						v = tts[a] & tts[b]
					} else {
						v = tts[a] | tts[b]
					}
					dup := false
					for _, prev := range tts {
						if prev == v {
							dup = true
							break
						}
					}
					if dup {
						continue
					}
					ng := append(append([]Gate(nil), gates...), Gate{Op: op, A: a, B: b})
					nt := append(append([]uint8(nil), tts...), v)
					if prevK, ok := minK[v]; !ok || k < prevK {
						minK[v] = k
						wit[v] = Circuit{Gates: ng, Output: len(nt) - 1}
					}
					if k < 4 {
						enum(k+1, nt, ng)
					}
				}
			}
		}
	}
	enum(1, []uint8{0xaa, 0xcc, 0xf0}, nil)
	return minK, wit
}

func TestWindowEncodingsAgainstBruteForceAll3InputMonotone(t *testing.T) {
	minK, wit := exactMinMonotone3()
	// Verify all 18 non-constant 3-input monotone functions have minK <= 4.
	if len(minK) != 18 {
		t.Fatalf("expected 18 non-constant 3-input monotone functions, got %d", len(minK))
	}
	ctx := context.Background()
	for tt := 1; tt < 255; tt++ {
		if !isMonotone3(uint8(tt)) {
			continue
		}
		wantK, ok := minK[uint8(tt)]
		if !ok {
			t.Fatalf("monotone tt=%08b missing from exact enumeration", tt)
		}
		labels := make([]bool, 8)
		for r := 0; r < 8; r++ {
			labels[r] = (tt>>r)&1 != 0
		}
		spec := Spec{N: 3, Labels: labels}
		baseCircuit := wit[uint8(tt)]
		if failRow, err := spec.Verify(ctx, baseCircuit); err != nil || failRow >= 0 {
			t.Fatalf("brute-force witness failed Verify for tt=%08b: row=%d err=%v", tt, failRow, err)
		}
		if wantK == 0 {
			continue
		}
		ws := windowSpec{
			start:      0,
			winLen:     len(baseCircuit.Gates),
			winInputs:  []int{0, 1, 2},
			winOutputs: []int{baseCircuit.Output},
		}

		// Both plain and ODC encodings must find a wantK-gate circuit and reject (wantK-1) gates.
		for _, odc := range []bool{false, true} {
			var cand Circuit
			var sat bool
			var err error
			if odc {
				cand, sat, err = synthesizeWindowODC(ctx, spec, baseCircuit, ws, wantK, false, tinyDPLL)
			} else {
				cand, sat, err = synthesizeWindowPlain(ctx, spec, baseCircuit, ws, wantK, false, tinyDPLL)
			}
			if err != nil || !sat {
				t.Fatalf("tt=%08b odc=%v k=%d expected SAT, got sat=%v err=%v", tt, odc, wantK, sat, err)
			}
			if failRow, err := spec.Verify(ctx, cand); err != nil || failRow >= 0 {
				t.Fatalf("tt=%08b odc=%v k=%d failed Verify: row=%d err=%v", tt, odc, wantK, failRow, err)
			}

			// Exact lower bound check: wantK-1 must be UNSAT!
			if odc {
				_, sat, err = synthesizeWindowODC(ctx, spec, baseCircuit, ws, wantK-1, false, tinyDPLL)
			} else {
				_, sat, err = synthesizeWindowPlain(ctx, spec, baseCircuit, ws, wantK-1, false, tinyDPLL)
			}
			if err != nil || sat {
				t.Fatalf("tt=%08b odc=%v k=%d expected UNSAT, got sat=%v err=%v", tt, odc, wantK-1, sat, err)
			}
		}
	}
}

func TestODCFindsGainWherePlainCannot(t *testing.T) {
	// Function: f(x0, x1, x2) = (x0 OR x1) AND x0 = x0 (actually 0 gates!).
	// Construct a 2-gate circuit:
	//   gate 0 (wire 3): OR(x0, x1)   <-- window [0, 1)
	//   gate 1 (wire 4): AND(wire 3, x0)  <-- downstream gate creates ODC on wire 3!
	// Plain window [0, 1) has inputs {x0, x1} and output wire 3 = x0 OR x1, which
	// CANNOT be computed in 0 gates (neither x0 nor x1 equals x0 OR x1).
	// ODC window [0, 1) sees downstream AND(wire 3, x0), so replacing wire 3 with x0 (0 gates!)
	// makes the final output AND(x0, x0) = x0, collapsing the window from 1 gate to 0!
	labels := make([]bool, 8)
	for r := 0; r < 8; r++ {
		labels[r] = (r & 1) != 0 // x0
	}
	spec := Spec{N: 3, Labels: labels}
	c := Circuit{
		Gates: []Gate{
			{Op: "or", A: 0, B: 1},  // wire 3
			{Op: "and", A: 3, B: 0}, // wire 4
		},
		Output: 4,
	}
	ws := extractWindow(c, 3, 0, 1, nil)
	ctx := context.Background()

	// Plain cannot replace wire 3 (x0 OR x1) with 0 gates.
	if _, sat, err := synthesizeWindowPlain(ctx, spec, c, ws, 0, false, tinyDPLL); err != nil || sat {
		t.Fatalf("plain window should be UNSAT for 0 gates, got sat=%v err=%v", sat, err)
	}
	// ODC CAN replace wire 3 with x0 (0 gates), reducing circuit from 2 gates to 1 gate (and further to 0 in Resynthesize).
	cand, sat, err := synthesizeWindowODC(ctx, spec, c, ws, 0, false, tinyDPLL)
	if err != nil || !sat {
		t.Fatalf("ODC window expected SAT for 0 gates, got sat=%v err=%v", sat, err)
	}
	if len(cand.Gates) >= len(c.Gates) {
		t.Fatalf("ODC did not shrink circuit: got %d gates (initial %d)", len(cand.Gates), len(c.Gates))
	}
	if failRow, err := spec.Verify(ctx, cand); err != nil || failRow >= 0 {
		t.Fatalf("ODC candidate failed Verify: row=%d err=%v", failRow, err)
	}
}

func TestForceInRediscoversOneNotSaving(t *testing.T) {
	// 3-input function f(x0, x1, x2) = (x0 AND x1) OR (x0 AND x2) on inputs x0,x1,x2,
	// with an extra precomputed wire x3 = NOT(x0) (4-input promise on the 8 rows where x3 = !x0).
	// Target function on the promise rows: g(x0, x1, x2) = !x0 AND x1 (computable in 1 gate using x3: AND(x3, x1)).
	// Wait: let's make an initial circuit that computes g without touching x3, using 2 gates:
	//   gate 0 (wire 4): NOT(x0)      <- duplicates x3!
	//   gate 1 (wire 5): AND(wire 4, x1)
	// Window [0, 2) only references {x0, x1} unless -force-in 3 offers x3!
	// With -allow-not=false (monotone window replacement):
	//   - Without -force-in 3: window inputs are {x0, x1}; monotone gates cannot compute !x0 AND x1 -> UNSAT!
	//   - With -force-in 3: window inputs are {x0, x1, x3}; 1 monotone gate AND(x3, x1) succeeds!
	var exBuf strings.Builder
	for r := 0; r < 8; r++ {
		x0 := (r >> 0) & 1
		x1 := (r >> 1) & 1
		x2 := (r >> 2) & 1
		x3 := 1 - x0 // !x0
		out := (1 - x0) & x1
		exBuf.WriteByte(byte('0' + x0))
		exBuf.WriteByte(byte('0' + x1))
		exBuf.WriteByte(byte('0' + x2))
		exBuf.WriteByte(byte('0' + x3))
		exBuf.WriteByte(' ')
		exBuf.WriteByte(byte('0' + out))
		exBuf.WriteByte('\n')
	}
	spec, err := ReadExamples(strings.NewReader(exBuf.String()))
	if err != nil {
		t.Fatal(err)
	}
	initial := Circuit{
		Gates: []Gate{
			{Op: "not", A: 0, B: -1}, // wire 4 = !x0
			{Op: "and", A: 4, B: 1},  // wire 5 = !x0 & x1
		},
		Output: 5,
	}
	ctx := context.Background()

	// Without -force-in 3, monotone window replacement of [0, 2) cannot shrink to 1 gate.
	wsNoForce := extractWindow(initial, spec.N, 0, 2, nil)
	if _, sat, err := synthesizeWindowODC(ctx, spec, initial, wsNoForce, 1, false, tinyDPLL); err != nil || sat {
		t.Fatalf("without -force-in, monotone window should not find 1-gate replacement: sat=%v err=%v", sat, err)
	}

	// With -force-in 3, Resynthesize rediscovers the 1-gate AND(x3, x1) witness!
	res, err := Resynthesize(ctx, spec, initial, ResynthOptions{
		ODC:        true,
		MaxWin:     2,
		MaxInputs:  4,
		ForceIn:    []int{3},
		Seed:       42,
		Timeout:    5 * time.Second,
		Workers:    1,
		MaxWindows: 30,
	}, tinyDPLL)
	if err != nil {
		t.Fatalf("Resynthesize with -force-in failed: %v", err)
	}
	if res.FinalGates != 1 {
		t.Fatalf("expected -force-in to shrink 2 gates -> 1 gate, got %d (%s)", res.FinalGates, res.Circuit.Lean())
	}
	if failRow, err := spec.Verify(ctx, res.Circuit); err != nil || failRow >= 0 {
		t.Fatalf("improved circuit failed Verify: row=%d err=%v", failRow, err)
	}
}

func TestSixBySixOneHotExamplesResynthAndStopFile(t *testing.T) {
	// 6x6 one-hot promise table (12 inputs: r0..r5, c0..c5; 36 rows).
	// Target: (r0 OR r1 OR r2) AND (c0 OR c1).
	// Optimal monotone size is 4 gates, but start with a suboptimal 7-gate distributed witness:
	//   (r0&c0) | (r0&c1) | (r1&c0) | (r1&c1) | (r2&c0) | (r2&c1) -> 11 gates, or a 6-gate witness:
	//   g0 = OR(r0, r1), g1 = AND(g0, c0), g2 = AND(g0, c1), g3 = OR(g1, g2),
	//   g4 = OR(c0, c1), g5 = AND(r2, g4), g6 = OR(g3, g5) -> 7 gates!
	var exBuf strings.Builder
	for r := 0; r < 6; r++ {
		for c := 0; c < 6; c++ {
			row := make([]byte, 12)
			for i := range row {
				row[i] = '0'
			}
			row[r] = '1'
			row[6+c] = '1'
			out := byte('0')
			if r <= 2 && c <= 1 {
				out = '1'
			}
			exBuf.Write(row)
			exBuf.WriteByte(' ')
			exBuf.WriteByte(out)
			exBuf.WriteByte('\n')
		}
	}
	spec, err := ReadExamples(strings.NewReader(exBuf.String()))
	if err != nil {
		t.Fatal(err)
	}
	// 7-gate witness:
	// 12: OR(0, 1)
	// 13: AND(12, 6)
	// 14: AND(12, 7)
	// 15: OR(13, 14)
	// 16: OR(6, 7)
	// 17: AND(2, 16)
	// 18: OR(15, 17)
	initial := Circuit{
		Gates: []Gate{
			{Op: "or", A: 0, B: 1},
			{Op: "and", A: 12, B: 6},
			{Op: "and", A: 12, B: 7},
			{Op: "or", A: 13, B: 14},
			{Op: "or", A: 6, B: 7},
			{Op: "and", A: 2, B: 16},
			{Op: "or", A: 15, B: 17},
		},
		Output: 18,
	}
	ctx := context.Background()
	res, err := Resynthesize(ctx, spec, initial, ResynthOptions{
		ODC:        true,
		Plateau:    true,
		MaxWin:     3,
		MaxInputs:  6,
		Seed:       7,
		Timeout:    10 * time.Second,
		Workers:    2,
		MaxWindows: 60,
	}, tinyDPLL)
	if err != nil {
		t.Fatalf("6x6 resynth failed: %v", err)
	}
	if res.FinalGates >= initialLen(initial) {
		t.Fatalf("expected 6x6 resynth to shrink %d gates, got %d (%s)", len(initial.Gates), res.FinalGates, res.Circuit.Lean())
	}
	if failRow, err := spec.Verify(ctx, res.Circuit); err != nil || failRow >= 0 {
		t.Fatalf("6x6 resynthesized circuit failed Verify: row=%d err=%v", failRow, err)
	}

	// Stop-file test: pre-existing stop file aborts cleanly with 0 windows tried.
	dir := t.TempDir()
	stopPath := filepath.Join(dir, "STOP")
	if err := os.WriteFile(stopPath, []byte("stop\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	resStop, err := Resynthesize(ctx, spec, initial, ResynthOptions{
		ODC:      true,
		StopFile: stopPath,
		Timeout:  5 * time.Second,
	}, tinyDPLL)
	if err != nil {
		t.Fatalf("stop-file run errored: %v", err)
	}
	if !resStop.Stopped || resStop.WindowsTried != 0 {
		t.Fatalf("expected Stopped=true WindowsTried=0, got %+v", resStop)
	}
}

func initialLen(c Circuit) int { return len(c.Gates) }

func TestParseLeanCircuitAndCLIFailClosed(t *testing.T) {
	c := Circuit{
		Gates: []Gate{
			{Op: "and", A: 0, B: 1},
			{Op: "not", A: 2, B: -1},
			{Op: "or", A: -1, B: -1},
		},
		Output: 3,
	}
	lit := c.Lean()
	parsed, err := ParseLeanCircuit(lit)
	if err != nil {
		t.Fatalf("ParseLeanCircuit(%q): %v", lit, err)
	}
	if parsed.Lean() != lit {
		t.Fatalf("round-trip mismatch: got %q, want %q", parsed.Lean(), lit)
	}

	// CLI rejects invalid flags and initial circuit that disagrees with truth table.
	dir := t.TempDir()
	circPath := filepath.Join(dir, "c.lean")
	tblPath := filepath.Join(dir, "t.table")
	if err := os.WriteFile(circPath, []byte("⟨[⟨.and, [0, 1]⟩], 2⟩\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(tblPath, []byte("0110\n"), 0o600); err != nil { // XOR != AND
		t.Fatal(err)
	}
	var out, errBuf bytes.Buffer
	if code := run([]string{"-circuit", circPath, tblPath}, strings.NewReader(""), &out, &errBuf); code != 2 {
		t.Fatalf("disagreeing initial circuit should exit 2, got %d (stderr=%s)", code, errBuf.String())
	}

	// Missing solver binary must fail closed with exit 2 (not exit 0).
	andTbl := filepath.Join(dir, "and.table")
	if err := os.WriteFile(andTbl, []byte("0001\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-circuit", circPath, "-solver", filepath.Join(dir, "no-such-cadical"), "-max-windows", "1", andTbl}, strings.NewReader(""), &out, &errBuf); code != 2 {
		t.Fatalf("missing solver binary should exit 2, got %d (stderr=%s)", code, errBuf.String())
	}

	// Out-of-range -force-in wire (>= spec.N) must fail closed.
	spec := Spec{N: 2, Labels: []bool{false, false, false, true}}
	andCirc := Circuit{Gates: []Gate{{Op: "and", A: 0, B: 1}}, Output: 2}
	if _, err := Resynthesize(context.Background(), spec, andCirc, ResynthOptions{ForceIn: []int{2}, MaxWindows: 1}, tinyDPLL); err == nil {
		t.Fatal("expected Resynthesize to reject -force-in wire >= spec.N")
	}

	// Fatal solver error must return error immediately (not silently emit initial circuit).
	if _, err := Resynthesize(context.Background(), spec, andCirc, ResynthOptions{MaxWindows: 5}, func(context.Context, *cnfBuilder) ([]int8, bool, error) {
		return nil, false, errors.New("mock solver crash")
	}); err == nil {
		t.Fatal("expected fatal solver error to propagate from Resynthesize")
	}

	// All-windows-skipped (-max-inputs 1 on a 2-input gate) must exit promptly without spinning.
	resSkip, err := Resynthesize(context.Background(), spec, andCirc, ResynthOptions{MaxInputs: 1, Timeout: 5 * time.Second}, tinyDPLL)
	if err != nil {
		t.Fatalf("all-skipped run returned unexpected error: %v", err)
	}
	if resSkip.WindowsTried != 0 {
		t.Fatalf("expected 0 windows tried when all skipped, got %d", resSkip.WindowsTried)
	}

	// In-flight -stop-file creation must cancel runCtx and abort a blocked solver promptly.
	stopPath := filepath.Join(dir, "INFLIGHT_STOP")
	started := make(chan struct{})
	go func() {
		<-started
		time.Sleep(30 * time.Millisecond)
		_ = os.WriteFile(stopPath, []byte("stop\n"), 0o600)
	}()
	blockingSolve := func(ctx context.Context, _ *cnfBuilder) ([]int8, bool, error) {
		select {
		case <-started:
		default:
			close(started)
		}
		<-ctx.Done()
		return nil, false, ctx.Err()
	}
	t0 := time.Now()
	resStop, err := Resynthesize(context.Background(), spec, andCirc, ResynthOptions{
		StopFile:   stopPath,
		Timeout:    10 * time.Second,
		MaxWindows: 5,
	}, blockingSolve)
	if err != nil {
		t.Fatalf("in-flight stop-file run errored: %v", err)
	}
	if !resStop.Stopped {
		t.Fatalf("expected Stopped=true on in-flight stop-file, got %+v", resStop)
	}
	if time.Since(t0) > 3*time.Second {
		t.Fatalf("in-flight stop-file took too long (%v) to cancel blocked solver", time.Since(t0))
	}
}

func TestStdinBound(t *testing.T) {
	const input = "⟨[], 0⟩"
	table := filepath.Join(t.TempDir(), "identity.table")
	if err := os.WriteFile(table, []byte("01\n"), 0600); err != nil {
		t.Fatal(err)
	}
	const limit = 16 << 20
	data := bytes.Repeat([]byte(" "), limit+2)
	copy(data, input)
	for _, size := range []int{limit, limit + 2} {
		in := bytes.NewReader(data[:size])
		var out, stderr bytes.Buffer
		code := run([]string{"-circuit", "-", table}, in, &out, &stderr)
		if size == limit {
			if code != 0 || out.Len() == 0 {
				t.Errorf("at limit: code %d, stderr %s", code, stderr.String())
			}
		} else if code != 2 || out.Len() != 0 || !bytes.Contains(stderr.Bytes(), []byte("exceeds max-bytes")) || in.Len() != 1 {
			t.Errorf("over limit: code %d, remaining %d, stderr %s", code, in.Len(), stderr.String())
		}
	}
}
