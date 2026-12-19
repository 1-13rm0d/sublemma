package main

import (
	"context"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"sort"
	"sync"
	"sync/atomic"
	"time"
)

// ResynthOptions configures SAT window resynthesis.
type ResynthOptions struct {
	ODC        bool
	Plateau    bool
	AllowNot   bool
	MaxWin     int
	MaxInputs  int
	ForceIn    []int
	Seed       int64
	Timeout    time.Duration
	Workers    int
	StopFile   string
	MaxWindows int
}

// ResynthResult summarizes a resynthesis run.
type ResynthResult struct {
	InitialGates int
	FinalGates   int
	Circuit      Circuit
	WindowsTried int
	Improvements int
	PlateauMoves int
	Stopped      bool
	TimedOut     bool
}

type windowSpec struct {
	start      int
	winLen     int
	winInputs  []int
	winOutputs []int
}

func extractWindow(c Circuit, n, start, winLen int, forceIn []int) windowSpec {
	winStart := n + start
	winEnd := n + start + winLen

	inSet := map[int]bool{}
	for i := start; i < start+winLen; i++ {
		g := c.Gates[i]
		if g.A >= 0 && g.A < winStart {
			inSet[g.A] = true
		}
		if g.Op != "not" && g.B >= 0 && g.B < winStart {
			inSet[g.B] = true
		}
	}
	for _, w := range forceIn {
		if w >= 0 && w < winStart {
			inSet[w] = true
		}
	}
	winInputs := make([]int, 0, len(inSet))
	for w := range inSet {
		winInputs = append(winInputs, w)
	}
	sort.Ints(winInputs)

	outSet := map[int]bool{}
	if c.Output >= winStart && c.Output < winEnd {
		outSet[c.Output] = true
	}
	for i := start + winLen; i < len(c.Gates); i++ {
		g := c.Gates[i]
		if g.A >= winStart && g.A < winEnd {
			outSet[g.A] = true
		}
		if g.Op != "not" && g.B >= winStart && g.B < winEnd {
			outSet[g.B] = true
		}
	}
	winOutputs := make([]int, 0, len(outSet))
	for w := range outSet {
		winOutputs = append(winOutputs, w)
	}
	sort.Ints(winOutputs)

	return windowSpec{
		start:      start,
		winLen:     winLen,
		winInputs:  winInputs,
		winOutputs: winOutputs,
	}
}

func spliceWindow(c Circuit, n int, ws windowSpec, repGates []Gate, repOuts []int) Circuit {
	winStart := n + ws.start
	winEnd := n + ws.start + ws.winLen

	mapLocal := func(lw int) int {
		if lw < len(ws.winInputs) {
			return ws.winInputs[lw]
		}
		return winStart + (lw - len(ws.winInputs))
	}
	outMap := make(map[int]int, len(ws.winOutputs))
	for j, ow := range ws.winOutputs {
		outMap[ow] = mapLocal(repOuts[j])
	}
	mapSuffixWire := func(ow int) int {
		if ow < 0 || ow < winStart {
			return ow
		}
		if ow < winEnd {
			return outMap[ow]
		}
		return ow - ws.winLen + len(repGates)
	}

	newGates := make([]Gate, 0, len(c.Gates)-ws.winLen+len(repGates))
	newGates = append(newGates, c.Gates[:ws.start]...)
	for _, g := range repGates {
		ng := Gate{Op: g.Op, A: g.A, B: g.B}
		if ng.A >= 0 {
			ng.A = mapLocal(ng.A)
		}
		if ng.Op != "not" && ng.B >= 0 {
			ng.B = mapLocal(ng.B)
		}
		newGates = append(newGates, ng)
	}
	for _, g := range c.Gates[ws.start+ws.winLen:] {
		ng := Gate{Op: g.Op, A: mapSuffixWire(g.A), B: g.B}
		if ng.Op != "not" {
			ng.B = mapSuffixWire(g.B)
		}
		newGates = append(newGates, ng)
	}
	outWire := mapSuffixWire(c.Output)
	return (Circuit{Gates: newGates, Output: outWire}).PruneDead(n)
}

type windowGateVars struct {
	op []int // [and, or] or [and, or, not]
	a  []int
	b  []int
}

type windowEncoding struct {
	cnf      cnfBuilder
	base     int
	allowNot bool
	gates    []windowGateVars
	outSel   [][]int
}

func newWindowEncoding(numInputs, numOutputs, targetK int, allowNot bool) (*windowEncoding, bool) {
	if numInputs == 0 {
		return nil, false
	}
	if targetK > 0 && numInputs == 1 && !allowNot {
		return nil, false
	}
	e := &windowEncoding{
		base:     numInputs,
		allowNot: allowNot,
		gates:    make([]windowGateVars, 0, targetK),
		outSel:   make([][]int, numOutputs),
	}
	opCount := 2
	if allowNot {
		opCount = 3
	}
	for i := 0; i < targetK; i++ {
		dom := numInputs + i
		gv := windowGateVars{
			op: e.cnf.choice(opCount),
			a:  e.cnf.choice(dom),
			b:  e.cnf.choice(dom),
		}
		// Symmetry breaking on operands:
		// For binary gates (AND/OR), enforce a < b.
		// For NOT gates (when allowNot), enforce a == b.
		for u := 0; u < dom; u++ {
			for v := 0; v < dom; v++ {
				if u > v {
					e.cnf.add(-gv.a[u], -gv.b[v])
				} else if u == v {
					if !allowNot {
						e.cnf.add(-gv.a[u], -gv.b[v])
					} else {
						// a == b implies op == NOT
						e.cnf.add(-gv.a[u], -gv.b[v], gv.op[2])
					}
				} else if allowNot {
					// a < b forbids op == NOT
					e.cnf.add(-gv.op[2], -gv.a[u], -gv.b[v])
				}
			}
		}
		e.gates = append(e.gates, gv)
		if e.cnf.err != nil {
			return nil, false
		}
	}
	totalWires := numInputs + targetK
	for j := 0; j < numOutputs; j++ {
		e.outSel[j] = e.cnf.choice(totalWires)
	}
	if e.cnf.err != nil {
		return nil, false
	}
	return e, true
}

// addWindowEval encodes the evaluation of the replacement window for one concrete
// input vector inVals, returning the CNF variable for each window output j.
func (e *windowEncoding) addWindowEval(inVals []bool) ([]int, error) {
	w := make([]int, e.base+len(e.gates))
	for i, val := range inVals {
		v := e.cnf.newVar()
		if val {
			e.cnf.add(v)
		} else {
			e.cnf.add(-v)
		}
		w[i] = v
	}
	for i, gv := range e.gates {
		aVal := e.cnf.newVar()
		bVal := e.cnf.newVar()
		for u, sel := range gv.a {
			e.cnf.add(-sel, -w[u], aVal)
			e.cnf.add(-sel, w[u], -aVal)
		}
		for v, sel := range gv.b {
			e.cnf.add(-sel, -w[v], bVal)
			e.cnf.add(-sel, w[v], -bVal)
		}
		gVal := e.cnf.newVar()
		// AND: gVal <-> (aVal && bVal)
		e.cnf.add(-gv.op[0], -gVal, aVal)
		e.cnf.add(-gv.op[0], -gVal, bVal)
		e.cnf.add(-gv.op[0], -aVal, -bVal, gVal)
		// OR: gVal <-> (aVal || bVal)
		e.cnf.add(-gv.op[1], -aVal, gVal)
		e.cnf.add(-gv.op[1], -bVal, gVal)
		e.cnf.add(-gv.op[1], aVal, bVal, -gVal)
		// NOT: gVal <-> !aVal
		if e.allowNot {
			e.cnf.add(-gv.op[2], aVal, gVal)
			e.cnf.add(-gv.op[2], -aVal, -gVal)
		}
		w[e.base+i] = gVal
		if e.cnf.err != nil {
			return nil, e.cnf.err
		}
	}
	outVars := make([]int, len(e.outSel))
	for j, sel := range e.outSel {
		ov := e.cnf.newVar()
		for wi, sv := range sel {
			e.cnf.add(-sv, -w[wi], ov)
			e.cnf.add(-sv, w[wi], -ov)
		}
		outVars[j] = ov
	}
	return outVars, e.cnf.err
}

func (e *windowEncoding) decode(model []int8) ([]Gate, []int, error) {
	pick := func(xs []int) (int, error) {
		for i, v := range xs {
			if model[v] > 0 {
				return i, nil
			}
		}
		return -1, errors.New("no selected variable in one-hot choice")
	}
	ops := [...]string{"and", "or", "not"}
	gates := make([]Gate, len(e.gates))
	for i, gv := range e.gates {
		opIdx, err := pick(gv.op)
		if err != nil {
			return nil, nil, err
		}
		aIdx, err := pick(gv.a)
		if err != nil {
			return nil, nil, err
		}
		bIdx, err := pick(gv.b)
		if err != nil {
			return nil, nil, err
		}
		op := ops[opIdx]
		if op == "not" {
			bIdx = -1
		}
		gates[i] = Gate{Op: op, A: aIdx, B: bIdx}
	}
	outs := make([]int, len(e.outSel))
	for j, sel := range e.outSel {
		oi, err := pick(sel)
		if err != nil {
			return nil, nil, err
		}
		outs[j] = oi
	}
	return gates, outs, nil
}

// synthesizeWindowPlain searches for a targetK-gate replacement matching the
// window's exact input->output behavior on all observed rows of spec.
func synthesizeWindowPlain(ctx context.Context, spec Spec, c Circuit, ws windowSpec, targetK int, allowNot bool, solve SolveFunc) (Circuit, bool, error) {
	if len(ws.winOutputs) == 0 || len(ws.winInputs) == 0 {
		return Circuit{}, false, nil
	}
	e, ok := newWindowEncoding(len(ws.winInputs), len(ws.winOutputs), targetK, allowNot)
	if !ok {
		return Circuit{}, false, nil
	}

	// Collect distinct observed (inPattern -> outPattern) pairs.
	seen := map[string]bool{}
	wires := make([]bool, spec.N+len(c.Gates))
	inVals := make([]bool, len(ws.winInputs))
	keyBuf := make([]byte, len(ws.winInputs))
	for row := range spec.Labels {
		if row&255 == 0 {
			if err := ctx.Err(); err != nil {
				return Circuit{}, false, err
			}
		}
		c.EvalRow(spec.N, func(w int) bool { return spec.Bit(row, w) }, wires)
		for i, wi := range ws.winInputs {
			v := wires[wi]
			inVals[i] = v
			if v {
				keyBuf[i] = '1'
			} else {
				keyBuf[i] = '0'
			}
		}
		key := string(keyBuf)
		if seen[key] {
			continue
		}
		seen[key] = true
		outVars, err := e.addWindowEval(inVals)
		if err != nil {
			return Circuit{}, false, err
		}
		for j, ow := range ws.winOutputs {
			if wires[ow] {
				e.cnf.add(outVars[j])
			} else {
				e.cnf.add(-outVars[j])
			}
		}
		if e.cnf.err != nil {
			return Circuit{}, false, e.cnf.err
		}
	}

	model, sat, err := solve(ctx, &e.cnf)
	if err != nil || !sat {
		return Circuit{}, false, err
	}
	if err := e.cnf.validateModel(model); err != nil {
		return Circuit{}, false, err
	}
	repGates, repOuts, err := e.decode(model)
	if err != nil {
		return Circuit{}, false, err
	}
	cand := spliceWindow(c, spec.N, ws, repGates, repOuts)
	failRow, err := spec.Verify(ctx, cand)
	if err != nil || failRow >= 0 {
		return Circuit{}, false, err
	}
	return cand, true, nil
}

// synthesizeWindowODC searches for a targetK-gate replacement using observability
// don't-cares: downstream gates to c.Output are Tseitin-encoded in the SAT query
// and rows are added via CEGAR until full-table replay passes or UNSAT.
func synthesizeWindowODC(ctx context.Context, spec Spec, c Circuit, ws windowSpec, targetK int, allowNot bool, solve SolveFunc) (Circuit, bool, error) {
	if len(ws.winOutputs) == 0 || len(ws.winInputs) == 0 {
		return Circuit{}, false, nil
	}
	e, ok := newWindowEncoding(len(ws.winInputs), len(ws.winOutputs), targetK, allowNot)
	if !ok {
		return Circuit{}, false, nil
	}

	winStart := spec.N + ws.start
	winEnd := spec.N + ws.start + ws.winLen
	outIdxByWire := make(map[int]int, len(ws.winOutputs))
	for j, ow := range ws.winOutputs {
		outIdxByWire[ow] = j
	}

	// Identify downstream gates in the cone of c.Output so we only Tseitin-encode needed gates.
	neededDown := make([]bool, len(c.Gates))
	if c.Output >= winEnd && c.Output < spec.N+len(c.Gates) {
		neededDown[c.Output-spec.N] = true
		for i := c.Output - spec.N; i >= ws.start+ws.winLen; i-- {
			if !neededDown[i] {
				continue
			}
			g := c.Gates[i]
			if g.A >= winEnd {
				neededDown[g.A-spec.N] = true
			}
			if g.Op != "not" && g.B >= winEnd {
				neededDown[g.B-spec.N] = true
			}
		}
	}

	wires := make([]bool, spec.N+len(c.Gates))
	inVals := make([]bool, len(ws.winInputs))
	addedRow := make([]bool, len(spec.Labels))

	addRow := func(row int) error {
		if addedRow[row] {
			return nil
		}
		addedRow[row] = true
		// Evaluate original prefix wires < winStart concretely on this row.
		for i := 0; i < spec.N; i++ {
			wires[i] = spec.Bit(row, i)
		}
		for i := 0; i < ws.start; i++ {
			g := c.Gates[i]
			var v bool
			switch {
			case g.A < 0:
				v = g.Op != "or"
			case g.Op == "not":
				v = !wires[g.A]
			case g.Op == "and":
				v = wires[g.A] && wires[g.B]
			default:
				v = wires[g.A] || wires[g.B]
			}
			wires[spec.N+i] = v
		}
		for i, wi := range ws.winInputs {
			inVals[i] = wires[wi]
		}
		outVars, err := e.addWindowEval(inVals)
		if err != nil {
			return err
		}

		// Map wire index -> CNF literal (positive/negative) or 0 if not yet allocated.
		constTrue := e.cnf.newVar()
		e.cnf.add(constTrue)
		wireVar := make([]int, spec.N+len(c.Gates))
		getWireLit := func(wi int) int {
			if wi < winStart {
				if wires[wi] {
					return constTrue
				}
				return -constTrue
			}
			if wi < winEnd {
				return outVars[outIdxByWire[wi]]
			}
			return wireVar[wi]
		}

		for i := ws.start + ws.winLen; i < len(c.Gates); i++ {
			if !neededDown[i] {
				continue
			}
			g := c.Gates[i]
			v := e.cnf.newVar()
			switch {
			case g.A < 0:
				if g.Op != "or" {
					e.cnf.add(v)
				} else {
					e.cnf.add(-v)
				}
			case g.Op == "not":
				a := getWireLit(g.A)
				e.cnf.add(a, v)
				e.cnf.add(-a, -v)
			case g.Op == "and":
				a, b := getWireLit(g.A), getWireLit(g.B)
				e.cnf.add(-v, a)
				e.cnf.add(-v, b)
				e.cnf.add(-a, -b, v)
			default: // or
				a, b := getWireLit(g.A), getWireLit(g.B)
				e.cnf.add(-a, v)
				e.cnf.add(-b, v)
				e.cnf.add(a, b, -v)
			}
			wireVar[spec.N+i] = v
			if e.cnf.err != nil {
				return e.cnf.err
			}
		}

		var finalLit int
		if c.Output < spec.N+len(c.Gates) {
			finalLit = getWireLit(c.Output)
		} else {
			finalLit = -constTrue
		}
		if spec.Labels[row] {
			e.cnf.add(finalLit)
		} else {
			e.cnf.add(-finalLit)
		}
		return e.cnf.err
	}

	// Seed CEGAR with up to 4 representative rows (first/last 0 and 1).
	seed0, seed1 := false, false
	for r := 0; r < len(spec.Labels) && (!seed0 || !seed1); r++ {
		if r&255 == 0 {
			if err := ctx.Err(); err != nil {
				return Circuit{}, false, err
			}
		}
		if spec.Labels[r] && !seed1 {
			seed1 = true
			if err := addRow(r); err != nil {
				return Circuit{}, false, err
			}
		} else if !spec.Labels[r] && !seed0 {
			seed0 = true
			if err := addRow(r); err != nil {
				return Circuit{}, false, err
			}
		}
	}
	seed0, seed1 = false, false
	for r := len(spec.Labels) - 1; r >= 0 && (!seed0 || !seed1); r-- {
		if r&255 == 0 {
			if err := ctx.Err(); err != nil {
				return Circuit{}, false, err
			}
		}
		if spec.Labels[r] && !seed1 {
			seed1 = true
			if err := addRow(r); err != nil {
				return Circuit{}, false, err
			}
		} else if !spec.Labels[r] && !seed0 {
			seed0 = true
			if err := addRow(r); err != nil {
				return Circuit{}, false, err
			}
		}
	}

	for {
		if err := ctx.Err(); err != nil {
			return Circuit{}, false, err
		}
		model, sat, err := solve(ctx, &e.cnf)
		if err != nil {
			return Circuit{}, false, err
		}
		if err := ctx.Err(); err != nil {
			return Circuit{}, false, err
		}
		if !sat {
			return Circuit{}, false, nil
		}
		if err := e.cnf.validateModel(model); err != nil {
			return Circuit{}, false, err
		}
		repGates, repOuts, err := e.decode(model)
		if err != nil {
			return Circuit{}, false, err
		}
		cand := spliceWindow(c, spec.N, ws, repGates, repOuts)
		failRow, err := spec.Verify(ctx, cand)
		if err != nil {
			return Circuit{}, false, err
		}
		if failRow < 0 {
			return cand, true, nil
		}
		if addedRow[failRow] {
			return Circuit{}, false, fmt.Errorf("ODC solver repeated counterexample row %d", failRow)
		}
		if err := addRow(failRow); err != nil {
			return Circuit{}, false, err
		}
	}
}

func stopFileTriggered(path string) bool {
	if path == "" {
		return false
	}
	_, err := os.Stat(path)
	return err == nil
}

// Resynthesize iteratively improves initial using SAT window resynthesis.
// Every candidate is replayed on every row of spec before acceptance.
func Resynthesize(ctx context.Context, spec Spec, initial Circuit, opts ResynthOptions, solve SolveFunc) (ResynthResult, error) {
	if solve == nil {
		return ResynthResult{}, errors.New("solver must not be nil")
	}
	if opts.MaxInputs < 0 || opts.MaxWindows < 0 || opts.Timeout < 0 {
		return ResynthResult{}, errors.New("max-inputs, max-windows, and timeout must be non-negative")
	}
	if err := initial.Validate(spec.N); err != nil {
		return ResynthResult{}, fmt.Errorf("invalid initial circuit: %w", err)
	}

	// Validate and deduplicate -force-in primary-input wire indices (< spec.N).
	forceInSeen := make(map[int]bool, len(opts.ForceIn))
	forceIn := make([]int, 0, len(opts.ForceIn))
	for _, w := range opts.ForceIn {
		if w < 0 || w >= spec.N {
			return ResynthResult{}, fmt.Errorf("-force-in wire %d out of primary-input range [0, %d)", w, spec.N)
		}
		if !forceInSeen[w] {
			forceInSeen[w] = true
			forceIn = append(forceIn, w)
		}
	}
	sort.Ints(forceIn)
	if opts.MaxInputs > 0 && len(forceIn) > opts.MaxInputs {
		return ResynthResult{}, fmt.Errorf("-force-in specifies %d distinct wires, exceeding -max-inputs=%d", len(forceIn), opts.MaxInputs)
	}

	runCtx := ctx
	var cancel context.CancelFunc
	if opts.Timeout > 0 {
		runCtx, cancel = context.WithTimeout(ctx, opts.Timeout)
	} else {
		runCtx, cancel = context.WithCancel(ctx)
	}
	defer cancel()

	failRow, err := spec.Verify(runCtx, initial)
	if err != nil {
		return ResynthResult{}, fmt.Errorf("verify initial circuit: %w", err)
	}
	if failRow >= 0 {
		return ResynthResult{}, fmt.Errorf("initial circuit disagrees with spec at row %d", failRow)
	}
	if opts.MaxWin <= 0 {
		opts.MaxWin = 6
	}
	if opts.Workers <= 0 {
		opts.Workers = 1
	}

	pruned := initial.PruneDead(spec.N)
	res := ResynthResult{
		InitialGates: len(initial.Gates),
		FinalGates:   len(pruned.Gates),
		Circuit:      pruned,
	}
	if len(pruned.Gates) == 0 {
		return res, nil
	}

	var stopped atomic.Bool
	if stopFileTriggered(opts.StopFile) {
		stopped.Store(true)
		res.Stopped = true
		return res, nil
	}

	// Background stop-file watcher cancels runCtx so in-flight SAT calls and CEGAR loops abort promptly.
	watchDone := make(chan struct{})
	if opts.StopFile != "" {
		go func() {
			ticker := time.NewTicker(50 * time.Millisecond)
			defer ticker.Stop()
			for {
				select {
				case <-watchDone:
					return
				case <-runCtx.Done():
					return
				case <-ticker.C:
					if stopFileTriggered(opts.StopFile) {
						stopped.Store(true)
						cancel()
						return
					}
				}
			}
		}()
	}

	var mu sync.Mutex
	best := pruned.Clone()
	improvements := 0
	plateauMoves := 0
	var fatalErr error
	var windowsTried atomic.Int64

	recordFatal := func(err error) {
		mu.Lock()
		if fatalErr == nil {
			fatalErr = err
		}
		mu.Unlock()
		cancel()
	}

	isNonFatalErr := func(err error) bool {
		return errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) || errors.Is(err, errCNFStorageLimit) || runCtx.Err() != nil
	}

	const maxConsecutiveSkips = 256

	workerFn := func(workerID int) {
		rng := rand.New(rand.NewSource(opts.Seed + int64(workerID)*1000003 + 17))
		skips := 0
		for {
			if runCtx.Err() != nil {
				return
			}
			if stopFileTriggered(opts.StopFile) {
				stopped.Store(true)
				cancel()
				return
			}
			if opts.MaxWindows > 0 && int(windowsTried.Load()) >= opts.MaxWindows {
				return
			}

			mu.Lock()
			cur := best.Clone()
			mu.Unlock()
			if len(cur.Gates) == 0 {
				return
			}

			ordered := cur.RandomTopoOrder(spec.N, rng)
			maxW := opts.MaxWin
			if maxW > len(ordered.Gates) {
				maxW = len(ordered.Gates)
			}
			winLen := 1 + rng.Intn(maxW)
			start := rng.Intn(len(ordered.Gates) - winLen + 1)
			ws := extractWindow(ordered, spec.N, start, winLen, forceIn)
			if len(ws.winOutputs) == 0 || len(ws.winInputs) == 0 || (opts.MaxInputs > 0 && len(ws.winInputs) > opts.MaxInputs) {
				skips++
				if skips >= maxConsecutiveSkips {
					return
				}
				continue
			}
			skips = 0

			wIdx := windowsTried.Add(1)
			if opts.MaxWindows > 0 && int(wIdx) > opts.MaxWindows {
				windowsTried.Add(-1)
				return
			}

			// First try strictly smaller replacement (winLen - 1).
			var cand Circuit
			var ok bool
			var wErr error
			if opts.ODC {
				cand, ok, wErr = synthesizeWindowODC(runCtx, spec, ordered, ws, winLen-1, opts.AllowNot, solve)
			} else {
				cand, ok, wErr = synthesizeWindowPlain(runCtx, spec, ordered, ws, winLen-1, opts.AllowNot, solve)
			}
			if wErr != nil {
				if !isNonFatalErr(wErr) {
					recordFatal(wErr)
					return
				}
				continue
			}
			if ok {
				mu.Lock()
				if len(cand.Gates) < len(best.Gates) {
					best = cand
					improvements++
				}
				mu.Unlock()
				continue
			}

			// Optional plateau move (same size replacement to escape local minima).
			if opts.Plateau && runCtx.Err() == nil && !stopFileTriggered(opts.StopFile) {
				if opts.ODC {
					cand, ok, wErr = synthesizeWindowODC(runCtx, spec, ordered, ws, winLen, opts.AllowNot, solve)
				} else {
					cand, ok, wErr = synthesizeWindowPlain(runCtx, spec, ordered, ws, winLen, opts.AllowNot, solve)
				}
				if wErr != nil {
					if !isNonFatalErr(wErr) {
						recordFatal(wErr)
						return
					}
					continue
				}
				if ok {
					mu.Lock()
					if len(cand.Gates) < len(best.Gates) {
						best = cand
						improvements++
					} else if len(cand.Gates) == len(best.Gates) {
						best = cand
						plateauMoves++
					}
					mu.Unlock()
				}
			}
		}
	}

	var wg sync.WaitGroup
	for w := 0; w < opts.Workers; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			workerFn(id)
		}(w)
	}
	wg.Wait()
	close(watchDone)

	if fatalErr != nil {
		return ResynthResult{}, fatalErr
	}

	res.Circuit = best
	res.FinalGates = len(best.Gates)
	res.WindowsTried = int(windowsTried.Load())
	res.Improvements = improvements
	res.PlateauMoves = plateauMoves
	res.Stopped = stopped.Load()
	res.TimedOut = !res.Stopped && errors.Is(runCtx.Err(), context.DeadlineExceeded)
	return res, nil
}
