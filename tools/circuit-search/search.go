package main

import (
	"context"
	"fmt"
	"math"
	"math/bits"
	"math/rand/v2"
	"strings"
	"sync"
	"time"
)

const (
	numInputs = 6
	maxGates  = 64
)

// Gate opcodes matching PEqualNP.CircuitLowerBounds.GateOp.
const (
	OpAnd uint8 = 0
	OpOr  uint8 = 1
	OpNot uint8 = 2
)

// SixInputMasks are the 64-row bit-parallel truth vectors for input wires 0..5,
// where row r has wire i equal to (r >> i) & 1.
var SixInputMasks = [numInputs]uint64{
	0xAAAAAAAAAAAAAAAA,
	0xCCCCCCCCCCCCCCCC,
	0xF0F0F0F0F0F0F0F0,
	0xFF00FF00FF00FF00,
	0xFFFF0000FFFF0000,
	0xFFFFFFFF00000000,
}

// Gate is one gate in a Lean PEqualNP.CircuitLowerBounds.Circuit literal.
type Gate struct {
	Op     string `json:"op"`
	Inputs []int  `json:"inputs"`
}

// Circuit is a verified 6-input Boolean circuit witness.
type Circuit struct {
	Gates  []Gate `json:"gates"`
	Output int    `json:"output"`
}

// FormatLean formats the circuit in the exact positional Lean literal syntax
// accepted by `tools/pnp-emit witness`: `⟨[⟨.or, [0, 4]⟩, ...], out⟩`.
func (c Circuit) FormatLean() string {
	var b strings.Builder
	b.WriteString("⟨[")
	for i, g := range c.Gates {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString("⟨.")
		b.WriteString(g.Op)
		b.WriteString(", [")
		for j, in := range g.Inputs {
			if j > 0 {
				b.WriteString(", ")
			}
			fmt.Fprintf(&b, "%d", in)
		}
		b.WriteString("]⟩")
	}
	fmt.Fprintf(&b, "], %d⟩", c.Output)
	return b.String()
}

// VerifyCircuit independently verifies FanInTwo, ReadsBack, gate/NOT caps, and
// exact bit-parallel truth-table equivalence on all care rows.
func VerifyCircuit(c Circuit, target, careMask uint64, maxG, maxNot int) (int, error) {
	if maxG < 0 || maxG > maxGates {
		return 0, fmt.Errorf("invalid maxGates %d", maxG)
	}
	if len(c.Gates) > maxG {
		return 0, fmt.Errorf("gate count %d exceeds maxGates %d", len(c.Gates), maxG)
	}
	wires := make([]uint64, numInputs+len(c.Gates))
	copy(wires[:numInputs], SixInputMasks[:])
	notCount := 0
	for i, g := range c.Gates {
		limit := numInputs + i
		switch g.Op {
		case "and":
			if len(g.Inputs) != 2 {
				return 0, fmt.Errorf("gate %d (.and) has %d inputs, want 2", i, len(g.Inputs))
			}
			a, b := g.Inputs[0], g.Inputs[1]
			if a < 0 || a >= limit || b < 0 || b >= limit {
				return 0, fmt.Errorf("gate %d (.and) input out of range [0, %d): %v", i, limit, g.Inputs)
			}
			wires[limit] = wires[a] & wires[b]
		case "or":
			if len(g.Inputs) != 2 {
				return 0, fmt.Errorf("gate %d (.or) has %d inputs, want 2", i, len(g.Inputs))
			}
			a, b := g.Inputs[0], g.Inputs[1]
			if a < 0 || a >= limit || b < 0 || b >= limit {
				return 0, fmt.Errorf("gate %d (.or) input out of range [0, %d): %v", i, limit, g.Inputs)
			}
			wires[limit] = wires[a] | wires[b]
		case "not":
			if len(g.Inputs) != 1 {
				return 0, fmt.Errorf("gate %d (.not) has %d inputs, want 1", i, len(g.Inputs))
			}
			a := g.Inputs[0]
			if a < 0 || a >= limit {
				return 0, fmt.Errorf("gate %d (.not) input out of range [0, %d): %v", i, limit, g.Inputs)
			}
			notCount++
			wires[limit] = ^wires[a]
		default:
			return 0, fmt.Errorf("gate %d: unsupported op %q", i, g.Op)
		}
	}
	if maxNot >= 0 && notCount > maxNot {
		return notCount, fmt.Errorf("not-gate count %d exceeds maxNot %d", notCount, maxNot)
	}
	if c.Output < 0 || c.Output >= len(wires) {
		return notCount, fmt.Errorf("output wire %d out of range [0, %d)", c.Output, len(wires))
	}
	if diff := (wires[c.Output] ^ target) & careMask; diff != 0 {
		return notCount, fmt.Errorf("truth-table mismatch on %d care rows (mask=0x%016x)", bits.OnesCount64(diff), diff)
	}
	return notCount, nil
}

// Config controls the anytime CGP/SA + UCB1 + ODC circuit search.
type Config struct {
	Target   uint64
	CareMask uint64
	MaxGates int
	MaxNot   int // < 0 means unlimited
	Workers  int
	Timeout  time.Duration
	MaxSteps int64 // 0 means unlimited until Timeout
	Seed     uint64
	Shrink   bool
}

// Validate checks search configuration bounds fail-closed.
func (cfg Config) Validate() error {
	if cfg.MaxGates < 0 || cfg.MaxGates > maxGates {
		return fmt.Errorf("max-gates must be in [0, %d] (got %d)", maxGates, cfg.MaxGates)
	}
	if cfg.MaxNot < -1 {
		return fmt.Errorf("max-not must be >= -1 (got %d)", cfg.MaxNot)
	}
	if cfg.Workers <= 0 || cfg.Workers > 64 {
		return fmt.Errorf("workers must be in [1, 64] (got %d)", cfg.Workers)
	}
	if cfg.Timeout < 0 {
		return fmt.Errorf("timeout must be >= 0")
	}
	if cfg.MaxSteps < 0 {
		return fmt.Errorf("max-steps must be >= 0")
	}
	if cfg.Timeout == 0 && cfg.MaxSteps == 0 {
		return fmt.Errorf("timeout and max-steps cannot both be 0")
	}
	return nil
}

// Result is the outcome of a circuit search run.
type Result struct {
	Found       bool     `json:"found"`
	Gates       int      `json:"gates"`
	NotCount    int      `json:"not_count"`
	BestEnergy  int      `json:"best_energy"`
	Steps       int64    `json:"steps"`
	ElapsedMS   int64    `json:"elapsed_ms"`
	CircuitLean string   `json:"circuit_lean,omitempty"`
	Witness     *Circuit `json:"witness,omitempty"`
}

// Search runs parallel bit-parallel CGP/SA workers with UCB1 operator bandits
// and ODC care-mask guidance until an exact witness is found or budgets expire.
func Search(ctx context.Context, cfg Config) (Result, error) {
	if err := cfg.Validate(); err != nil {
		return Result{}, err
	}
	start := time.Now()

	// Fast-path: check if an existing input wire already satisfies target on careMask.
	for w := 0; w < numInputs; w++ {
		if ((SixInputMasks[w] ^ cfg.Target) & cfg.CareMask) == 0 {
			c := Circuit{Gates: []Gate{}, Output: w}
			return Result{
				Found:       true,
				Gates:       0,
				NotCount:    0,
				BestEnergy:  0,
				Steps:       1,
				ElapsedMS:   time.Since(start).Milliseconds(),
				CircuitLean: c.FormatLean(),
				Witness:     &c,
			}, nil
		}
	}
	if cfg.MaxGates == 0 {
		bestE := 64
		for w := 0; w < numInputs; w++ {
			if e := bits.OnesCount64((SixInputMasks[w] ^ cfg.Target) & cfg.CareMask); e < bestE {
				bestE = e
			}
		}
		return Result{
			Found:      false,
			BestEnergy: bestE,
			Steps:      1,
			ElapsedMS:  time.Since(start).Milliseconds(),
		}, nil
	}

	searchCtx := ctx
	var cancel context.CancelFunc
	if cfg.Timeout > 0 {
		searchCtx, cancel = context.WithTimeout(ctx, cfg.Timeout)
	} else {
		searchCtx, cancel = context.WithCancel(ctx)
	}
	defer cancel()

	deterministic := cfg.Timeout == 0 && cfg.MaxSteps > 0
	results := make([]workerResult, cfg.Workers)
	var wg sync.WaitGroup
	for w := 0; w < cfg.Workers; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			seed := cfg.Seed + uint64(id)*0x9E3779B97F4A7C15 + 1
			out := runWorker(searchCtx, cfg, seed)
			results[id] = out
			if out.found && !deterministic {
				cancel()
			}
		}(w)
	}
	wg.Wait()

	var totalSteps int64
	bestE := 65
	var bestFound *Circuit
	bestFoundNot := 0
	for i := range results {
		r := &results[i]
		totalSteps += r.steps
		if r.bestE < bestE {
			bestE = r.bestE
		}
		if r.found {
			cand := r.circuit
			if cfg.Shrink {
				cand = pruneDeadGates(cand)
			}
			candNot := countNotGates(cand)
			if bestFound == nil || len(cand.Gates) < len(bestFound.Gates) ||
				(len(cand.Gates) == len(bestFound.Gates) && candNot < bestFoundNot) {
				cCopy := cand
				bestFound = &cCopy
				bestFoundNot = candNot
			}
		}
	}

	if bestFound != nil {
		c := *bestFound
		nc, err := VerifyCircuit(c, cfg.Target, cfg.CareMask, cfg.MaxGates, cfg.MaxNot)
		if err != nil {
			return Result{}, fmt.Errorf("internal verification failed: %w", err)
		}
		return Result{
			Found:       true,
			Gates:       len(c.Gates),
			NotCount:    nc,
			BestEnergy:  0,
			Steps:       totalSteps,
			ElapsedMS:   time.Since(start).Milliseconds(),
			CircuitLean: c.FormatLean(),
			Witness:     &c,
		}, nil
	}

	return Result{
		Found:      false,
		BestEnergy: bestE,
		Steps:      totalSteps,
		ElapsedMS:  time.Since(start).Milliseconds(),
	}, nil
}

type flatNet struct {
	nGates   int
	op       [maxGates]uint8
	inA      [maxGates]uint8
	inB      [maxGates]uint8
	out      uint8
	notCount int
	wires    [numInputs + maxGates]uint64
}

func (net *flatNet) evalAll() {
	copy(net.wires[:numInputs], SixInputMasks[:])
	for i := 0; i < net.nGates; i++ {
		w := numInputs + i
		switch net.op[i] {
		case OpAnd:
			net.wires[w] = net.wires[net.inA[i]] & net.wires[net.inB[i]]
		case OpOr:
			net.wires[w] = net.wires[net.inA[i]] | net.wires[net.inB[i]]
		case OpNot:
			net.wires[w] = ^net.wires[net.inA[i]]
		}
	}
}

func (net *flatNet) evalFrom(startGate int) {
	for i := startGate; i < net.nGates; i++ {
		w := numInputs + i
		switch net.op[i] {
		case OpAnd:
			net.wires[w] = net.wires[net.inA[i]] & net.wires[net.inB[i]]
		case OpOr:
			net.wires[w] = net.wires[net.inA[i]] | net.wires[net.inB[i]]
		case OpNot:
			net.wires[w] = ^net.wires[net.inA[i]]
		}
	}
}

func countNotGates(c Circuit) int {
	n := 0
	for _, g := range c.Gates {
		if g.Op == "not" {
			n++
		}
	}
	return n
}

func (net *flatNet) bestWire(target, care uint64) (uint8, int) {
	total := numInputs + net.nGates
	bestW := uint8(0)
	bestE := 65
	for w := 0; w < total; w++ {
		e := bits.OnesCount64((net.wires[w] ^ target) & care)
		if e < bestE {
			bestE = e
			bestW = uint8(w)
			if e == 0 {
				return bestW, 0
			}
		}
	}
	return bestW, bestE
}

func (net *flatNet) toCircuit() Circuit {
	gates := make([]Gate, net.nGates)
	for i := 0; i < net.nGates; i++ {
		switch net.op[i] {
		case OpAnd:
			gates[i] = Gate{Op: "and", Inputs: []int{int(net.inA[i]), int(net.inB[i])}}
		case OpOr:
			gates[i] = Gate{Op: "or", Inputs: []int{int(net.inA[i]), int(net.inB[i])}}
		case OpNot:
			gates[i] = Gate{Op: "not", Inputs: []int{int(net.inA[i])}}
		}
	}
	return Circuit{Gates: gates, Output: int(net.out)}
}

// pruneDeadGates removes gates not reachable from c.Output and re-indexes wires.
func pruneDeadGates(c Circuit) Circuit {
	n := len(c.Gates)
	if n == 0 || c.Output < numInputs {
		return Circuit{Gates: []Gate{}, Output: c.Output}
	}
	used := make([]bool, n)
	var mark func(w int)
	mark = func(w int) {
		if w < numInputs {
			return
		}
		g := w - numInputs
		if g < 0 || g >= n || used[g] {
			return
		}
		used[g] = true
		for _, in := range c.Gates[g].Inputs {
			mark(in)
		}
	}
	mark(c.Output)

	remap := make([]int, numInputs+n)
	for i := 0; i < numInputs; i++ {
		remap[i] = i
	}
	var pruned []Gate
	for i := 0; i < n; i++ {
		if !used[i] {
			continue
		}
		g := c.Gates[i]
		newIns := make([]int, len(g.Inputs))
		for j, in := range g.Inputs {
			newIns[j] = remap[in]
		}
		remap[numInputs+i] = numInputs + len(pruned)
		pruned = append(pruned, Gate{Op: g.Op, Inputs: newIns})
	}
	return Circuit{Gates: pruned, Output: remap[c.Output]}
}

type ucbBandit struct {
	pulls  [5]float64
	reward [5]float64
	total  float64
}

func (b *ucbBandit) selectArm(rng *rand.Rand) int {
	for i := 0; i < 5; i++ {
		if b.pulls[i] == 0 {
			return i
		}
	}
	// 5% uniform exploration floor so no operator starves.
	if rng.Float64() < 0.05 {
		return rng.IntN(5)
	}
	bestArm := 0
	bestScore := -1.0
	logN := math.Log(b.total)
	for i := 0; i < 5; i++ {
		mean := b.reward[i] / b.pulls[i]
		score := mean + 0.7*math.Sqrt(logN/b.pulls[i])
		if score > bestScore {
			bestScore = score
			bestArm = i
		}
	}
	return bestArm
}

func (b *ucbBandit) update(arm int, r float64) {
	b.pulls[arm]++
	b.reward[arm] += r
	b.total++
}

func initRandomNet(rng *rand.Rand, nGates, maxNot int) flatNet {
	var net flatNet
	net.nGates = nGates
	allowNot := maxNot != 0
	for i := 0; i < nGates; i++ {
		limit := numInputs + i
		op := uint8(rng.IntN(2))
		if allowNot && (maxNot < 0 || net.notCount < maxNot) && rng.IntN(5) == 0 {
			op = OpNot
			net.notCount++
		}
		net.op[i] = op
		net.inA[i] = uint8(rng.IntN(limit))
		net.inB[i] = uint8(rng.IntN(limit))
	}
	net.out = uint8(numInputs + nGates - 1)
	net.evalAll()
	return net
}

func pickOp(rng *rand.Rand, curOp uint8, notCount, maxNot int) (uint8, int) {
	canAddNot := maxNot < 0 || notCount < maxNot
	if curOp == OpNot {
		// Switching away from NOT always frees a NOT slot.
		if rng.IntN(2) == 0 {
			return OpAnd, notCount - 1
		}
		return OpOr, notCount - 1
	}
	if canAddNot && rng.IntN(4) == 0 {
		return OpNot, notCount + 1
	}
	if curOp == OpAnd {
		return OpOr, notCount
	}
	return OpAnd, notCount
}

// computeODCSensitivity propagates error care masks backwards from net.out.
func computeODCSensitivity(net *flatNet, errMask uint64, sens *[numInputs + maxGates]uint64) {
	total := numInputs + net.nGates
	for i := 0; i < total; i++ {
		sens[i] = 0
	}
	sens[net.out] = errMask
	for i := net.nGates - 1; i >= 0; i-- {
		s := sens[numInputs+i]
		if s == 0 {
			continue
		}
		a := net.inA[i]
		b := net.inB[i]
		switch net.op[i] {
		case OpAnd:
			sens[a] |= s & net.wires[b]
			sens[b] |= s & net.wires[a]
		case OpOr:
			sens[a] |= s & ^net.wires[b]
			sens[b] |= s & ^net.wires[a]
		case OpNot:
			sens[a] |= s
		}
	}
}

type workerResult struct {
	found   bool
	circuit Circuit
	bestE   int
	steps   int64
}

func runWorker(ctx context.Context, cfg Config, seed uint64) workerResult {
	rng := rand.New(rand.NewPCG(seed, seed^0xD6E8FEB86659FD93))
	net := initRandomNet(rng, cfg.MaxGates, cfg.MaxNot)
	bestW, curE := net.bestWire(cfg.Target, cfg.CareMask)
	net.out = bestW
	bestE := curE
	bestNet := net

	if curE == 0 {
		return workerResult{found: true, circuit: net.toCircuit(), bestE: 0, steps: 1}
	}

	var bandit ucbBandit
	var sens [numInputs + maxGates]uint64
	temp := 2.5
	const minTemp = 0.15
	stagnation := 0
	var steps int64

	for {
		if cfg.MaxSteps > 0 && steps >= cfg.MaxSteps {
			break
		}
		if steps&1023 == 0 {
			select {
			case <-ctx.Done():
				return workerResult{found: false, bestE: bestE, steps: steps}
			default:
			}
		}
		steps++

		arm := bandit.selectArm(rng)
		var g1, g2 int
		var oldOp1, oldA1, oldB1 uint8
		var oldOp2, oldA2, oldB2 uint8
		oldOut := net.out
		oldNot := net.notCount
		minChanged := net.nGates

		switch arm {
		case 0: // Single-gate point mutation
			g1 = rng.IntN(net.nGates)
			oldOp1, oldA1, oldB1 = net.op[g1], net.inA[g1], net.inB[g1]
			limit := numInputs + g1
			switch rng.IntN(3) {
			case 0:
				net.op[g1], net.notCount = pickOp(rng, net.op[g1], net.notCount, cfg.MaxNot)
			case 1:
				net.inA[g1] = uint8(rng.IntN(limit))
			default:
				if net.op[g1] == OpNot {
					net.inA[g1] = uint8(rng.IntN(limit))
				} else {
					net.inB[g1] = uint8(rng.IntN(limit))
				}
			}
			minChanged = g1

		case 1: // Both-input gate rewiring
			g1 = rng.IntN(net.nGates)
			oldOp1, oldA1, oldB1 = net.op[g1], net.inA[g1], net.inB[g1]
			limit := numInputs + g1
			net.inA[g1] = uint8(rng.IntN(limit))
			net.inB[g1] = uint8(rng.IntN(limit))
			minChanged = g1

		case 2: // ODC-guided active-gate rewiring
			errMask := (net.wires[net.out] ^ cfg.Target) & cfg.CareMask
			computeODCSensitivity(&net, errMask, &sens)
			// Collect sensitive gates
			candIdx := -1
			seen := 0
			for i := 0; i < net.nGates; i++ {
				if sens[numInputs+i] != 0 {
					seen++
					if rng.IntN(seen) == 0 {
						candIdx = i
					}
				}
			}
			if candIdx < 0 {
				candIdx = rng.IntN(net.nGates)
			}
			g1 = candIdx
			oldOp1, oldA1, oldB1 = net.op[g1], net.inA[g1], net.inB[g1]
			limit := numInputs + g1
			// Try a random replacement biased toward reducing gate sensitivity error
			s := sens[numInputs+g1]
			desired := net.wires[numInputs+g1] ^ s
			bestScore := 65
			bestOp, bestA, bestB := net.op[g1], net.inA[g1], net.inB[g1]
			bestNC := net.notCount
			for k := 0; k < 6; k++ {
				candOp := net.op[g1]
				candNC := net.notCount
				if k%2 == 0 {
					candOp, candNC = pickOp(rng, net.op[g1], net.notCount, cfg.MaxNot)
				}
				candA := uint8(rng.IntN(limit))
				candB := uint8(rng.IntN(limit))
				var val uint64
				switch candOp {
				case OpAnd:
					val = net.wires[candA] & net.wires[candB]
				case OpOr:
					val = net.wires[candA] | net.wires[candB]
				case OpNot:
					val = ^net.wires[candA]
				}
				sc := bits.OnesCount64((val ^ desired) & s)
				if sc < bestScore {
					bestScore = sc
					bestOp, bestA, bestB, bestNC = candOp, candA, candB, candNC
				}
			}
			net.op[g1], net.inA[g1], net.inB[g1], net.notCount = bestOp, bestA, bestB, bestNC
			minChanged = g1

		case 3: // Two-gate correlated kick
			g1 = rng.IntN(net.nGates)
			g2 = rng.IntN(net.nGates)
			oldOp1, oldA1, oldB1 = net.op[g1], net.inA[g1], net.inB[g1]
			oldOp2, oldA2, oldB2 = net.op[g2], net.inA[g2], net.inB[g2]
			lim1 := numInputs + g1
			net.op[g1], net.notCount = pickOp(rng, net.op[g1], net.notCount, cfg.MaxNot)
			net.inA[g1] = uint8(rng.IntN(lim1))
			if g2 != g1 {
				lim2 := numInputs + g2
				net.inB[g2] = uint8(rng.IntN(lim2))
				if g2 < g1 {
					minChanged = g2
				} else {
					minChanged = g1
				}
			} else {
				minChanged = g1
			}

		default: // Arm 4: Random wire-copy / op flip
			g1 = rng.IntN(net.nGates)
			oldOp1, oldA1, oldB1 = net.op[g1], net.inA[g1], net.inB[g1]
			net.op[g1], net.notCount = pickOp(rng, net.op[g1], net.notCount, cfg.MaxNot)
			minChanged = g1
		}

		net.evalFrom(minChanged)
		candOut, newE := net.bestWire(cfg.Target, cfg.CareMask)

		accept := false
		if newE <= curE {
			accept = true
		} else if temp > minTemp {
			delta := float64(newE - curE)
			if rng.Float64() < math.Exp(-delta/temp) {
				accept = true
			}
		}

		if accept {
			net.out = candOut
			reward := 0.0
			if newE < curE {
				reward = 1.0
				stagnation = 0
			} else if newE == curE {
				reward = 0.2
				stagnation++
			} else {
				stagnation++
			}
			bandit.update(arm, reward)
			curE = newE
			if curE < bestE {
				bestE = curE
				bestNet = net
				stagnation = 0
			}
			if curE == 0 {
				return workerResult{found: true, circuit: net.toCircuit(), bestE: 0, steps: steps}
			}
		} else {
			bandit.update(arm, 0.0)
			if arm == 3 && g2 != g1 {
				net.op[g2], net.inA[g2], net.inB[g2] = oldOp2, oldA2, oldB2
			}
			net.op[g1], net.inA[g1], net.inB[g1] = oldOp1, oldA1, oldB1
			net.out = oldOut
			net.notCount = oldNot
			net.evalFrom(minChanged)
			stagnation++
		}

		temp *= 0.99995
		if temp < minTemp {
			temp = minTemp
		}
		if stagnation > 50000 {
			// Reheat from bestNet or perform a fresh random restart to escape deep basins
			switch rng.IntN(3) {
			case 0:
				net = initRandomNet(rng, cfg.MaxGates, cfg.MaxNot)
				net.out, curE = net.bestWire(cfg.Target, cfg.CareMask)
			case 1:
				net = bestNet
				curE = bestE
			}
			if curE < bestE {
				bestE = curE
				bestNet = net
			}
			if curE == 0 {
				return workerResult{found: true, circuit: net.toCircuit(), bestE: 0, steps: steps}
			}
			temp = 2.0
			stagnation = 0
		}
	}

	return workerResult{found: false, bestE: bestE, steps: steps}
}
