package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"strings"
	"time"
)

// TargetColumn defines one named output target and its optional per-row care mask.
type TargetColumn struct {
	Name     string `json:"name"`
	Values   string `json:"values"`              // '0'/'1' bitstring of length 1<<Inputs
	CareMask string `json:"care_mask,omitempty"` // optional '0'/'1' bitstring; empty means all rows are care rows
}

// MultiOutputSpec describes a shared-tape multi-output circuit synthesis task
// with optional declared constant wires and per-output care masks (#455).
type MultiOutputSpec struct {
	Inputs    int            `json:"inputs"`
	Constants []bool         `json:"constants,omitempty"`
	SourcePin string         `json:"source_pin,omitempty"`
	Targets   []TargetColumn `json:"targets"`
}

// MultiCircuit is a shared forward AND/OR/NOT tape with one selected wire per target.
type MultiCircuit struct {
	Gates   []gate `json:"gates"`
	Outputs []int  `json:"outputs"`
}

func (g gate) MarshalJSON() ([]byte, error) {
	if g.op == "not" {
		return json.Marshal(struct {
			Op string `json:"op"`
			A  int    `json:"a"`
		}{Op: g.op, A: g.a})
	}
	return json.Marshal(struct {
		Op string `json:"op"`
		A  int    `json:"a"`
		B  int    `json:"b"`
	}{Op: g.op, A: g.a, B: g.b})
}

// MultiResult records synthesis/verification metadata for a MultiOutputSpec run.
type MultiResult struct {
	Status        string         `json:"status"` // "SAT" | "UNSAT" | "UNKNOWN"
	SourcePin     string         `json:"source_pin,omitempty"`
	Constants     []bool         `json:"constants,omitempty"`
	CareRowCounts map[string]int `json:"care_row_counts,omitempty"`
	ChosenOutputs map[string]int `json:"chosen_outputs,omitempty"`
	Circuit       *MultiCircuit  `json:"circuit,omitempty"`
	Calls         int            `json:"calls"`
	Rows          int            `json:"rows"`
	Vars          int            `json:"vars,omitempty"`
	Clauses       int            `json:"clauses,omitempty"`
	ElapsedMS     int64          `json:"elapsed_ms"`
	FailingOutput string         `json:"failing_output,omitempty"`
	FailingRow    *int           `json:"failing_row,omitempty"`
	Error         string         `json:"error,omitempty"`
}

// Validate checks MultiOutputSpec dimensions, target names, and bitstrings fail-closed.
func (s MultiOutputSpec) Validate() error {
	if s.Inputs < 1 || s.Inputs > 20 {
		return fmt.Errorf("inputs must be in [1, 20] (got %d)", s.Inputs)
	}
	rows := 1 << s.Inputs
	if len(s.Targets) == 0 {
		return errors.New("at least one target column is required")
	}
	seen := map[string]bool{}
	for i, t := range s.Targets {
		name := strings.TrimSpace(t.Name)
		if name == "" || name != t.Name {
			return fmt.Errorf("target[%d] name %q must be non-empty and trimmed", i, t.Name)
		}
		if seen[name] {
			return fmt.Errorf("duplicate target name %q", name)
		}
		seen[name] = true
		if len(t.Values) != rows || strings.Trim(t.Values, "01") != "" {
			return fmt.Errorf("target %q values must be a %d-bit 0/1 string", name, rows)
		}
		if t.CareMask != "" && (len(t.CareMask) != rows || strings.Trim(t.CareMask, "01") != "") {
			return fmt.Errorf("target %q care_mask must be empty or a %d-bit 0/1 string", name, rows)
		}
	}
	return nil
}

func (s MultiOutputSpec) totalInputWires() int {
	return s.Inputs + len(s.Constants)
}

func (s MultiOutputSpec) numRows() int {
	return 1 << s.Inputs
}

func (s MultiOutputSpec) cares(targetIdx, row int) bool {
	mask := s.Targets[targetIdx].CareMask
	return mask == "" || mask[row] == '1'
}

func (s MultiOutputSpec) want(targetIdx, row int) bool {
	return s.Targets[targetIdx].Values[row] == '1'
}

func (s MultiOutputSpec) careCounts() map[string]int {
	out := make(map[string]int, len(s.Targets))
	rows := s.numRows()
	for _, t := range s.Targets {
		if t.CareMask == "" {
			out[t.Name] = rows
			continue
		}
		cnt := 0
		for r := 0; r < rows; r++ {
			if t.CareMask[r] == '1' {
				cnt++
			}
		}
		out[t.Name] = cnt
	}
	return out
}

// Verify replays mc over all 1<<s.Inputs rows and checks each target on its care rows.
// Returns ("", -1, nil) on pass, or (targetName, row, nil) on the first counterexample.
func (s MultiOutputSpec) Verify(ctx context.Context, k int, mc MultiCircuit) (string, int, error) {
	if err := s.Validate(); err != nil {
		return "", -1, err
	}
	if len(mc.Gates) > k {
		return "", -1, fmt.Errorf("gate count %d exceeds cap %d", len(mc.Gates), k)
	}
	if len(mc.Outputs) != len(s.Targets) {
		return "", -1, fmt.Errorf("output count %d does not match target count %d", len(mc.Outputs), len(s.Targets))
	}
	baseWires := s.totalInputWires()
	totalWires := baseWires + len(mc.Gates)
	for i, g := range mc.Gates {
		if g.op != "and" && g.op != "or" && g.op != "not" {
			return "", -1, fmt.Errorf("unknown operation %q at gate %d", g.op, i)
		}
		if g.a < 0 || g.a >= baseWires+i || (g.op != "not" && (g.b < 0 || g.b >= baseWires+i)) {
			return "", -1, fmt.Errorf("invalid operand at gate %d", i)
		}
	}
	for ti, ow := range mc.Outputs {
		if ow < 0 || ow >= totalWires {
			return "", -1, fmt.Errorf("output %q wire %d out of range [0,%d)", s.Targets[ti].Name, ow, totalWires)
		}
	}

	w := make([]bool, totalWires)
	rows := s.numRows()
	for row := 0; row < rows; row++ {
		if row%256 == 0 {
			if err := ctx.Err(); err != nil {
				return "", -1, err
			}
		}
		for i := 0; i < s.Inputs; i++ {
			w[i] = row&(1<<i) != 0
		}
		for ci, cv := range s.Constants {
			w[s.Inputs+ci] = cv
		}
		for gi, g := range mc.Gates {
			switch g.op {
			case "not":
				w[baseWires+gi] = !w[g.a]
			case "and":
				w[baseWires+gi] = w[g.a] && w[g.b]
			case "or":
				w[baseWires+gi] = w[g.a] || w[g.b]
			}
		}
		for ti, ow := range mc.Outputs {
			if !s.cares(ti, row) {
				continue
			}
			if w[ow] != s.want(ti, row) {
				return s.Targets[ti].Name, row, nil
			}
		}
	}
	return "", -1, nil
}

type multiEncoding struct {
	formula
	baseWires int
	k         int
	one       int
	gates     []layer
	outSel    [][]int // outSel[target][wire] one-hot over [0, baseWires+k)
}

func newMultiEncoding(ctx context.Context, spec MultiOutputSpec, k int, options searchOptions) (*multiEncoding, error) {
	if k < 0 || k > maxCNFEntries/12 {
		return nil, fmt.Errorf("invalid gate bound %d", k)
	}
	baseWires := spec.totalInputWires()
	e := &multiEncoding{
		baseWires: baseWires,
		k:         k,
		formula:   formula{omitPruning: !options.pruneReapplications},
	}
	e.one = e.variable()
	e.add(e.one)

	for i := 0; i < k; i++ {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		g := layer{active: e.one}
		g.op = e.choice(e.one, 3) // AND, OR, NOT
		g.a = e.choice(e.one, baseWires+i)
		g.b = e.choice(e.one, baseWires+i)
		e.ordered(g.a, g.b, 0)
		for w := range g.a {
			e.add(-g.op[2], -g.a[w], g.b[w])
			e.add(-g.a[w], -g.b[w], g.op[2])
		}
		e.gates = append(e.gates, g)
		if e.err != nil {
			return nil, e.err
		}
	}
	totalWires := baseWires + k
	e.outSel = make([][]int, len(spec.Targets))
	for ti := range spec.Targets {
		e.outSel[ti] = e.choice(e.one, totalWires)
	}
	return e, e.err
}

func (e *multiEncoding) addRow(spec MultiOutputSpec, row int) error {
	w := make([]int, e.baseWires, e.baseWires+len(e.gates))
	for i := 0; i < spec.Inputs; i++ {
		if row&(1<<i) != 0 {
			w[i] = e.one
		} else {
			w[i] = -e.one
		}
	}
	for ci, cv := range spec.Constants {
		if cv {
			w[spec.Inputs+ci] = e.one
		} else {
			w[spec.Inputs+ci] = -e.one
		}
	}
	for _, g := range e.gates {
		a, b, o := e.variable(), e.variable(), e.variable()
		for j, v := range w {
			e.add(-g.a[j], -a, v)
			e.add(-g.a[j], a, -v)
			e.add(-g.b[j], -b, v)
			e.add(-g.b[j], b, -v)
		}
		e.add(-g.op[0], -o, a)
		e.add(-g.op[0], -o, b)
		e.add(-g.op[0], o, -a, -b)
		e.add(-g.op[1], o, -a)
		e.add(-g.op[1], o, -b)
		e.add(-g.op[1], -o, a, b)
		e.add(-g.op[2], -o, -a)
		e.add(-g.op[2], o, a)
		w = append(w, o)
	}
	for ti := range spec.Targets {
		if !spec.cares(ti, row) {
			continue
		}
		want := spec.want(ti, row)
		for wi, v := range w {
			lit := v
			if !want {
				lit = -v
			}
			e.add(-e.outSel[ti][wi], lit)
		}
	}
	return e.err
}

func (e *multiEncoding) decode(model []int8) MultiCircuit {
	selected := func(bits []int) int {
		for i, v := range bits {
			if model[v] > 0 {
				return i
			}
		}
		panic("invalid selection in validated multi-output model")
	}
	mc := MultiCircuit{
		Gates:   make([]gate, 0, len(e.gates)),
		Outputs: make([]int, len(e.outSel)),
	}
	for _, g := range e.gates {
		op := [...]string{"and", "or", "not"}[selected(g.op)]
		mc.Gates = append(mc.Gates, gate{op: op, a: selected(g.a), b: selected(g.b)})
	}
	for ti, sel := range e.outSel {
		mc.Outputs[ti] = selected(sel)
	}
	return mc
}

// synthesizeMultiOutput runs counterexample-directed multi-output synthesis
// over a shared k-gate tape with per-output care masks. Bounded timeouts or
// solver failures return Status="UNKNOWN" (never UNSAT).
func synthesizeMultiOutput(ctx context.Context, spec MultiOutputSpec, k int, options searchOptions, solve solveFunc) (MultiResult, error) {
	start := time.Now()
	res := MultiResult{
		Status:    "UNKNOWN",
		SourcePin: spec.SourcePin,
		Constants: append([]bool(nil), spec.Constants...),
	}
	if err := spec.Validate(); err != nil {
		res.Error = err.Error()
		res.ElapsedMS = time.Since(start).Milliseconds()
		return res, err
	}
	res.CareRowCounts = spec.careCounts()

	isTimeoutOrCancel := func(err error) bool {
		return errors.Is(err, context.DeadlineExceeded) || errors.Is(err, context.Canceled) || ctx.Err() != nil
	}
	finishUnknown := func(e *multiEncoding, err error) (MultiResult, error) {
		res.Status = "UNKNOWN"
		res.Error = err.Error()
		if e != nil {
			res.Vars, res.Clauses = e.vars, e.clauses
		}
		res.ElapsedMS = time.Since(start).Milliseconds()
		if isTimeoutOrCancel(err) {
			return res, nil
		}
		return res, err
	}

	e, err := newMultiEncoding(ctx, spec, k, options)
	if err != nil {
		return finishUnknown(e, err)
	}

	rows := spec.numRows()
	seen := make([]bool, rows)
	add := func(row int) error {
		if seen[row] {
			return nil
		}
		seen[row] = true
		res.Rows++
		return e.addRow(spec, row)
	}

	// Seed with endpoint rows plus one positive and one negative care row per target.
	for _, r := range []int{0, rows - 1} {
		if err := add(r); err != nil {
			return finishUnknown(e, err)
		}
	}
	for ti := range spec.Targets {
		found0, found1 := false, false
		for r := 0; r < rows && (!found0 || !found1); r++ {
			if r&255 == 0 {
				if err := ctx.Err(); err != nil {
					return finishUnknown(e, err)
				}
			}
			if !spec.cares(ti, r) {
				continue
			}
			if spec.want(ti, r) && !found1 {
				found1 = true
				if err := add(r); err != nil {
					return finishUnknown(e, err)
				}
			} else if !spec.want(ti, r) && !found0 {
				found0 = true
				if err := add(r); err != nil {
					return finishUnknown(e, err)
				}
			}
		}
	}

	for {
		if err := ctx.Err(); err != nil {
			return finishUnknown(e, err)
		}
		res.Calls++
		model, sat, err := solve(ctx, &e.formula)
		if err != nil {
			return finishUnknown(e, err)
		}
		if err := ctx.Err(); err != nil {
			return finishUnknown(e, err)
		}
		if !sat {
			res.Status = "UNSAT"
			res.FailingOutput = ""
			res.FailingRow = nil
			res.Vars, res.Clauses = e.vars, e.clauses
			res.ElapsedMS = time.Since(start).Milliseconds()
			return res, nil
		}
		if err := e.validate(model); err != nil {
			return finishUnknown(e, err)
		}
		mc := e.decode(model)
		failTarget, failRow, err := spec.Verify(ctx, k, mc)
		if err != nil {
			return finishUnknown(e, err)
		}
		if failRow < 0 {
			res.Status = "SAT"
			res.FailingOutput = ""
			res.FailingRow = nil
			res.Circuit = &mc
			res.ChosenOutputs = make(map[string]int, len(spec.Targets))
			for ti, t := range spec.Targets {
				res.ChosenOutputs[t.Name] = mc.Outputs[ti]
			}
			res.Vars, res.Clauses = e.vars, e.clauses
			res.ElapsedMS = time.Since(start).Milliseconds()
			return res, nil
		}
		res.FailingOutput = failTarget
		rowCopy := failRow
		res.FailingRow = &rowCopy
		if seen[failRow] {
			return finishUnknown(e, fmt.Errorf("solver repeated counterexample on output %q row %d", failTarget, failRow))
		}
		if err := add(failRow); err != nil {
			return finishUnknown(e, err)
		}
	}
}

func readMultiOutputSpec(path string) (MultiOutputSpec, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return MultiOutputSpec{}, err
	}
	var spec MultiOutputSpec
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&spec); err != nil {
		return MultiOutputSpec{}, err
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return MultiOutputSpec{}, errors.New("unexpected trailing JSON data in multi-output spec")
	}
	if err := spec.Validate(); err != nil {
		return MultiOutputSpec{}, err
	}
	return spec, nil
}
