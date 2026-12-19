package main

import (
	"fmt"
	"math"
	"math/bits"
	"sort"
	"strings"
)

// ResStep is one ordinary binary resolution inference in a proof DAG.
// PosParent and NegParent are 0-based indices into the combined line table
// (axioms followed by prior steps). Pivot is the positive variable ID (> 0)
// appearing as +Pivot in PosParent and -Pivot in NegParent.
type ResStep struct {
	PosParent int   `json:"pos_parent"`
	NegParent int   `json:"neg_parent"`
	Pivot     int   `json:"pivot"`
	Clause    []int `json:"clause"`
}

// ResSpec is a bounded ordinary-resolution proof DAG specification.
type ResSpec struct {
	Name          string    `json:"name,omitempty"`
	Axioms        [][]int   `json:"axioms"`
	Steps         []ResStep `json:"steps"`
	MaxLines      int       `json:"max_lines,omitempty"`
	MaxInferences int       `json:"max_inferences,omitempty"`
}

// ResReport is the verified summary returned by VerifyResolutionDAG.
type ResReport struct {
	Name       string `json:"name,omitempty"`
	Axioms     int    `json:"axioms"`
	Inferences int    `json:"inferences"`
	TotalLines int    `json:"total_lines"`
	MaxWidth   int    `json:"max_width"`
	Refutation bool   `json:"refutation"`
	WithinCap  bool   `json:"within_cap"`
	Detail     string `json:"detail"`
}

// BoxStep is one step in the PHP(4,3) box-abstraction witness.
// Bit 4*h + r represents pigeon r in {0..3} occupying hole h in {0..2}.
type BoxStep struct {
	Pos   uint16 `json:"pos"`
	Neg   uint16 `json:"neg"`
	Pivot int    `json:"pivot"`
	Out   uint16 `json:"out"`
}

// PHP43Abstract12 is the exact 12-step box-abstraction refutation witness for PHP(4,3)
// starting from the four pigeon occupancy bitmasks [273, 546, 1092, 2184].
var PHP43Abstract12 = []BoxStep{
	{Pos: 273, Neg: 546, Pivot: 0, Out: 816},
	{Pos: 2184, Neg: 816, Pivot: 11, Out: 184},
	{Pos: 273, Neg: 546, Pivot: 8, Out: 51},
	{Pos: 184, Neg: 51, Pivot: 3, Out: 176},
	{Pos: 1092, Neg: 176, Pivot: 6, Out: 1028},
	{Pos: 2184, Neg: 816, Pivot: 7, Out: 2824},
	{Pos: 273, Neg: 546, Pivot: 4, Out: 771},
	{Pos: 2824, Neg: 771, Pivot: 3, Out: 2816},
	{Pos: 1028, Neg: 2816, Pivot: 10, Out: 4},
	{Pos: 2184, Neg: 771, Pivot: 11, Out: 139},
	{Pos: 139, Neg: 51, Pivot: 7, Out: 11},
	{Pos: 4, Neg: 11, Pivot: 2, Out: 0},
}

func canonicalizeClause(lits []int) ([]int, error) {
	seen := make(map[int]bool, len(lits))
	out := make([]int, 0, len(lits))
	for _, lit := range lits {
		if lit == 0 || lit == math.MinInt {
			return nil, fmt.Errorf("literal %d is invalid in CNF clause", lit)
		}
		if seen[-lit] {
			return nil, fmt.Errorf("tautological clause contains both %d and %d", lit, -lit)
		}
		if !seen[lit] {
			seen[lit] = true
			out = append(out, lit)
		}
	}
	sort.Ints(out)
	return out, nil
}

func resolveClauses(pos, neg []int, pivot int) ([]int, error) {
	if pivot <= 0 {
		return nil, fmt.Errorf("pivot %d must be > 0", pivot)
	}
	hasPos := false
	hasNeg := false
	seen := make(map[int]bool, len(pos)+len(neg))
	var out []int
	for _, lit := range pos {
		if lit == 0 || lit == math.MinInt {
			return nil, fmt.Errorf("invalid literal %d in positive parent", lit)
		}
		if lit == pivot {
			hasPos = true
			continue
		}
		if seen[-lit] {
			return nil, fmt.Errorf("resolvent is tautological on variable %d", absInt(lit))
		}
		if !seen[lit] {
			seen[lit] = true
			out = append(out, lit)
		}
	}
	for _, lit := range neg {
		if lit == 0 || lit == math.MinInt {
			return nil, fmt.Errorf("invalid literal %d in negative parent", lit)
		}
		if lit == -pivot {
			hasNeg = true
			continue
		}
		if seen[-lit] {
			return nil, fmt.Errorf("resolvent is tautological on variable %d", absInt(lit))
		}
		if !seen[lit] {
			seen[lit] = true
			out = append(out, lit)
		}
	}
	if !hasPos {
		return nil, fmt.Errorf("positive parent does not contain +%d", pivot)
	}
	if !hasNeg {
		return nil, fmt.Errorf("negative parent does not contain -%d", pivot)
	}
	sort.Ints(out)
	return out, nil
}

func absInt(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func slicesEqual(a, b []int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// VerifyResolutionDAG validates every axiom and ordinary resolution step in spec,
// enforcing strict DAG acyclicity, exact resolvent equality, empty-clause
// termination, and optional line/inference caps.
func VerifyResolutionDAG(spec ResSpec) (ResReport, error) {
	if len(spec.Axioms) == 0 {
		return ResReport{}, fmt.Errorf("resolution spec has no axioms")
	}
	if spec.MaxLines < 0 || spec.MaxInferences < 0 {
		return ResReport{}, fmt.Errorf("max_lines and max_inferences must be >= 0")
	}
	lines := make([][]int, 0, len(spec.Axioms)+len(spec.Steps))
	maxWidth := 0
	for i, ax := range spec.Axioms {
		if ax == nil {
			return ResReport{}, fmt.Errorf("axiom %d: clause is nil", i)
		}
		c, err := canonicalizeClause(ax)
		if err != nil {
			return ResReport{}, fmt.Errorf("axiom %d: %w", i, err)
		}
		if len(c) > maxWidth {
			maxWidth = len(c)
		}
		lines = append(lines, c)
	}
	for i, st := range spec.Steps {
		lineIdx := len(lines)
		if st.PosParent < 0 || st.PosParent >= lineIdx {
			return ResReport{}, fmt.Errorf("step %d: pos_parent %d out of range [0, %d)", i, st.PosParent, lineIdx)
		}
		if st.NegParent < 0 || st.NegParent >= lineIdx {
			return ResReport{}, fmt.Errorf("step %d: neg_parent %d out of range [0, %d)", i, st.NegParent, lineIdx)
		}
		got, err := resolveClauses(lines[st.PosParent], lines[st.NegParent], st.Pivot)
		if err != nil {
			return ResReport{}, fmt.Errorf("step %d: %w", i, err)
		}
		if st.Clause == nil {
			return ResReport{}, fmt.Errorf("step %d: clause is nil", i)
		}
		want, err := canonicalizeClause(st.Clause)
		if err != nil {
			return ResReport{}, fmt.Errorf("step %d clause: %w", i, err)
		}
		if !slicesEqual(got, want) {
			return ResReport{}, fmt.Errorf("step %d: resolvent %v does not match declared clause %v", i, got, want)
		}
		if len(got) > maxWidth {
			maxWidth = len(got)
		}
		lines = append(lines, got)
	}
	refutation := len(lines) > 0 && len(lines[len(lines)-1]) == 0
	if !refutation {
		return ResReport{}, fmt.Errorf("final clause %v is not the empty clause", lines[len(lines)-1])
	}
	totalLines := len(lines)
	inferences := len(spec.Steps)
	withinCap := true
	var capMsgs []string
	if spec.MaxLines > 0 && totalLines > spec.MaxLines {
		withinCap = false
		capMsgs = append(capMsgs, fmt.Sprintf("%d lines > max_lines %d", totalLines, spec.MaxLines))
	}
	if spec.MaxInferences > 0 && inferences > spec.MaxInferences {
		withinCap = false
		capMsgs = append(capMsgs, fmt.Sprintf("%d inferences > max_inferences %d", inferences, spec.MaxInferences))
	}
	detail := fmt.Sprintf("verified %d-line ordinary resolution refutation (%d axioms + %d inferences, max width %d)",
		totalLines, len(spec.Axioms), inferences, maxWidth)
	if !withinCap {
		detail = "valid refutation exceeds cap: " + strings.Join(capMsgs, "; ")
	}
	return ResReport{
		Name:       spec.Name,
		Axioms:     len(spec.Axioms),
		Inferences: inferences,
		TotalLines: totalLines,
		MaxWidth:   maxWidth,
		Refutation: true,
		WithinCap:  withinCap,
		Detail:     detail,
	}, nil
}

// VerifyPHP43BoxWitness verifies a PHP(4,3) box-abstraction refutation starting
// from the 4 pigeon occupancy masks [273, 546, 1092, 2184] and reaching 0.
func VerifyPHP43BoxWitness(steps []BoxStep) error {
	if len(steps) == 0 {
		return fmt.Errorf("empty box witness")
	}
	present := map[uint16]bool{
		273:  true, // pigeon 0: bits 0, 4, 8
		546:  true, // pigeon 1: bits 1, 5, 9
		1092: true, // pigeon 2: bits 2, 6, 10
		2184: true, // pigeon 3: bits 3, 7, 11
	}
	for i, st := range steps {
		if !present[st.Pos] {
			return fmt.Errorf("box step %d: pos mask %d not yet derived", i, st.Pos)
		}
		if !present[st.Neg] {
			return fmt.Errorf("box step %d: neg mask %d not yet derived", i, st.Neg)
		}
		if st.Pivot < 0 || st.Pivot >= 12 {
			return fmt.Errorf("box step %d: pivot %d out of range [0, 12)", i, st.Pivot)
		}
		hole := st.Pivot / 4
		holeMask := uint16(0xF) << uint(4*hole)
		pivBit := uint16(1) << uint(st.Pivot)
		if (st.Pos & holeMask) != pivBit {
			return fmt.Errorf("box step %d: pos mask %012b does not isolate pivot %d in hole %d", i, st.Pos, st.Pivot, hole)
		}
		if (st.Neg&pivBit) != 0 || (st.Neg&holeMask) == 0 {
			return fmt.Errorf("box step %d: neg mask %012b must omit pivot %d and contain another pigeon in hole %d", i, st.Neg, st.Pivot, hole)
		}
		wantOut := (st.Pos | st.Neg) &^ holeMask
		if st.Out != wantOut {
			return fmt.Errorf("box step %d: out %d != expected %d", i, st.Out, wantOut)
		}
		present[st.Out] = true
	}
	if steps[len(steps)-1].Out != 0 {
		return fmt.Errorf("box witness ended at %d, want 0", steps[len(steps)-1].Out)
	}
	return nil
}

// LiftPHP43BoxToResolution lifts a verified PHP(4,3) box-abstraction witness
// into an explicit ordinary-resolution proof DAG over the 22 PHP(4,3) CNF axioms
// (variables 1..12 where var = 4*h + r + 1).
func LiftPHP43BoxToResolution(steps []BoxStep, maxLines int) (ResSpec, error) {
	if maxLines < 0 {
		return ResSpec{}, fmt.Errorf("maxLines %d must be >= 0", maxLines)
	}
	if err := VerifyPHP43BoxWitness(steps); err != nil {
		return ResSpec{}, err
	}
	// 4 pigeon occupancy axioms (indices 0..3) + 18 hole collision axioms (indices 4..21).
	axioms := make([][]int, 0, 22)
	maskLine := map[uint16]int{}
	for r := 0; r < 4; r++ {
		var clause []int
		var mask uint16
		for h := 0; h < 3; h++ {
			bit := 4*h + r
			mask |= uint16(1) << uint(bit)
			clause = append(clause, bit+1)
		}
		maskLine[mask] = len(axioms)
		axioms = append(axioms, clause)
	}
	collisionLine := map[[2]int]int{}
	for h := 0; h < 3; h++ {
		for r1 := 0; r1 < 4; r1++ {
			for r2 := r1 + 1; r2 < 4; r2++ {
				b1 := 4*h + r1
				b2 := 4*h + r2
				collisionLine[[2]int{b1, b2}] = len(axioms)
				collisionLine[[2]int{b2, b1}] = len(axioms)
				axioms = append(axioms, []int{-(b1 + 1), -(b2 + 1)})
			}
		}
	}

	var resSteps []ResStep
	nextLine := len(axioms)

	maskToClause := func(m uint16) []int {
		c := []int{}
		for b := 0; b < 12; b++ {
			if (m & (uint16(1) << uint(b))) != 0 {
				c = append(c, b+1)
			}
		}
		return c
	}

	for _, st := range steps {
		hole := st.Pivot / 4
		holeMask := uint16(0xF) << uint(4*hole)
		others := st.Neg & holeMask
		// Resolve st.Neg against each collision axiom (-pivot, -otherBit) in sequence;
		// the repeated -pivot literal merges, yielding (st.Neg &^ holeMask) ∪ {-pivot}
		// in |others| steps, followed by 1 resolution against st.Pos on (st.Pivot+1).
		curLine := maskLine[st.Neg]
		curMask := st.Neg
		for m := others; m != 0; {
			otherBit := bits.TrailingZeros16(m)
			m &= m - 1

			collIdx := collisionLine[[2]int{st.Pivot, otherBit}]
			curMask &^= uint16(1) << uint(otherBit)
			interClause := append(maskToClause(curMask), -(st.Pivot + 1))
			sort.Ints(interClause)
			resSteps = append(resSteps, ResStep{
				PosParent: curLine,
				NegParent: collIdx,
				Pivot:     otherBit + 1,
				Clause:    interClause,
			})
			curLine = nextLine
			nextLine++
		}
		outClause := maskToClause(st.Out)
		resSteps = append(resSteps, ResStep{
			PosParent: maskLine[st.Pos],
			NegParent: curLine,
			Pivot:     st.Pivot + 1,
			Clause:    outClause,
		})
		maskLine[st.Out] = nextLine
		nextLine++
	}

	return ResSpec{
		Name:     "PHP(4,3) Abstract12 lift",
		Axioms:   axioms,
		Steps:    resSteps,
		MaxLines: maxLines,
	}, nil
}
