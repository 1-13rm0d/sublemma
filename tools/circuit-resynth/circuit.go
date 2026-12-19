package main

import (
	"bufio"
	"context"
	"errors"
	"fmt"
	"io"
	"math/bits"
	"math/rand"
	"strconv"
	"strings"
)

// Gate represents one fan-in-two (or unary/nullary) gate in a forward DAG tape.
type Gate struct {
	Op   string // "and" | "or" | "not"
	A, B int    // operand wire indices; for "not" only A is used; -1,-1 for nullary constant
}

// Circuit is a backward-reading gate tape with one selected output wire.
type Circuit struct {
	Gates  []Gate
	Output int
}

// Clone returns a deep copy of c.
func (c Circuit) Clone() Circuit {
	g := make([]Gate, len(c.Gates))
	copy(g, c.Gates)
	return Circuit{Gates: g, Output: c.Output}
}

// Lean formats c in the pequalnp.com desk Lean Circuit literal syntax.
func (c Circuit) Lean() string {
	var s strings.Builder
	s.WriteString("⟨[")
	for i, g := range c.Gates {
		if i > 0 {
			s.WriteString(", ")
		}
		switch {
		case g.A < 0:
			fmt.Fprintf(&s, "⟨.%s, []⟩", g.Op)
		case g.Op == "not":
			fmt.Fprintf(&s, "⟨.not, [%d]⟩", g.A)
		default:
			fmt.Fprintf(&s, "⟨.%s, [%d, %d]⟩", g.Op, g.A, g.B)
		}
	}
	fmt.Fprintf(&s, "], %d⟩", c.Output)
	return s.String()
}

// ParseLeanCircuit parses a desk Lean Circuit literal such as
// `⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 1]⟩], 3⟩`.
func ParseLeanCircuit(raw string) (Circuit, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return Circuit{}, errors.New("empty circuit input")
	}
	// Normalize Unicode angle brackets to ASCII for simple lexing.
	s = strings.ReplaceAll(s, "⟨", "<")
	s = strings.ReplaceAll(s, "⟩", ">")

	pos := 0
	skipWS := func() {
		for pos < len(s) && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r') {
			pos++
		}
	}
	expect := func(ch byte) error {
		skipWS()
		if pos >= len(s) || s[pos] != ch {
			return fmt.Errorf("expected %q at offset %d", ch, pos)
		}
		pos++
		return nil
	}
	parseInt := func() (int, error) {
		skipWS()
		start := pos
		for pos < len(s) && s[pos] >= '0' && s[pos] <= '9' {
			pos++
		}
		if pos == start {
			return 0, fmt.Errorf("expected non-negative integer at offset %d", pos)
		}
		return strconv.Atoi(s[start:pos])
	}
	parseIdent := func() (string, error) {
		skipWS()
		start := pos
		for pos < len(s) && ((s[pos] >= 'a' && s[pos] <= 'z') || (s[pos] >= 'A' && s[pos] <= 'Z')) {
			pos++
		}
		if pos == start {
			return "", fmt.Errorf("expected gate op at offset %d", pos)
		}
		return s[start:pos], nil
	}

	if err := expect('<'); err != nil {
		return Circuit{}, err
	}
	if err := expect('['); err != nil {
		return Circuit{}, err
	}
	var gates []Gate
	skipWS()
	if pos < len(s) && s[pos] != ']' {
		for {
			if err := expect('<'); err != nil {
				return Circuit{}, err
			}
			if err := expect('.'); err != nil {
				return Circuit{}, err
			}
			op, err := parseIdent()
			if err != nil {
				return Circuit{}, err
			}
			if op != "and" && op != "or" && op != "not" {
				return Circuit{}, fmt.Errorf("unsupported gate op %q", op)
			}
			if err := expect(','); err != nil {
				return Circuit{}, err
			}
			if err := expect('['); err != nil {
				return Circuit{}, err
			}
			var args []int
			skipWS()
			if pos < len(s) && s[pos] != ']' {
				for {
					v, err := parseInt()
					if err != nil {
						return Circuit{}, err
					}
					args = append(args, v)
					skipWS()
					if pos < len(s) && s[pos] == ',' {
						pos++
						continue
					}
					break
				}
			}
			if err := expect(']'); err != nil {
				return Circuit{}, err
			}
			if err := expect('>'); err != nil {
				return Circuit{}, err
			}
			var g Gate
			switch {
			case len(args) == 0 && (op == "and" || op == "or"):
				g = Gate{Op: op, A: -1, B: -1}
			case len(args) == 1 && op == "not":
				g = Gate{Op: op, A: args[0], B: -1}
			case len(args) == 2 && (op == "and" || op == "or"):
				g = Gate{Op: op, A: args[0], B: args[1]}
			default:
				return Circuit{}, fmt.Errorf("invalid arity %d for op %q", len(args), op)
			}
			gates = append(gates, g)
			skipWS()
			if pos < len(s) && s[pos] == ',' {
				pos++
				continue
			}
			break
		}
	}
	if err := expect(']'); err != nil {
		return Circuit{}, err
	}
	if err := expect(','); err != nil {
		return Circuit{}, err
	}
	out, err := parseInt()
	if err != nil {
		return Circuit{}, err
	}
	if err := expect('>'); err != nil {
		return Circuit{}, err
	}
	skipWS()
	if pos != len(s) {
		return Circuit{}, fmt.Errorf("unexpected trailing characters at offset %d", pos)
	}
	return Circuit{Gates: gates, Output: out}, nil
}

// Validate checks backward-reference and operation invariants for n primary inputs.
func (c Circuit) Validate(n int) error {
	if n < 0 {
		return fmt.Errorf("negative input count %d", n)
	}
	if c.Output < 0 {
		return fmt.Errorf("negative output wire %d", c.Output)
	}
	for i, g := range c.Gates {
		if g.Op != "and" && g.Op != "or" && g.Op != "not" {
			return fmt.Errorf("unknown op %q at gate %d", g.Op, i)
		}
		if g.A == -1 && g.B == -1 {
			if g.Op == "not" {
				return fmt.Errorf("nullary not at gate %d", i)
			}
			continue
		}
		if g.A < 0 || g.A >= n+i {
			return fmt.Errorf("gate %d operand A=%d out of range [0,%d)", i, g.A, n+i)
		}
		if g.Op != "not" && (g.B < 0 || g.B >= n+i) {
			return fmt.Errorf("gate %d operand B=%d out of range [0,%d)", i, g.B, n+i)
		}
	}
	return nil
}

// EvalRow evaluates all wires of c on input bits provided by bit(wire).
func (c Circuit) EvalRow(n int, bit func(int) bool, wires []bool) bool {
	for i := 0; i < n; i++ {
		wires[i] = bit(i)
	}
	for i, g := range c.Gates {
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
		wires[n+i] = v
	}
	return c.Output < len(wires) && wires[c.Output]
}

// PruneDead removes all gates outside the dependency cone of c.Output.
func (c Circuit) PruneDead(n int) Circuit {
	if c.Output < n || c.Output >= n+len(c.Gates) {
		return Circuit{Gates: nil, Output: c.Output}
	}
	keep := make([]bool, len(c.Gates))
	keep[c.Output-n] = true
	for i := c.Output - n; i >= 0; i-- {
		if !keep[i] {
			continue
		}
		g := c.Gates[i]
		if g.A >= n {
			keep[g.A-n] = true
		}
		if g.Op != "not" && g.B >= n {
			keep[g.B-n] = true
		}
	}
	remap := make([]int, n+len(c.Gates))
	for i := 0; i < n; i++ {
		remap[i] = i
	}
	var outGates []Gate
	for i, g := range c.Gates {
		if !keep[i] {
			continue
		}
		ng := Gate{Op: g.Op, A: g.A, B: g.B}
		if ng.A >= 0 {
			ng.A = remap[ng.A]
		}
		if ng.Op != "not" && ng.B >= 0 {
			ng.B = remap[ng.B]
		}
		remap[n+i] = n + len(outGates)
		outGates = append(outGates, ng)
	}
	return Circuit{Gates: outGates, Output: remap[c.Output]}
}

// RandomTopoOrder produces an equivalent circuit in a random valid topological
// order so consecutive slices [start, start+len) form convex windows.
func (c Circuit) RandomTopoOrder(n int, rng *rand.Rand) Circuit {
	m := len(c.Gates)
	if m <= 1 {
		return c.Clone()
	}
	indeg := make([]int, m)
	succ := make([][]int, m)
	for i, g := range c.Gates {
		seenA := -1
		if g.A >= n {
			u := g.A - n
			indeg[i]++
			succ[u] = append(succ[u], i)
			seenA = u
		}
		if g.Op != "not" && g.B >= n {
			u := g.B - n
			if u != seenA {
				indeg[i]++
				succ[u] = append(succ[u], i)
			}
		}
	}
	var ready []int
	for i := 0; i < m; i++ {
		if indeg[i] == 0 {
			ready = append(ready, i)
		}
	}
	order := make([]int, 0, m)
	for len(ready) > 0 {
		pick := rng.Intn(len(ready))
		u := ready[pick]
		ready[pick] = ready[len(ready)-1]
		ready = ready[:len(ready)-1]
		order = append(order, u)
		for _, v := range succ[u] {
			indeg[v]--
			if indeg[v] == 0 {
				ready = append(ready, v)
			}
		}
	}
	remap := make([]int, n+m)
	for i := 0; i < n; i++ {
		remap[i] = i
	}
	outGates := make([]Gate, m)
	for newIdx, oldIdx := range order {
		remap[n+oldIdx] = n + newIdx
	}
	for newIdx, oldIdx := range order {
		g := c.Gates[oldIdx]
		ng := Gate{Op: g.Op, A: g.A, B: g.B}
		if ng.A >= 0 {
			ng.A = remap[ng.A]
		}
		if ng.Op != "not" && ng.B >= 0 {
			ng.B = remap[ng.B]
		}
		outGates[newIdx] = ng
	}
	outWire := c.Output
	if outWire < len(remap) {
		outWire = remap[outWire]
	}
	return Circuit{Gates: outGates, Output: outWire}
}

// Spec holds either a complete truth table or sparse promise examples.
type Spec struct {
	N      int
	Labels []bool
	Inputs []byte // nil for complete truth table; otherwise row*N + wire holds '0'/'1'
}

const maxRows = 1 << 20

// ReadTable parses a dense 2^n truth table of '0'/'1' characters.
func ReadTable(in io.Reader) (Spec, error) {
	r := bufio.NewReader(in)
	var labels []bool
	for {
		ch, err := r.ReadByte()
		if err == io.EOF {
			break
		}
		if err != nil {
			return Spec{}, err
		}
		switch ch {
		case '0', '1':
			if len(labels) == maxRows {
				return Spec{}, fmt.Errorf("table exceeds %d rows", maxRows)
			}
			labels = append(labels, ch == '1')
		case ' ', '\n', '\r', '\t', '\f', '\v':
		default:
			return Spec{}, fmt.Errorf("invalid byte %q in truth table", ch)
		}
	}
	if len(labels) == 0 || len(labels)&(len(labels)-1) != 0 {
		return Spec{}, errors.New("truth table length must be a positive power of two")
	}
	return Spec{N: bits.Len(uint(len(labels))) - 1, Labels: labels}, nil
}

// ReadExamples parses sparse promise examples ("<bits> <0|1>" per line, wire 0 first).
func ReadExamples(in io.Reader) (Spec, error) {
	scanner := bufio.NewScanner(in)
	scanner.Buffer(make([]byte, 0, 64*1024), 64*1024)
	n := -1
	seen := map[string]bool{}
	var labels []bool
	var inputs []byte
	lineNo := 0
	for scanner.Scan() {
		lineNo++
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) != 2 {
			return Spec{}, fmt.Errorf("line %d: expected '<bits> <0|1>'", lineNo)
		}
		inStr, outStr := fields[0], fields[1]
		if outStr != "0" && outStr != "1" {
			return Spec{}, fmt.Errorf("line %d: invalid output bit %q", lineNo, outStr)
		}
		if strings.Trim(inStr, "01") != "" {
			return Spec{}, fmt.Errorf("line %d: invalid input bits %q", lineNo, inStr)
		}
		if n < 0 {
			n = len(inStr)
			if n == 0 || n > 4096 {
				return Spec{}, fmt.Errorf("line %d: input width %d out of range [1,4096]", lineNo, n)
			}
		} else if len(inStr) != n {
			return Spec{}, fmt.Errorf("line %d: input width %d != %d", lineNo, len(inStr), n)
		}
		want := outStr == "1"
		if prev, ok := seen[inStr]; ok {
			if prev != want {
				return Spec{}, fmt.Errorf("line %d: conflicting label for %q", lineNo, inStr)
			}
			continue
		}
		if len(labels) >= maxRows {
			return Spec{}, fmt.Errorf("examples exceed %d distinct rows", maxRows)
		}
		seen[inStr] = want
		labels = append(labels, want)
		inputs = append(inputs, inStr...)
	}
	if err := scanner.Err(); err != nil {
		return Spec{}, err
	}
	if len(labels) == 0 {
		return Spec{}, errors.New("examples file contains no rows")
	}
	return Spec{N: n, Labels: labels, Inputs: inputs}, nil
}

// Bit returns input wire value for row.
func (s Spec) Bit(row, wire int) bool {
	if s.Inputs != nil {
		return s.Inputs[row*s.N+wire] == '1'
	}
	return (row>>wire)&1 != 0
}

// Verify checks c against every row of s, returning (-1, nil) on full agreement,
// or the first disagreeing row index.
func (s Spec) Verify(ctx context.Context, c Circuit) (int, error) {
	if err := c.Validate(s.N); err != nil {
		return -1, err
	}
	wires := make([]bool, s.N+len(c.Gates))
	for row, want := range s.Labels {
		if row&255 == 0 {
			if err := ctx.Err(); err != nil {
				return -1, err
			}
		}
		got := c.EvalRow(s.N, func(w int) bool { return s.Bit(row, w) }, wires)
		if got != want {
			return row, nil
		}
	}
	return -1, nil
}
