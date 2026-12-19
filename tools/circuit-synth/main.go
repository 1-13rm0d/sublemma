// Command circuit-synth finds bounded fan-in-two circuits for Boolean truth tables.
package main

import (
	"bufio"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/bits"
	"os"
	"strings"
	"time"
)

type gate struct {
	op   string
	a, b int
}
type circuit struct {
	gates  []gate
	output int
}

func (c circuit) lean() string {
	var s strings.Builder
	s.WriteString("⟨[")
	for i, g := range c.gates {
		if i > 0 {
			s.WriteString(", ")
		}
		switch {
		case g.a < 0:
			fmt.Fprintf(&s, "⟨.%s, []⟩", g.op)
		case g.op == "not":
			fmt.Fprintf(&s, "⟨.not, [%d]⟩", g.a)
		default:
			fmt.Fprintf(&s, "⟨.%s, [%d, %d]⟩", g.op, g.a, g.b)
		}
	}
	fmt.Fprintf(&s, "], %d⟩", c.output)
	return s.String()
}

// Check the desk's backward references and gate bound, then replay the
// circuit on each original row. A missing output is false.
func (s specification) counterexample(ctx context.Context, k int, c circuit) (int, error) {
	n := s.n
	if c.output < 0 || len(c.gates) > k {
		return -1, fmt.Errorf("invalid output or gate count")
	}
	for i, g := range c.gates {
		if g.op != "and" && g.op != "or" && g.op != "not" {
			return -1, fmt.Errorf("unknown operation at gate %d", i)
		}
		if g.a == -1 && g.b == -1 {
			continue
		}
		if g.a < 0 || g.a >= n+i || (g.op != "not" && (g.b < 0 || g.b >= n+i)) {
			return -1, fmt.Errorf("invalid operand at gate %d", i)
		}
	}
	w := make([]bool, n+len(c.gates))
	for x, want := range s.labels {
		if x%256 == 0 {
			if err := ctx.Err(); err != nil {
				return -1, err
			}
		}
		for i := 0; i < n; i++ {
			w[i] = s.bit(x, i)
		}
		for i, g := range c.gates {
			var v bool
			switch {
			case g.a < 0:
				v = g.op != "or"
			case g.op == "not":
				v = !w[g.a]
			case g.op == "and":
				v = w[g.a] && w[g.b]
			default:
				v = w[g.a] || w[g.b]
			}
			w[n+i] = v
		}
		if (c.output < len(w) && w[c.output]) != want {
			return x, nil
		}
	}
	return -1, nil
}

const maxRows = 1 << 20

func readTable(in io.Reader) ([]bool, int, error) {
	r := bufio.NewReader(in)
	var table []bool
	for {
		ch, err := r.ReadByte()
		if err == io.EOF {
			break
		}
		if err != nil {
			return nil, 0, err
		}
		switch ch {
		case '0', '1':
			if len(table) == maxRows {
				return nil, 0, fmt.Errorf("table exceeds %d rows", maxRows)
			}
			table = append(table, ch == '1')
		case ' ', '\n', '\r', '\t', '\f', '\v':
		default:
			return nil, 0, fmt.Errorf("invalid byte %q in truth table", ch)
		}
	}
	if len(table) == 0 || len(table)&(len(table)-1) != 0 {
		return nil, 0, fmt.Errorf("truth table length must be a positive power of two")
	}
	return table, bits.Len(uint(len(table))) - 1, nil
}

func run(args []string, in io.Reader, out, log io.Writer) int {
	flags := flag.NewFlagSet("circuit-synth", flag.ContinueOnError)
	flags.SetOutput(log)
	k := flags.Int("k", -1, "maximum gates")
	solver := flags.String("solver", "cadical", "CaDiCaL executable")
	timeout := flags.Duration("timeout", 5*time.Minute, "total synthesis time budget")
	examples := flags.Bool("examples", false, "read sparse assignments with wire zero first, and an output bit per line")
	raw := flags.Bool("no-graph", false, "skip the graph edge-function construction")
	prune := flags.Bool("prune-reapplications", false, "exclude gates combining a previous gate with one of its own inputs")
	maxNot := flags.Int("max-not", -1, "maximum NOT gates (-1 for uncapped)")
	certDir := flags.String("cert-dir", "", "directory for decisive UNSAT CNF, LRAT trace, and manifest.json")
	multiSpec := flags.String("multi-spec", "", "JSON multi-output specification file with optional per-output care masks")
	flags.Usage = func() {
		fmt.Fprintln(log, "usage: circuit-synth -k MAX [-max-not N] [-solver PATH] [-timeout 5m] [-no-graph] [-examples] [-cert-dir DIR] FILE")
		fmt.Fprintln(log, "       circuit-synth -k MAX -multi-spec SPEC.json [-solver PATH] [-timeout 5m]")
		fmt.Fprintln(log, "FILE contains one bit for each assignment in increasing order; - reads stdin")
		flags.PrintDefaults()
	}
	if err := flags.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if *multiSpec != "" {
		if *k < 0 || *timeout <= 0 || *solver == "" || flags.NArg() != 0 || *examples || *certDir != "" || *maxNot != -1 || *prune || *raw {
			flags.Usage()
			return 2
		}
		mspec, err := readMultiOutputSpec(*multiSpec)
		if err != nil {
			fmt.Fprintln(log, err)
			return 2
		}
		ctx, cancel := context.WithTimeout(context.Background(), *timeout)
		defer cancel()
		mres, err := synthesizeMultiOutput(ctx, mspec, *k, searchOptions{}, cadicalWithProof(*solver, nil))
		rawJSON, mErr := json.MarshalIndent(mres, "", "  ")
		if mErr != nil {
			fmt.Fprintln(log, mErr)
			return 2
		}
		rawJSON = append(rawJSON, '\n')
		if _, wErr := out.Write(rawJSON); wErr != nil {
			fmt.Fprintln(log, wErr)
			return 2
		}
		if err != nil || mres.Status == "UNKNOWN" {
			fmt.Fprintf(log, "UNKNOWN: %s (solver_calls=%d rows=%d)\n", mres.Error, mres.Calls, mres.Rows)
			return 2
		}
		if mres.Status == "UNSAT" {
			fmt.Fprintf(log, "UNSAT bound=%d outputs=%d solver_calls=%d rows=%d\n", *k, len(mspec.Targets), mres.Calls, mres.Rows)
			return 1
		}
		fmt.Fprintf(log, "SAT gates=%d outputs=%d solver_calls=%d rows=%d\n", len(mres.Circuit.Gates), len(mspec.Targets), mres.Calls, mres.Rows)
		return 0
	}
	if *k < 0 || *maxNot < -1 || *timeout <= 0 || flags.NArg() != 1 || *solver == "" {
		flags.Usage()
		return 2
	}
	if *certDir != "" {
		if err := checkCertDir(*certDir); err != nil {
			fmt.Fprintln(log, err)
			return 2
		}
	}
	if flags.Arg(0) != "-" {
		file, err := os.Open(flags.Arg(0))
		if err != nil {
			fmt.Fprintln(log, err)
			return 2
		}
		defer file.Close()
		in = file
	}
	var spec specification
	var err error
	if *examples {
		spec, err = readExamples(in)
	} else {
		spec.labels, spec.n, err = readTable(in)
	}
	if err != nil {
		fmt.Fprintln(log, err)
		return 2
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	opts := searchOptions{
		graph:               !*raw,
		pruneReapplications: *prune,
		hasMaxNot:           *maxNot >= 0,
		maxNot:              *maxNot,
	}
	var capture *proofCapture
	if *certDir != "" {
		capture = &proofCapture{}
		defer capture.Close()
	}
	result, err := synthesize(ctx, spec, *k, opts, cadicalWithProof(*solver, capture))
	if err != nil {
		fmt.Fprintf(log, "UNKNOWN: %v (solver_calls=%d rows=%d)\n", err, result.calls, result.rows)
		return 2
	}
	notField := ""
	if opts.hasMaxNot {
		notField = fmt.Sprintf(" max_not=%d", opts.maxNot)
	}
	if !result.sat {
		if *certDir != "" {
			if err := writeCertificate(*certDir, spec, *k, opts, result, capture); err != nil {
				fmt.Fprintf(log, "UNKNOWN: %v (solver_calls=%d rows=%d)\n", err, result.calls, result.rows)
				return 2
			}
		}
		fmt.Fprintf(log, "UNSAT bound=%d%s method=%s solver_calls=%d rows=%d\n", *k, notField, result.method, result.calls, result.rows)
		return 1
	}
	if _, err := fmt.Fprintln(out, result.c.lean()); err != nil {
		fmt.Fprintln(log, err)
		return 2
	}
	fmt.Fprintf(log, "SAT gates=%d%s method=%s solver_calls=%d rows=%d verified=%d\n", len(result.c.gates), notField, result.method, result.calls, result.rows, len(spec.labels))
	return 0
}

func main() { os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr)) }
