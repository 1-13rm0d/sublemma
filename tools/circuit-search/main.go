// Anytime bit-parallel CGP/SA + UCB1 operator bandit + ODC care-mask circuit
// witness synthesizer for 6-input full and promise truth tables (#533, #504).
//
// Outputs verified Lean `Circuit` literals (`⟨[...], out⟩`) directly compatible
// with `tools/pnp-emit witness`.
//
// Exit codes:
//
//	0  exact verified circuit witness found
//	1  no witness found within gate/NOT/time/step budget
//	2  usage, parse, validation, or internal error
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"runtime"
	"strconv"
	"strings"
	"time"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("circuit-search", flag.ContinueOnError)
	fs.SetOutput(stderr)

	defaultWorkers := runtime.NumCPU()
	if defaultWorkers > 4 {
		defaultWorkers = 4
	}
	if defaultWorkers < 1 {
		defaultWorkers = 1
	}

	truthHex := fs.String("truth-hex", "", "64-bit hex truth table (bit r = f(r), 0..63)")
	careHex := fs.String("care-hex", "0xffffffffffffffff", "64-bit hex care mask (1 = care, 0 = don't-care)")
	truthBin := fs.String("truth-bin", "", "64-char truth table string of '0', '1', '-' (index 0 = row 0; '-' = don't-care)")
	maxG := fs.Int("max-gates", 12, "maximum gate count (0..64)")
	maxNot := fs.Int("max-not", -1, "maximum .not gates (-1 = unlimited, 0 = monotone)")
	workers := fs.Int("workers", defaultWorkers, "parallel search workers (1..64)")
	timeout := fs.Duration("timeout", 5*time.Second, "wall-clock search budget (0 = bounded by -max-steps)")
	maxSteps := fs.Int64("max-steps", 0, "optional per-worker step cap (0 = unlimited until timeout)")
	seed := fs.Uint64("seed", 1, "base PRNG seed for reproducible restarts")
	format := fs.String("format", "lean", "output format: lean or json")
	shrink := fs.Bool("shrink", true, "prune unreachable dead gates from found witness")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "circuit-search: unexpected positional arguments\n")
		return 2
	}

	setFlags := map[string]bool{}
	fs.Visit(func(f *flag.Flag) { setFlags[f.Name] = true })

	if setFlags["truth-hex"] && setFlags["truth-bin"] {
		fmt.Fprintf(stderr, "circuit-search: -truth-hex and -truth-bin are mutually exclusive\n")
		return 2
	}
	if !setFlags["truth-hex"] && !setFlags["truth-bin"] {
		fmt.Fprintf(stderr, "circuit-search: one of -truth-hex or -truth-bin is required\n")
		return 2
	}
	if setFlags["truth-bin"] && setFlags["care-hex"] {
		fmt.Fprintf(stderr, "circuit-search: -care-hex cannot be combined with -truth-bin (use '-' for don't-cares)\n")
		return 2
	}
	if *format != "lean" && *format != "json" {
		fmt.Fprintf(stderr, "circuit-search: invalid -format %q (expected lean or json)\n", *format)
		return 2
	}
	if *timeout == 0 && *maxSteps == 0 {
		fmt.Fprintf(stderr, "circuit-search: -timeout and -max-steps cannot both be 0\n")
		return 2
	}

	var target, care uint64
	var err error
	if setFlags["truth-bin"] {
		target, care, err = parseTruthBin(*truthBin)
		if err != nil {
			fmt.Fprintf(stderr, "circuit-search: invalid -truth-bin: %v\n", err)
			return 2
		}
	} else {
		target, err = parseHex64(*truthHex)
		if err != nil {
			fmt.Fprintf(stderr, "circuit-search: invalid -truth-hex: %v\n", err)
			return 2
		}
		care, err = parseHex64(*careHex)
		if err != nil {
			fmt.Fprintf(stderr, "circuit-search: invalid -care-hex: %v\n", err)
			return 2
		}
	}

	cfg := Config{
		Target:   target,
		CareMask: care,
		MaxGates: *maxG,
		MaxNot:   *maxNot,
		Workers:  *workers,
		Timeout:  *timeout,
		MaxSteps: *maxSteps,
		Seed:     *seed,
		Shrink:   *shrink,
	}
	res, err := Search(context.Background(), cfg)
	if err != nil {
		fmt.Fprintf(stderr, "circuit-search: %v\n", err)
		return 2
	}

	if *format == "json" {
		out, err := json.MarshalIndent(res, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "circuit-search: marshal json: %v\n", err)
			return 2
		}
		out = append(out, '\n')
		if _, err := stdout.Write(out); err != nil {
			fmt.Fprintf(stderr, "circuit-search: write stdout: %v\n", err)
			return 2
		}
	} else if res.Found {
		if _, err := fmt.Fprintln(stdout, res.CircuitLean); err != nil {
			fmt.Fprintf(stderr, "circuit-search: write stdout: %v\n", err)
			return 2
		}
	}

	if !res.Found {
		return 1
	}
	return 0
}

func parseHex64(s string) (uint64, error) {
	s = strings.TrimSpace(s)
	if strings.HasPrefix(s, "0x") || strings.HasPrefix(s, "0X") {
		s = s[2:]
	}
	if s == "" || len(s) > 16 {
		return 0, fmt.Errorf("expected 1..16 hex digits, got %q", s)
	}
	v, err := strconv.ParseUint(s, 16, 64)
	if err != nil {
		return 0, err
	}
	return v, nil
}

func parseTruthBin(s string) (uint64, uint64, error) {
	s = strings.TrimSpace(s)
	if len(s) != 64 {
		return 0, 0, fmt.Errorf("expected 64 characters of '0'/'1'/'-', got %d", len(s))
	}
	var target, care uint64
	for i := 0; i < 64; i++ {
		switch s[i] {
		case '0':
			care |= uint64(1) << i
		case '1':
			target |= uint64(1) << i
			care |= uint64(1) << i
		case '-':
			// don't-care
		default:
			return 0, 0, fmt.Errorf("invalid character %q at index %d (expected '0', '1', or '-')", s[i], i)
		}
	}
	return target, care, nil
}
