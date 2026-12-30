// Command circuit-resynth improves an existing fan-in-two Lean Circuit witness
// using SAT window resynthesis with optional observability don't-cares (ODC),
// plateau moves, forced window inputs, parallel workers, and stop-file support.
package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"os"
	"strconv"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

func parseForceIn(raw string) ([]int, error) {
	if strings.TrimSpace(raw) == "" {
		return nil, nil
	}
	parts := strings.Split(raw, ",")
	out := make([]int, 0, len(parts))
	for _, p := range parts {
		p = strings.TrimSpace(p)
		v, err := strconv.Atoi(p)
		if err != nil || v < 0 {
			return nil, fmt.Errorf("invalid -force-in wire %q", p)
		}
		out = append(out, v)
	}
	return out, nil
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("circuit-resynth", flag.ContinueOnError)
	fs.SetOutput(stderr)
	circuitPath := fs.String("circuit", "", "file containing initial Lean Circuit literal (- for stdin)")
	examples := fs.Bool("examples", false, "read sparse promise examples instead of a complete truth table")
	odc := fs.Bool("odc", false, "enable observability don't-care (ODC) SAT window resynthesis")
	plateau := fs.Bool("plateau", false, "accept same-size window rewrites to escape local minima")
	allowNot := fs.Bool("allow-not", false, "allow NOT gates inside resynthesized windows (default: monotone AND/OR)")
	maxWin := fs.Int("max-win", 6, "maximum window size in gates")
	maxInputs := fs.Int("max-inputs", 8, "maximum distinct inputs per window (0 = unlimited)")
	forceInRaw := fs.String("force-in", "", "comma-separated wire indices offered as inputs to every window")
	seed := fs.Int64("seed", 1, "random seed for topological window selection")
	timeout := fs.Duration("timeout", time.Minute, "total resynthesis time budget")
	workers := fs.Int("j", 1, "number of parallel resynthesis workers")
	solver := fs.String("solver", "cadical", "CaDiCaL executable path")
	stopFile := fs.String("stop-file", "", "optional stop-file path; aborts cleanly if present")
	maxWindows := fs.Int("max-windows", 0, "optional cap on windows attempted (0 = unlimited within -timeout)")

	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: circuit-resynth -circuit FILE|- [-examples] [-odc] [-plateau] [-allow-not] [-max-win 6] [-max-inputs 8] [-force-in W,...] [-seed 1] [-timeout 1m] [-j 1] [-solver cadical] [-stop-file PATH] [-max-windows N] TABLE_FILE")
		fs.PrintDefaults()
	}
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if *circuitPath == "" || fs.NArg() != 1 || *maxWin <= 0 || *maxInputs < 0 || *timeout <= 0 || *workers <= 0 || *solver == "" || *maxWindows < 0 {
		fs.Usage()
		return 2
	}
	if *circuitPath == "-" && fs.Arg(0) == "-" {
		fmt.Fprintln(stderr, "circuit-resynth: -circuit and TABLE_FILE cannot both be '-'")
		return 2
	}
	forceIn, err := parseForceIn(*forceInRaw)
	if err != nil {
		fmt.Fprintf(stderr, "circuit-resynth: %v\n", err)
		return 2
	}

	var circuitBytes []byte
	if *circuitPath == "-" {
		circuitBytes, _, _, err = safefile.ReadSpec("-", stdin, strictjson.DefaultMaxBytes)
	} else {
		circuitBytes, err = os.ReadFile(*circuitPath)
	}
	if err != nil {
		fmt.Fprintf(stderr, "circuit-resynth: read circuit: %v\n", err)
		return 2
	}
	initial, err := ParseLeanCircuit(string(circuitBytes))
	if err != nil {
		fmt.Fprintf(stderr, "circuit-resynth: parse circuit: %v\n", err)
		return 2
	}

	var specIn io.Reader = stdin
	if fs.Arg(0) != "-" {
		f, err := os.Open(fs.Arg(0))
		if err != nil {
			fmt.Fprintf(stderr, "circuit-resynth: open spec: %v\n", err)
			return 2
		}
		defer f.Close()
		specIn = f
	}
	var spec Spec
	if *examples {
		spec, err = ReadExamples(specIn)
	} else {
		spec, err = ReadTable(specIn)
	}
	if err != nil {
		fmt.Fprintf(stderr, "circuit-resynth: read spec: %v\n", err)
		return 2
	}

	res, err := Resynthesize(context.Background(), spec, initial, ResynthOptions{
		ODC:        *odc,
		Plateau:    *plateau,
		AllowNot:   *allowNot,
		MaxWin:     *maxWin,
		MaxInputs:  *maxInputs,
		ForceIn:    forceIn,
		Seed:       *seed,
		Timeout:    *timeout,
		Workers:    *workers,
		StopFile:   *stopFile,
		MaxWindows: *maxWindows,
	}, cadicalSolver(*solver))
	if err != nil {
		fmt.Fprintf(stderr, "circuit-resynth: %v\n", err)
		return 2
	}

	if _, err := fmt.Fprintln(stdout, res.Circuit.Lean()); err != nil {
		fmt.Fprintf(stderr, "circuit-resynth: write stdout: %v\n", err)
		return 2
	}
	mode := "plain"
	if *odc {
		mode = "odc"
	}
	fmt.Fprintf(stderr, "RESYNTH mode=%s initial_gates=%d final_gates=%d windows=%d improvements=%d plateau=%d stopped=%v timed_out=%v verified=%d\n",
		mode, res.InitialGates, res.FinalGates, res.WindowsTried, res.Improvements, res.PlateauMoves, res.Stopped, res.TimedOut, len(spec.Labels))
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}
