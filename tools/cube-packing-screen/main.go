// Command cube-packing-screen finds, independently verifies, and optionally emits
// replayable Lean 4 pair-hull packing certificates for subcube-cover lower-bound
// draws (mode=lower) and positive-draw falsifications (mode=upper) on up to 6
// Boolean variables (#420).
//
// Usage:
//
//	cube-packing-screen [-vars 6] (-table N | -lo LO -hi HI) -cap K [-mode lower|upper] [-format text|json] [-emit-lean PATH]
//
// Exit codes:
//
//	0  verified packing exceeding cap found (certified_lower_bound or falsified_upper_bound)
//	1  inconclusive (maximum pair-hull packing <= cap)
//	2  usage, parse, or I/O error
package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strconv"
	"strings"
	"syscall"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func parseDecOrHexUint(raw string, bitSize int) (uint64, error) {
	s := strings.TrimSpace(raw)
	if strings.HasPrefix(s, "0x") || strings.HasPrefix(s, "0X") {
		return strconv.ParseUint(s[2:], 16, bitSize)
	}
	return strconv.ParseUint(s, 10, bitSize)
}

func writeRegularFileSafe(path string, data []byte) error {
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_TRUNC|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0o644)
	if err != nil {
		return err
	}
	info, err := f.Stat()
	if err != nil {
		_ = f.Close()
		return err
	}
	if !info.Mode().IsRegular() {
		_ = f.Close()
		return fmt.Errorf("%q is not a regular file", path)
	}
	if _, err := f.Write(data); err != nil {
		_ = f.Close()
		return err
	}
	return f.Close()
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("cube-packing-screen", flag.ContinueOnError)
	fs.SetOutput(stderr)

	vars := fs.Int("vars", 6, "number of Boolean variables (1..6)")
	tableStr := fs.String("table", "", "truth table uint64 (decimal or 0x hex)")
	loStr := fs.String("lo", "", "low 32-bit word of 6-bit truth table")
	hiStr := fs.String("hi", "", "high 32-bit word of 6-bit truth table")
	capVal := fs.Int("cap", -1, "cube cover cap K (searches for packing of size K+1)")
	mode := fs.String("mode", "lower", "draw mode: lower (lower-bound certificate) or upper (positive-draw falsifier)")
	format := fs.String("format", "text", "output format: text or json")
	emitLean := fs.String("emit-lean", "", "optional path to write a Lean 4 CubePackingCertificate (6-bit only, when packing found)")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "cube-packing-screen: unexpected positional arguments\n")
		return 2
	}
	if *vars < 1 || *vars > 6 {
		fmt.Fprintf(stderr, "cube-packing-screen: -vars must be in [1, 6], got %d\n", *vars)
		return 2
	}
	if *capVal < 0 {
		fmt.Fprintf(stderr, "cube-packing-screen: -cap >= 0 is required\n")
		return 2
	}
	if *mode != "lower" && *mode != "upper" {
		fmt.Fprintf(stderr, "cube-packing-screen: invalid -mode %q (want lower or upper)\n", *mode)
		return 2
	}
	if *format != "text" && *format != "json" {
		fmt.Fprintf(stderr, "cube-packing-screen: invalid -format %q (want text or json)\n", *format)
		return 2
	}

	hasTable := strings.TrimSpace(*tableStr) != ""
	hasLoHi := strings.TrimSpace(*loStr) != "" || strings.TrimSpace(*hiStr) != ""
	if hasTable == hasLoHi {
		fmt.Fprintf(stderr, "cube-packing-screen: specify either -table or both -lo and -hi\n")
		return 2
	}

	var table uint64
	if hasTable {
		v, err := parseDecOrHexUint(*tableStr, 64)
		if err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: invalid -table: %v\n", err)
			return 2
		}
		table = v
	} else {
		if *vars != 6 {
			fmt.Fprintf(stderr, "cube-packing-screen: -lo and -hi require -vars 6\n")
			return 2
		}
		if strings.TrimSpace(*loStr) == "" || strings.TrimSpace(*hiStr) == "" {
			fmt.Fprintf(stderr, "cube-packing-screen: both -lo and -hi are required together\n")
			return 2
		}
		lo, err := parseDecOrHexUint(*loStr, 32)
		if err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: invalid -lo: %v\n", err)
			return 2
		}
		hi, err := parseDecOrHexUint(*hiStr, 32)
		if err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: invalid -hi: %v\n", err)
			return 2
		}
		table = lo | (hi << 32)
	}

	if *emitLean != "" && *vars != 6 {
		fmt.Fprintf(stderr, "cube-packing-screen: -emit-lean requires -vars 6\n")
		return 2
	}

	res, err := ScreenCubeCover(*vars, table, *capVal, *mode)
	if err != nil {
		fmt.Fprintf(stderr, "cube-packing-screen: %v\n", err)
		return 2
	}

	if *emitLean != "" && len(res.Packing) > *capVal {
		leanSrc, err := EmitPackingCertificateLean(res.Lo, res.Hi, *capVal, res.Packing)
		if err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: emit lean: %v\n", err)
			return 2
		}
		if err := writeRegularFileSafe(*emitLean, []byte(leanSrc)); err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: write %q: %v\n", *emitLean, err)
			return 2
		}
	}

	if *format == "json" {
		enc, err := json.MarshalIndent(res, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: marshal json: %v\n", err)
			return 2
		}
		enc = append(enc, '\n')
		if _, err := stdout.Write(enc); err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: write stdout: %v\n", err)
			return 2
		}
	} else {
		if _, err := fmt.Fprintf(stdout, "verdict=%s vars=%d cap=%d packing_size=%d detail=%s\n",
			res.Verdict, res.Vars, res.Cap, res.PackingSize, res.Detail); err != nil {
			fmt.Fprintf(stderr, "cube-packing-screen: write stdout: %v\n", err)
			return 2
		}
		if len(res.Packing) > 0 {
			parts := make([]string, len(res.Packing))
			for i, p := range res.Packing {
				parts[i] = strconv.Itoa(p)
			}
			if _, err := fmt.Fprintf(stdout, "packing=%s\n", strings.Join(parts, " ")); err != nil {
				fmt.Fprintf(stderr, "cube-packing-screen: write stdout: %v\n", err)
				return 2
			}
		}
	}

	if res.Verdict == VerdictInconclusive {
		return 1
	}
	return 0
}
