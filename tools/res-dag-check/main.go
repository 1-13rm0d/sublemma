// Command res-dag-check verifies bounded ordinary-resolution proof DAGs and
// replays the PHP(4,3) Abstract12 box-abstraction lift (58-line positive replay
// and cap-55 negative control) from #432.
//
// Usage:
//
//	res-dag-check (-php43 | -file SPEC.json) [-max-lines N] [-max-inferences N] [-format text|json]
//
// Exit codes:
//
//	0  valid refutation within all configured caps
//	1  valid refutation exceeds -max-lines / -max-inferences cap, or verification failed
//	2  usage, parse, symlink/non-regular input refusal, or I/O error
package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"syscall"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const maxSpecBytes = 16 * 1024 * 1024 // 16 MiB

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func readRegularFileBounded(path string, limit int64) ([]byte, error) {
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	info, err := f.Stat()
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("%q is not a regular file", path)
	}
	if info.Size() > limit {
		return nil, fmt.Errorf("%q exceeds %d byte limit", path, limit)
	}
	raw, err := io.ReadAll(io.LimitReader(f, limit+1))
	if err != nil {
		return nil, err
	}
	if int64(len(raw)) > limit {
		return nil, fmt.Errorf("%q exceeds %d byte limit", path, limit)
	}
	return raw, nil
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("res-dag-check", flag.ContinueOnError)
	fs.SetOutput(stderr)

	php43 := fs.Bool("php43", false, "replay the built-in PHP(4,3) Abstract12 box lift (58-line refutation)")
	filePath := fs.String("file", "", "JSON ResSpec file to verify")
	maxLines := fs.Int("max-lines", 0, "optional upper bound on total proof lines (axioms + inferences; 0 = uncapped)")
	maxInferences := fs.Int("max-inferences", 0, "optional upper bound on inferences (0 = uncapped)")
	format := fs.String("format", "text", "output format: text or json")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "res-dag-check: unexpected positional arguments\n")
		return 2
	}
	if *maxLines < 0 || *maxInferences < 0 {
		fmt.Fprintf(stderr, "res-dag-check: -max-lines and -max-inferences must be >= 0\n")
		return 2
	}
	if *format != "text" && *format != "json" {
		fmt.Fprintf(stderr, "res-dag-check: invalid -format %q (want text or json)\n", *format)
		return 2
	}
	hasFile := strings.TrimSpace(*filePath) != ""
	if *php43 == hasFile {
		fmt.Fprintf(stderr, "res-dag-check: specify exactly one of -php43 or -file\n")
		return 2
	}

	var spec ResSpec
	if *php43 {
		var err error
		spec, err = LiftPHP43BoxToResolution(PHP43Abstract12, *maxLines)
		if err != nil {
			fmt.Fprintf(stderr, "res-dag-check: lift PHP(4,3): %v\n", err)
			return 1
		}
	} else {
		raw, err := readRegularFileBounded(*filePath, maxSpecBytes)
		if err != nil {
			fmt.Fprintf(stderr, "res-dag-check: read -file: %v\n", err)
			return 2
		}
		if err := strictjson.DecodeBytes(raw, &spec, strictjson.Options{
			MaxBytes:              maxSpecBytes,
			DisallowUnknownFields: true,
			RejectNulls:           true,
		}); err != nil {
			fmt.Fprintf(stderr, "res-dag-check: parse -file: %v\n", err)
			return 2
		}
		for i, ax := range spec.Axioms {
			if ax == nil {
				fmt.Fprintf(stderr, "res-dag-check: parse -file: axiom %d is nil\n", i)
				return 2
			}
		}
		for i, st := range spec.Steps {
			if st.Clause == nil {
				fmt.Fprintf(stderr, "res-dag-check: parse -file: step %d missing clause\n", i)
				return 2
			}
		}
		if spec.MaxLines < 0 || spec.MaxInferences < 0 {
			fmt.Fprintf(stderr, "res-dag-check: invalid negative cap in -file\n")
			return 2
		}
		if *maxLines > 0 && (spec.MaxLines == 0 || *maxLines < spec.MaxLines) {
			spec.MaxLines = *maxLines
		}
	}
	if *maxInferences > 0 && (spec.MaxInferences == 0 || *maxInferences < spec.MaxInferences) {
		spec.MaxInferences = *maxInferences
	}

	rep, err := VerifyResolutionDAG(spec)
	if err != nil {
		fmt.Fprintf(stderr, "res-dag-check: verification failed: %v\n", err)
		return 1
	}

	if *format == "json" {
		enc, err := json.MarshalIndent(rep, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "res-dag-check: marshal json: %v\n", err)
			return 2
		}
		enc = append(enc, '\n')
		if _, err := stdout.Write(enc); err != nil {
			fmt.Fprintf(stderr, "res-dag-check: write stdout: %v\n", err)
			return 2
		}
	} else {
		if _, err := fmt.Fprintf(stdout, "refutation=%t within_cap=%t axioms=%d inferences=%d total_lines=%d max_width=%d detail=%s\n",
			rep.Refutation, rep.WithinCap, rep.Axioms, rep.Inferences, rep.TotalLines, rep.MaxWidth, rep.Detail); err != nil {
			fmt.Fprintf(stderr, "res-dag-check: write stdout: %v\n", err)
			return 2
		}
	}

	if !rep.WithinCap {
		return 1
	}
	return 0
}
