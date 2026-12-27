package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
)

func decodeSpec(r io.Reader) (Spec, error) {
	limited := &io.LimitedReader{R: r, N: 8 << 20}
	dec := json.NewDecoder(limited)
	dec.DisallowUnknownFields()
	var wire struct {
		Spec
		RawPrimal json.RawMessage `json:"primal"`
	}
	if err := dec.Decode(&wire); err != nil {
		return Spec{}, fmt.Errorf("invalid JSON spec: %w", err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return Spec{}, errors.New("trailing data after JSON spec")
	}
	if limited.N == 0 && (wire.Mode == "optimal" || wire.Mode == "tdi") {
		var extra [1]byte
		if _, err := io.ReadFull(r, extra[:]); err != io.EOF {
			return Spec{}, errors.New("JSON spec exceeds 8 MiB or input did not end")
		}
	}
	s := wire.Spec
	if wire.RawPrimal != nil {
		if s.Mode != "optimal" && s.Mode != "tdi" {
			return Spec{}, errors.New("invalid JSON spec: unknown field primal")
		}
		if err := json.Unmarshal(wire.RawPrimal, &s.Primal); err != nil {
			return Spec{}, fmt.Errorf("invalid primal: %w", err)
		}
	}
	return s, nil
}

func writeNoClobber(path string, data []byte) error {
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o644)
	if err != nil {
		return err
	}
	if _, err := f.Write(data); err != nil {
		_ = f.Close()
		_ = os.Remove(path)
		return err
	}
	return f.Close()
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("farkas-cert", flag.ContinueOnError)
	fs.SetOutput(stderr)

	integral := fs.Bool("integral-dual", false, "Require integral final optimal multipliers.")
	reduce := fs.Bool("caratheodory", false, "Reduce optimal dual support over the rationals.")
	specPath := fs.String("spec", "", "Path to strict JSON certificate spec, or '-' for stdin (required).")
	format := fs.String("format", "json", "Output format: json or markdown.")
	emitPath := fs.String("emit", "", "Optional no-clobber path for standalone Lean 4 proof.")

	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "unexpected positional argument(s): %v\n", fs.Args())
		return 2
	}
	if *specPath == "" {
		fmt.Fprintf(stderr, "missing required flag -spec\n")
		return 2
	}
	if *format != "json" && *format != "markdown" {
		fmt.Fprintf(stderr, "invalid -format %q (want json or markdown)\n", *format)
		return 2
	}

	var spec Spec
	var err error
	if *specPath == "-" {
		spec, err = decodeSpec(stdin)
	} else {
		var f *os.File
		f, err = os.Open(*specPath)
		if err != nil {
			fmt.Fprintf(stderr, "open spec: %v\n", err)
			return 2
		}
		defer f.Close()
		spec, err = decodeSpec(f)
	}
	if err != nil {
		fmt.Fprintf(stderr, "%v\n", err)
		return 2
	}

	vc, err := verify(spec, *integral, *reduce)
	if err != nil {
		fmt.Fprintf(stderr, "certificate rejected: %v\n", err)
		return 1
	}

	res := vc.Result
	if *emitPath != "" {
		leanSrc := []byte(vc.EmitLean())
		if len(leanSrc) == 0 {
			fmt.Fprintln(stderr, "Lean emission rejected by size or syntax checks")
			return 2
		}
		if err := writeNoClobber(*emitPath, leanSrc); err != nil {
			fmt.Fprintf(stderr, "emit Lean failed: %v\n", err)
			return 2
		}
		res.EmittedPath = *emitPath
		res.EmittedBytes = len(leanSrc)
	}

	if *format == "json" {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		if err := enc.Encode(res); err != nil {
			fmt.Fprintf(stderr, "write json: %v\n", err)
			return 2
		}
	} else {
		var sb strings.Builder
		fmt.Fprintf(&sb, "## Exact Rational Farkas Certificate (`%s`)\n\n", res.Mode)
		fmt.Fprintf(&sb, "- Theorem: `%s.%s`\n", res.Namespace, res.Theorem)
		fmt.Fprintf(&sb, "- Variables: `%d` (nonneg=`%t`), constraints: `%d` (active: `%d`)\n",
			res.NumVars, res.NonnegVars, res.NumRows, res.ActiveRows)
		fmt.Fprintf(&sb, "- Combined RHS: `%s`", res.CombinedRHS)
		if res.TargetBound != "" {
			fmt.Fprintf(&sb, " (sense=`%s`, bound=`%s`)", res.Sense, res.TargetBound)
		}
		sb.WriteByte('\n')
		if res.ReductionReverted {
			sb.WriteString("- Reduction reverted to preserve integrality\n")
		}
		if res.EmittedPath != "" {
			fmt.Fprintf(&sb, "- Emitted Lean: `%s` (`%d` bytes)\n", res.EmittedPath, res.EmittedBytes)
		}
		if _, err := io.WriteString(stdout, sb.String()); err != nil {
			fmt.Fprintf(stderr, "write markdown: %v\n", err)
			return 2
		}
	}
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}
