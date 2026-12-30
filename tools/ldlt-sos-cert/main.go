package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	if len(args) > 0 && args[0] == "refute" {
		if err := runRefute(args[1:], stdin, stdout); err != nil {
			fmt.Fprintln(stderr, err)
			return 2
		}
		return 0
	}
	if len(args) > 0 && args[0] == "repair" {
		return runRepair(args[1:], stdin, stdout, stderr)
	}
	fs := flag.NewFlagSet("ldlt-sos-cert", flag.ContinueOnError)
	fs.SetOutput(stderr)

	specPath := fs.String("spec", "", "Path to strict JSON certificate spec, or '-' for stdin (required).")
	emitPath := fs.String("emit", "", "Optional atomic no-clobber path for standalone bare-Init Lean 4 certificate.")
	format := fs.String("format", "json", "Output format: json or text.")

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
	if *format != "json" && *format != "text" {
		fmt.Fprintf(stderr, "invalid -format %q (want json or text)\n", *format)
		return 2
	}

	var (
		spec       Spec
		err        error
		aliasPaths []string
		aliasInfos []os.FileInfo
	)
	if *specPath == "-" {
		if f, ok := stdin.(*os.File); ok {
			if info, statErr := f.Stat(); statErr != nil {
				fmt.Fprintln(stderr, statErr)
				return 2
			} else {
				aliasInfos = append(aliasInfos, info)
			}
		}
		spec, err = decodeSpec(stdin)
	} else {
		data, exists, readErr := safefile.ReadRegularBounded(*specPath, maxSpecBytes, "spec")
		if readErr != nil {
			fmt.Fprintf(stderr, "read spec: %v\n", readErr)
			return 2
		}
		if !exists {
			fmt.Fprintf(stderr, "read spec: %v\n", os.ErrNotExist)
			return 2
		}
		aliasPaths = append(aliasPaths, *specPath)
		spec, err = decodeSpec(strings.NewReader(string(data)))
	}
	if err != nil {
		fmt.Fprintf(stderr, "%v\n", err)
		return 2
	}

	vc, err := Certify(spec)
	if err != nil {
		fmt.Fprintf(stderr, "certificate rejected: %v\n", err)
		return 2
	}

	res := vc.Result
	if *emitPath != "" && !res.OK {
		fmt.Fprintln(stderr, "refuted: no Lean certificate written")
	} else if *emitPath != "" {
		leanSrc, err := vc.EmitLean()
		if err != nil {
			fmt.Fprintf(stderr, "emit Lean failed: %v\n", err)
			return 2
		}
		opts := safefile.PublishOptions{
			Mode:         0o644,
			NoAliasPaths: aliasPaths,
			NoAliasInfos: aliasInfos,
		}
		if err := safefile.PublishAtomic(*emitPath, []byte(leanSrc), opts); err != nil {
			fmt.Fprintf(stderr, "publish Lean failed: %v\n", err)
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
		if _, err := fmt.Fprintf(stdout, "ldlt-sos-cert %s OK=%t rank=%d reason=%s %s witness=%v value=%s\n", res.Mode, res.OK, res.Rank, res.Reason, res.Detail, res.Witness, res.WitnessValue); err != nil {
			fmt.Fprintln(stderr, err)
			return 2
		}
	}
	if !res.OK {
		return 1
	}
	return 0
}

func main() { os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr)) }
