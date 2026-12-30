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
	fs := flag.NewFlagSet("interval-horner-cert", flag.ContinueOnError)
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
			if info, statErr := f.Stat(); statErr == nil {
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

	if spec.Mode == modeBernsteinPositivity || spec.Mode == modeTaylor || spec.Mode == modePolya {
		if *emitPath != "" {
			fmt.Fprintf(stderr, "emit Lean failed: lean emission is not supported for %s mode\n", spec.Mode)
			return 2
		}
		verify := VerifyBernstein
		if spec.Mode != modeBernsteinPositivity {
			verify = verifyExact
		}
		res, err := verify(spec)
		if err != nil {
			fmt.Fprintf(stderr, "certificate rejected: %v\n", err)
			return 1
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
			if spec.Mode != modeBernsteinPositivity {
				fmt.Fprintf(&sb, "interval-horner-cert %s (mode=%s, relation=%s 0) ok=%t\n", res.ID, res.Mode, res.Relation, res.OK)
			} else {
				fmt.Fprintf(&sb, "interval-horner-cert %s (mode=%s, relation=%s 0, degree=%d, domain=[%s, %s])\n",
					res.ID, res.Mode, res.Relation, *res.Degree, res.DomainLower, res.DomainUpper)
				fmt.Fprintf(&sb, "verified=%d/%d, min_bernstein_coeff=%s, ok=%t\n",
					res.VerifiedCount, len(res.BernsteinSubintervals), res.MinBernsteinCoeff, res.OK)
			}
			if res.Reason != "" {
				fmt.Fprintf(&sb, "reason: %s\n", res.Reason)
			}
			if _, err := io.WriteString(stdout, sb.String()); err != nil {
				fmt.Fprintf(stderr, "write text: %v\n", err)
				return 2
			}
		}
		if !res.OK {
			return 1
		}
		return 0
	}

	vc, err := Certify(spec)
	if err != nil {
		fmt.Fprintf(stderr, "certificate rejected: %v\n", err)
		return 1
	}

	res := vc.Result
	if *emitPath != "" {
		leanSrc, err := vc.EmitLean()
		if err != nil {
			fmt.Fprintf(stderr, "emit Lean failed: %v\n", err)
			return 1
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
		var sb strings.Builder
		fmt.Fprintf(&sb, "interval-horner-cert %s (%s, sense=%s, strict=%t, target=%s, scale=%s)\n",
			res.ID, res.Mode, res.Sense, res.Strict, res.Target, res.Scale)
		fmt.Fprintf(&sb, "theorem: %s.%s\n", res.Namespace, res.Theorem)
		fmt.Fprintf(&sb, "leaves: %d (max_depth=%d, chunks=%d, max_chunk_leaves=%d/%d, bands=%d, hierarchical=%t)\n",
			res.TotalLeaves, res.MaxDepthReached, res.NumChunks, res.MaxChunkLeaves, res.MaxLeavesPerChunk, res.NumBands, res.Hierarchical)
		if res.EmittedPath != "" {
			fmt.Fprintf(&sb, "emitted: %s (%d bytes)\n", res.EmittedPath, res.EmittedBytes)
		}
		if _, err := io.WriteString(stdout, sb.String()); err != nil {
			fmt.Fprintf(stderr, "write text: %v\n", err)
			return 2
		}
	}
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}
