package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

func escapeErr(err error) string {
	if err == nil {
		return ""
	}
	return safefile.EscapeTerminalText(err.Error())
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("physics-cert-pack", flag.ContinueOnError)
	fs.SetOutput(io.Discard)

	inputPath := fs.String("input", "", "Path to exact-rational certificate JSON file (required)")
	problem := fs.String("problem", "", "Physics problem slug matching ^[a-z0-9][a-z0-9-]{4,70}$ (required)")
	login := fs.String("login", "", "GitHub login matching ^[A-Za-z0-9-]{1,39}$ (required)")
	seq := fs.Int("seq", 1, "Positive submission sequence number (>= 1)")
	outDir := fs.String("out-dir", ".", "Root output directory (writes evidence/physics/<problem>/<login>-<seq>/)")
	pythonBin := fs.String("python", defaultPythonBin, "Python 3 binary used for python3 -I self-check")
	format := fs.String("format", "json", "Output format: json or text")

	if err := fs.Parse(args); err != nil {
		fmt.Fprintf(stderr, "physics-cert-pack: %s\n", escapeErr(err))
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "physics-cert-pack: unexpected positional arguments: %q\n", safefile.EscapeTerminalText(strings.Join(fs.Args(), " ")))
		return 2
	}
	if strings.TrimSpace(*inputPath) == "" {
		fmt.Fprintln(stderr, "physics-cert-pack: -input is required")
		return 2
	}
	cleanOutDir := strings.TrimSpace(*outDir)
	if cleanOutDir == "" {
		fmt.Fprintln(stderr, "physics-cert-pack: -out-dir is required")
		return 2
	}
	if *format != "json" && *format != "text" {
		fmt.Fprintf(stderr, "physics-cert-pack: unsupported -format %q (expected json or text)\n", safefile.EscapeTerminalText(*format))
		return 2
	}
	cleanProblem := strings.TrimSpace(*problem)
	cleanLogin := strings.TrimSpace(*login)
	if err := ValidateProblemMeta(cleanProblem, cleanLogin, *seq); err != nil {
		fmt.Fprintf(stderr, "physics-cert-pack: %s\n", escapeErr(err))
		return 2
	}
	bundleDir := filepath.Join(cleanOutDir, "evidence", "physics", cleanProblem, fmt.Sprintf("%s-%d", cleanLogin, *seq))
	for _, name := range []string{"run.py", "claim.json", "README.md"} {
		if err := safefile.RejectAlias(*inputPath, filepath.Join(bundleDir, name)); err != nil {
			fmt.Fprintf(stderr, "physics-cert-pack: -out-dir: %s\n", escapeErr(err))
			return 2
		}
	}

	raw, exists, err := safefile.ReadRegularBounded(*inputPath, strictjson.DefaultMaxBytes, "input")
	if err != nil {
		fmt.Fprintf(stderr, "physics-cert-pack: read -input: %s\n", escapeErr(err))
		return 2
	}
	if !exists {
		fmt.Fprintf(stderr, "physics-cert-pack: read -input: file %q does not exist\n", safefile.EscapeTerminalText(*inputPath))
		return 2
	}
	var in PackInput
	if err := strictjson.DecodeBytes(raw, &in, strictjson.Options{
		DisallowUnknownFields: true,
		RejectNulls:           true,
	}); err != nil {
		fmt.Fprintf(stderr, "physics-cert-pack: parse -input: %s\n", escapeErr(err))
		return 2
	}

	res, err := PackageBundle(context.Background(), in, PackOptions{
		Problem:   cleanProblem,
		Login:     cleanLogin,
		Seq:       *seq,
		OutDir:    cleanOutDir,
		PythonBin: strings.TrimSpace(*pythonBin),
	})
	if err != nil {
		fmt.Fprintf(stderr, "physics-cert-pack: %s\n", escapeErr(err))
		return 1
	}

	if *format == "json" {
		enc := json.NewEncoder(stdout)
		enc.SetEscapeHTML(false)
		enc.SetIndent("", "  ")
		if err := enc.Encode(res); err != nil {
			fmt.Fprintf(stderr, "physics-cert-pack: encode json: %s\n", escapeErr(err))
			return 2
		}
		return 0
	}
	if _, err := fmt.Fprintf(stdout, "PACKED %s (%s) -> %s interval=[%s, %s] self_check=PASS\n",
		res.Problem, res.Kind, res.BundleDir, res.ClaimedInterval[0], res.ClaimedInterval[1]); err != nil {
		fmt.Fprintf(stderr, "physics-cert-pack: write stdout: %s\n", escapeErr(err))
		return 2
	}
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}
