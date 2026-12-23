package main

import (
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

type report struct {
	OK                 bool   `json:"ok"`
	Status             string `json:"status"`
	PolyCount          int    `json:"poly_count"`
	TotalInverses      int    `json:"total_inverses"`
	EstimatedLeanBytes int    `json:"estimated_lean_bytes"`
	EmittedPath        string `json:"emitted_path,omitempty"`
	SpecSHA256         string `json:"spec_sha256"`
	Error              string `json:"error,omitempty"`
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("gf2-rabin-cert", flag.ContinueOnError)
	fs.SetOutput(stderr)

	specPath := fs.String("spec", "", "input JSON specification (file or - for stdin)")
	format := fs.String("format", "json", "report format: json or markdown")
	emit := fs.String("emit", "", "optional Lean certificate output path")
	wrapper := fs.String("wrapper", "standalone", "Lean wrapper: standalone")
	force := fs.Bool("force", false, "replace an existing Lean output file")
	timing := fs.Bool("timing", false, "write elapsed time to stderr")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}

	usageError := func(message string) int {
		fmt.Fprintf(stderr, "gf2-rabin-cert: %s\n", safefile.SanitizeField(message))
		return 2
	}

	if fs.NArg() != 0 {
		return usageError("positional arguments are not supported")
	}
	if *specPath == "" {
		return usageError("-spec is required")
	}
	if *format != "json" && *format != "markdown" {
		return usageError("-format must be json or markdown")
	}
	if *wrapper != "standalone" {
		return usageError("-wrapper must be standalone")
	}

	if *timing {
		start := time.Now()
		defer func() {
			fmt.Fprintf(stderr, "elapsed: %s\n", time.Since(start))
		}()
	}

	var input io.Reader = stdin
	if *specPath != "-" {
		f, err := os.Open(*specPath)
		if err != nil {
			return usageError(err.Error())
		}
		defer f.Close()
		input = f
	}

	raw, err := io.ReadAll(io.LimitReader(input, maxSpecBytes+1))
	if err != nil {
		return usageError(err.Error())
	}
	if int64(len(raw)) > maxSpecBytes {
		return usageError(fmt.Sprintf("spec exceeds %d bytes", maxSpecBytes))
	}

	spec, err := ParseSpec(raw)
	if err != nil {
		return usageError(err.Error())
	}
	if err := spec.Validate(); err != nil {
		return usageError(err.Error())
	}

	result := report{
		Status:     "verified",
		PolyCount:  len(spec.Polys),
		SpecSHA256: fmt.Sprintf("%x", sha256.Sum256(raw)),
	}

	finish := func() int {
		if err := writeReport(stdout, *format, result); err != nil {
			fmt.Fprintf(stderr, "gf2-rabin-cert: %s\n", safefile.SanitizeField(err.Error()))
			return 1
		}
		if !result.OK {
			return 1
		}
		return 0
	}

	fail := func(err error) int {
		result.OK = false
		result.Error = err.Error()
		switch {
		case errors.Is(err, ErrReducible):
			result.Status = "reducible"
		case errors.Is(err, ErrInvalidWitness):
			result.Status = "rejected"
		default:
			result.Status = "error"
		}
		return finish()
	}

	witnesses := make([]*GF2Witness, len(spec.Polys))
	for i, poly := range spec.Polys {
		w := poly.Witness
		if w != nil {
			err = VerifyWitness(poly.Exponents, w)
		} else {
			result.Status = "certified"
			w, err = BuildWitness(poly.Exponents)
		}
		if err != nil {
			return fail(fmt.Errorf("polys[%d]: %w", i, err))
		}
		witnesses[i] = w
		result.TotalInverses += len(w.Inverses)
	}

	if *emit != "" {
		src, err := EmitLean(spec, witnesses, *wrapper)
		if err != nil {
			return fail(err)
		}
		result.EstimatedLeanBytes = len(src)
		if err := safefile.PublishAtomic(*emit, []byte(src), safefile.PublishOptions{
			Mode:  0o644,
			Force: *force,
		}); err != nil {
			return fail(err)
		}
		result.EmittedPath = *emit
	} else {
		result.EstimatedLeanBytes = EstimateLeanBytes(spec, witnesses)
	}

	result.OK = true
	return finish()
}

func writeReport(out io.Writer, format string, result report) error {
	if format == "json" {
		enc := json.NewEncoder(out)
		enc.SetIndent("", "  ")
		return enc.Encode(result)
	}

	var b strings.Builder
	b.WriteString("# GF(2) Rabin certificate\n\n")
	fmt.Fprintf(&b, "- OK: %t\n", result.OK)
	fmt.Fprintf(&b, "- Status: %s\n", markdownField(result.Status))
	fmt.Fprintf(&b, "- Polynomials: %d\n", result.PolyCount)
	fmt.Fprintf(&b, "- Total inverses: %d\n", result.TotalInverses)
	fmt.Fprintf(&b, "- Estimated Lean bytes: %d\n", result.EstimatedLeanBytes)
	fmt.Fprintf(&b, "- Spec SHA-256: `%s`\n", markdownField(result.SpecSHA256))
	if result.EmittedPath != "" {
		fmt.Fprintf(&b, "- Emitted path: %s\n", markdownField(result.EmittedPath))
	}
	if result.Error != "" {
		fmt.Fprintf(&b, "- Error: %s\n", markdownField(result.Error))
	}
	_, err := io.WriteString(out, b.String())
	return err
}

func markdownField(s string) string {
	var b strings.Builder
	for _, r := range safefile.SanitizeField(s) {
		switch r {
		case '\r', '\n', '\t':
			b.WriteByte(' ')
		case '&':
			b.WriteString("&amp;")
		case '<':
			b.WriteString("&lt;")
		case '>':
			b.WriteString("&gt;")
		case '\\', '`', '*', '_', '{', '}', '[', ']', '(', ')', '#', '+', '-', '.', '!', '|', '~':
			b.WriteByte('\\')
			b.WriteRune(r)
		default:
			b.WriteRune(r)
		}
	}
	return b.String()
}
