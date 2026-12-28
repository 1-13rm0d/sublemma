package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"unicode"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const (
	exitOK       = 0
	exitRejected = 1
	exitUsage    = 2
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("sos-cert", flag.ContinueOnError)
	var flagErr bytes.Buffer
	fs.SetOutput(&flagErr)
	var specPath, format, emitPath string
	fs.StringVar(&specPath, "spec", "", "path to JSON SOS certificate spec, or '-' for stdin (required)")
	fs.StringVar(&format, "format", "json", "output format: json or markdown")
	fs.StringVar(&emitPath, "emit", "", "optional path to write standalone Lean 4 proof (only when verified)")
	if err := fs.Parse(args); err != nil {
		writeSanitized(stderr, flagErr.String())
		return exitUsage
	}
	if fs.NArg() != 0 {
		writeSanitized(stderr, fmt.Sprintf("sos-cert: unexpected positional arguments: %s\n", strings.Join(fs.Args(), " ")))
		return exitUsage
	}
	if specPath == "" {
		fmt.Fprintln(stderr, "sos-cert: -spec is required")
		return exitUsage
	}
	if format != "json" && format != "markdown" {
		writeSanitized(stderr, fmt.Sprintf("sos-cert: unsupported -format %q (want json or markdown)\n", format))
		return exitUsage
	}

	raw, inputPath, inputInfo, err := safefile.ReadSpec(specPath, stdin, maxSpecBytes)
	if err != nil {
		writeSanitized(stderr, fmt.Sprintf("sos-cert: read spec: %v\n", err))
		return exitUsage
	}
	sum := sha256.Sum256(raw)
	shaHex := hex.EncodeToString(sum[:])

	spec, err := ParseSpec(raw)
	if err != nil {
		writeSanitized(stderr, fmt.Sprintf("sos-cert: invalid spec: %v\n", err))
		return exitUsage
	}

	res := Verify(spec, raw, shaHex)
	if res.OK && emitPath != "" {
		leanCode, err := EmitLean(spec, res)
		if err != nil {
			writeSanitized(stderr, fmt.Sprintf("sos-cert: emit lean: %v\n", err))
			return exitUsage
		}
		opts := safefile.PublishOptions{
			Mode:       0o644,
			TempPrefix: ".sos-cert-",
		}
		if inputPath != "" {
			opts.NoAliasPaths = []string{inputPath}
		}
		if inputInfo != nil {
			opts.NoAliasInfos = []os.FileInfo{inputInfo}
		}
		if err := safefile.PublishAtomic(emitPath, []byte(leanCode), opts); err != nil {
			writeSanitized(stderr, fmt.Sprintf("sos-cert: write %s: %v\n", emitPath, err))
			return exitUsage
		}
	}

	switch format {
	case "json":
		enc, err := json.MarshalIndent(sanitizeResult(res), "", "  ")
		if err != nil {
			writeSanitized(stderr, fmt.Sprintf("sos-cert: marshal json: %v\n", err))
			return exitUsage
		}
		fmt.Fprintln(stdout, string(enc))
	case "markdown":
		fmt.Fprint(stdout, formatMarkdown(sanitizeResult(res)))
	}

	if !res.OK {
		return exitRejected
	}
	return exitOK
}

func sanitizeString(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for _, r := range s {
		if r == '\n' || r == '\t' {
			b.WriteRune(r)
			continue
		}
		if unicode.Is(unicode.Cc, r) || unicode.Is(unicode.Cf, r) || unicode.Is(unicode.Cs, r) || unicode.Is(unicode.Zl, r) || unicode.Is(unicode.Zp, r) {
			continue
		}
		b.WriteRune(r)
	}
	return b.String()
}

func sanitizeResult(r Result) Result {
	r.Mode = sanitizeString(r.Mode)
	r.TheoremName = sanitizeString(r.TheoremName)
	r.Reason = sanitizeString(r.Reason)
	r.Detail = sanitizeString(r.Detail)
	return r
}

func writeSanitized(w io.Writer, s string) {
	fmt.Fprint(w, sanitizeString(s))
}

func formatMarkdown(r Result) string {
	var b strings.Builder
	status := "REJECTED"
	if r.OK {
		status = "VERIFIED"
	}
	fmt.Fprintf(&b, "## sos-cert: %s (`%s`)\n\n", status, r.Mode)
	fmt.Fprintf(&b, "- Theorem: `%s`\n", r.TheoremName)
	fmt.Fprintf(&b, "- Input SHA-256: `%s` (%d bytes)\n", r.InputSHA256, r.CertBytes)
	fmt.Fprintf(&b, "- Squares: %d", r.SquareCount)
	if r.ExpandedSquares > 0 {
		fmt.Fprintf(&b, " (expanded: %d", r.ExpandedSquares)
		if r.GroupSize > 0 {
			fmt.Fprintf(&b, ", group size: %d", r.GroupSize)
		}
		b.WriteString(")")
	}
	b.WriteString("\n")
	if r.Bound != "" {
		fmt.Fprintf(&b, "- Bound: `%s`", r.Bound)
		if r.CeilBound != "" {
			fmt.Fprintf(&b, " (integer ceil: `%s`)", r.CeilBound)
		}
		b.WriteString("\n")
	}
	if !r.OK {
		fmt.Fprintf(&b, "- Reason: `%s` — %s\n", r.Reason, r.Detail)
	}
	return b.String()
}
