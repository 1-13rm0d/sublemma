package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("ncsos-cert", flag.ContinueOnError)
	var flagErr bytes.Buffer
	fs.SetOutput(&flagErr)

	specPath := fs.String("spec", "", "path to JSON NC-SOS certificate spec, or '-' for stdin (required)")
	format := fs.String("format", "json", "output format: json, markdown, or lean")
	emitPath := fs.String("emit", "", "optional path to write standalone Lean 4 proof (only when verified)")
	force := fs.Bool("force", false, "replace an existing regular, singly linked -emit output file")
	maxBytes := fs.Int64("max-bytes", DefaultMaxSpecBytes, "maximum bytes in the certificate spec")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			_, _ = io.WriteString(stderr, flagErr.String())
			return certkit.ExitOK
		}
		fmt.Fprint(stderr, safefile.SanitizeField(flagErr.String())+"\n")
		return certkit.ExitUsage
	}

	fail := func(code int, err error) int {
		fmt.Fprintln(stderr, "ncsos-cert:", safefile.SanitizeField(err.Error()))
		return code
	}

	var emitSet bool
	fs.Visit(func(f *flag.Flag) {
		if f.Name == "emit" {
			emitSet = true
		}
	})

	if fs.NArg() != 0 {
		return fail(certkit.ExitUsage, fmt.Errorf("unexpected positional arguments: %s", strings.Join(fs.Args(), " ")))
	}
	if *specPath == "" {
		return fail(certkit.ExitUsage, errors.New("-spec is required"))
	}
	if *maxBytes <= 0 || *maxBytes >= int64(math.MaxInt) {
		return fail(certkit.ExitUsage, fmt.Errorf("invalid -max-bytes %d", *maxBytes))
	}
	if *format != "json" && *format != "markdown" && *format != "lean" {
		return fail(certkit.ExitUsage, fmt.Errorf("unsupported -format %q (want json, markdown, or lean)", *format))
	}
	if (*force || emitSet) && *emitPath == "" {
		return fail(certkit.ExitUsage, errors.New("-emit must be non-empty when specified or used with -force"))
	}

	raw, inputPath, inputInfo, err := readSpec(*specPath, stdin, *maxBytes)
	if err != nil {
		return fail(certkit.ExitUsage, fmt.Errorf("read spec: %w", err))
	}

	sum := sha256.Sum256(raw)
	shaHex := hex.EncodeToString(sum[:])

	spec, err := ParseSpec(raw, *maxBytes)
	if err != nil {
		return fail(certkit.ExitUsage, fmt.Errorf("invalid spec: %w", err))
	}

	rep, vc := Verify(spec, raw, shaHex)
	var leanCode string
	if rep.Status == statusVerified && (*emitPath != "" || *format == "lean") {
		leanCode, err = EmitLean(vc)
		if err != nil {
			return fail(certkit.ExitInvalid, fmt.Errorf("emit lean: %w", err))
		}
		// Publish -emit atomically BEFORE writing success output to stdout.
		if *emitPath != "" {
			opts := safefile.PublishOptions{
				Force:      *force,
				Mode:       0o644,
				TempPrefix: ".ncsos-cert-",
			}
			if inputPath != "" {
				opts.NoAliasPaths = []string{inputPath}
			}
			if inputInfo != nil {
				opts.NoAliasInfos = []os.FileInfo{inputInfo}
			}
			if err := safefile.PublishAtomic(*emitPath, []byte(leanCode), opts); err != nil {
				return fail(certkit.ExitInvalid, fmt.Errorf("publish %s: %w", *emitPath, err))
			}
		}
	}

	var outBuf bytes.Buffer
	if err := writeReport(&outBuf, *format, sanitizeReport(*rep), leanCode); err != nil {
		return fail(certkit.ExitInvalid, fmt.Errorf("format output: %w", err))
	}
	if _, err := stdout.Write(outBuf.Bytes()); err != nil {
		return fail(certkit.ExitInvalid, fmt.Errorf("write stdout: %w", err))
	}

	if rep.Status != statusVerified {
		return certkit.ExitInvalid
	}
	return certkit.ExitOK
}

func readSpec(path string, stdin io.Reader, limit int64) ([]byte, string, os.FileInfo, error) {
	if path == "-" {
		var inputInfo os.FileInfo
		if f, ok := stdin.(*os.File); ok {
			info, err := f.Stat()
			if err != nil {
				return nil, "", nil, err
			}
			inputInfo = info
		}
		raw, err := io.ReadAll(io.LimitReader(stdin, limit+1))
		if err != nil {
			return nil, "", nil, err
		}
		if int64(len(raw)) > limit {
			return nil, "", nil, fmt.Errorf("stdin spec exceeds limit %d bytes", limit)
		}
		return raw, "", inputInfo, nil
	}

	raw, exists, err := safefile.ReadRegularBounded(path, limit, "spec")
	if err != nil {
		return nil, "", nil, err
	}
	if !exists {
		return nil, "", nil, os.ErrNotExist
	}
	inputInfo, err := os.Lstat(path)
	if err != nil {
		return nil, "", nil, err
	}
	absPath, err := filepath.Abs(path)
	if err != nil {
		return nil, "", nil, err
	}
	return raw, absPath, inputInfo, nil
}

func sanitizeReport(r Report) Report {
	r.Status = safefile.SanitizeField(r.Status)
	r.Mode = safefile.SanitizeField(r.Mode)
	r.TheoremName = safefile.SanitizeField(r.TheoremName)
	r.Direction = safefile.SanitizeField(r.Direction)
	r.Bound = safefile.SanitizeField(r.Bound)
	r.Reason = safefile.SanitizeField(r.Reason)
	r.Detail = safefile.SanitizeField(r.Detail)
	return r
}

func writeReport(w io.Writer, format string, r Report, leanCode string) error {
	switch format {
	case "json":
		enc := json.NewEncoder(w)
		enc.SetIndent("", "  ")
		return enc.Encode(r)
	case "lean":
		if leanCode == "" {
			leanCode = fmt.Sprintf("-- %s: %s (%s)\n", r.TheoremName, r.Status, r.Reason)
		}
		_, err := io.WriteString(w, leanCode)
		return err
	case "markdown":
		var b strings.Builder
		fmt.Fprintf(&b, "## ncsos-cert: %s (`%s`)\n\n", strings.ToUpper(r.Status), r.Mode)
		fmt.Fprintf(&b, "- Theorem: `%s`\n", r.TheoremName)
		fmt.Fprintf(&b, "- Input SHA-256: `%s` (%d bytes)\n", r.InputSHA256, r.CertBytes)
		fmt.Fprintf(&b, "- Generators: %d, Relations: %d\n", r.GeneratorCount, r.RelationCount)
		fmt.Fprintf(&b, "- Gram blocks: %d, Hermitian squares: %d, Ideal terms: %d (rewrite steps: %d)\n",
			r.GramBlockCount, r.SquareCount, r.IdealTermCount, r.RewriteSteps)
		if r.Bound != "" {
			fmt.Fprintf(&b, "- Bound (%s): `%s`\n", r.Direction, r.Bound)
		}
		if r.AttainmentVerified {
			b.WriteString("- Attainment witness: verified\n")
		}
		if r.Status != statusVerified {
			fmt.Fprintf(&b, "- Reason: `%s` -- %s\n", r.Reason, r.Detail)
		}
		_, err := io.WriteString(w, b.String())
		return err
	default:
		return fmt.Errorf("unsupported format %q", format)
	}
}
