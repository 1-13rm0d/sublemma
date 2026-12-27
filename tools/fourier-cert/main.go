package main

import (
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"strings"
	"syscall"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	flags := flag.NewFlagSet("fourier-cert", flag.ContinueOnError)
	flags.SetOutput(stderr)
	path := flags.String("spec", "", "Fourier certificate JSON file or - for stdin")
	format := flags.String("format", "json", "output format: json, markdown, or lean")
	emit := flags.String("emit", "", "write a standalone Lean 4 certificate to this file on verification")
	force := flags.Bool("force", false, "replace an existing regular, singly linked output")
	maxBytes := flags.Int64("max-bytes", 4194304, "maximum bytes in the spec")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	fail := func(code int, err error) int {
		fmt.Fprintln(stderr, "fourier-cert:", safefile.SanitizeField(err.Error()))
		return code
	}
	var emitSet bool
	flags.Visit(func(f *flag.Flag) { emitSet = emitSet || f.Name == "emit" })
	if flags.NArg() != 0 || *path == "" || *maxBytes <= 0 || *maxBytes >= int64(math.MaxInt) ||
		((*force || emitSet) && *emit == "") ||
		(*format != "json" && *format != "markdown" && *format != "lean") {
		return fail(2, fmt.Errorf("invalid arguments (see -help)"))
	}

	raw, inputPath, inputInfo, err := readSpec(*path, stdin, *maxBytes)
	if err != nil {
		return fail(1, err)
	}
	s, err := parseSpec(raw)
	if err != nil {
		return fail(2, err)
	}

	r := verifySpec(s, fmt.Sprintf("%x", sha256.Sum256(raw)))
	status := 0
	var certificate string
	if r.Status != statusVerified {
		status = 1
	} else if *emit != "" || *format == "lean" {
		certificate, err = renderLean(s, r)
		if err != nil {
			return fail(1, err)
		}
		if *emit != "" {
			opts := safefile.PublishOptions{
				Force:      *force,
				Mode:       0o600,
				TempPrefix: ".fourier-cert-",
			}
			if inputPath != "" {
				opts.NoAliasPaths = []string{inputPath}
			}
			if inputInfo != nil {
				opts.NoAliasInfos = []os.FileInfo{inputInfo}
			}
			if err := safefile.PublishAtomic(*emit, []byte(certificate), opts); err != nil {
				return fail(1, err)
			}
		}
	}

	if err := writeReport(stdout, *format, r, certificate); err != nil {
		return fail(1, err)
	}
	return status
}

func readSpec(path string, reader io.Reader, limit int64) ([]byte, string, os.FileInfo, error) {
	var inputPath string
	var inputInfo os.FileInfo
	if path != "-" {
		f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
		if err != nil {
			return nil, "", nil, err
		}
		defer f.Close()
		inputInfo, err = f.Stat()
		if err != nil {
			return nil, "", nil, err
		}
		if !inputInfo.Mode().IsRegular() {
			return nil, "", nil, fmt.Errorf("spec must be a regular file")
		}
		inputPath, err = filepath.EvalSymlinks(path)
		if err == nil {
			inputPath, err = filepath.Abs(inputPath)
		}
		if err != nil {
			return nil, "", nil, err
		}
		reader = f
	} else if file, ok := reader.(*os.File); ok {
		var err error
		inputInfo, err = file.Stat()
		if err != nil {
			return nil, "", nil, err
		}
	}
	raw, err := io.ReadAll(io.LimitReader(reader, limit+1))
	if err == nil && int64(len(raw)) > limit {
		err = fmt.Errorf("spec exceeds max-bytes (%d)", limit)
	}
	return raw, inputPath, inputInfo, err
}

func writeReport(out io.Writer, format string, r Report, lean string) error {
	switch format {
	case "json":
		enc := json.NewEncoder(out)
		enc.SetIndent("", "  ")
		return enc.Encode(r)
	case "lean":
		if lean == "" {
			if r.Reason != "" {
				lean = fmt.Sprintf("-- %s: %s (%s)\n",
					safefile.SanitizeField(r.ID), r.Status, safefile.SanitizeField(r.Reason))
			} else {
				lean = fmt.Sprintf("-- %s: %s\n", safefile.SanitizeField(r.ID), r.Status)
			}
		}
		_, err := io.WriteString(out, lean)
		return err
	default:
		var md strings.Builder
		fmt.Fprintf(&md, "# Fourier certificate for %s\n\n", safefile.SanitizeField(r.ID))
		fmt.Fprintf(&md, "Mode **%s**, status **%s**. Group `%s` (moduli `%v`, order %d, exponent %d, cyclotomic degree %d).\n\n",
			r.Mode, r.Status, r.Group.Kind, r.Group.Moduli, r.Group.Order, r.Group.Exponent, r.CyclotomicDegree)
		fmt.Fprintf(&md, "- Orthogonality: `%v`\n", r.OrthogonalityOK)
		if r.ParsevalOK != nil {
			fmt.Fprintf(&md, "- Parseval: `%v`", *r.ParsevalOK)
			if r.ParsevalLHS != "" {
				fmt.Fprintf(&md, " (`%s` = `%s`)", r.ParsevalLHS, r.ParsevalRHS)
			}
			md.WriteString("\n")
		}
		if r.InversionOK != nil {
			fmt.Fprintf(&md, "- Fourier inversion: `%v`\n", *r.InversionOK)
		}
		if r.ConvolutionOK != nil {
			fmt.Fprintf(&md, "- Convolution theorem: `%v`\n", *r.ConvolutionOK)
		}
		if r.CosetOK != nil {
			fmt.Fprintf(&md, "- Coset restriction: `%v`\n", *r.CosetOK)
		}
		if len(r.CapChecks) > 0 {
			md.WriteString("\n| Size | Parseval sum | Contradicted | Detail |\n")
			md.WriteString("|---:|---:|---|---|\n")
			for _, c := range r.CapChecks {
				fmt.Fprintf(&md, "| %d | %d | %v | %s |\n", c.Size, c.ParsevalSum, c.Contradicted, safefile.SanitizeField(c.Detail))
			}
		}
		if r.Reason != "" {
			fmt.Fprintf(&md, "\nReason: %s\n", safefile.SanitizeField(r.Reason))
		}
		_, err := io.WriteString(out, md.String())
		return err
	}
}
