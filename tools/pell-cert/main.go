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

type verifyReport struct {
	Status            string   `json:"status"`
	ID                string   `json:"id"`
	SpecSHA256        string   `json:"spec_sha256"`
	Primes            []int64  `json:"primes"`
	CutoffK           int      `json:"cutoff_k"`
	DiscriminantCount int      `json:"discriminant_count"`
	SolutionCount     int      `json:"solution_count"`
	Solutions         []string `json:"solutions"`
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	flags := flag.NewFlagSet("pell-cert", flag.ContinueOnError)
	flags.SetOutput(stderr)
	mode := flags.String("mode", "solve", "operation mode: solve or verify")
	path := flags.String("spec", "", "input JSON spec (solve) or certificate (verify), or - for stdin")
	format := flags.String("format", "json", "output format: json, markdown, or lean")
	emit := flags.String("emit", "", "write an unconditional Lean 4 certificate to this file on completion")
	force := flags.Bool("force", false, "replace an existing regular, singly linked output")
	maxBytes := flags.Int64("max-bytes", defaultMaxBytes, "maximum bytes in the input")

	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	fail := func(code int, err error) int {
		fmt.Fprintln(stderr, "pell-cert:", safefile.SanitizeField(err.Error()))
		return code
	}

	var emitSet bool
	flags.Visit(func(f *flag.Flag) {
		if f.Name == "emit" {
			emitSet = true
		}
	})
	if flags.NArg() != 0 || *path == "" || *maxBytes <= 0 || *maxBytes >= int64(math.MaxInt) ||
		((*force || emitSet) && *emit == "") ||
		(*mode != "solve" && *mode != "verify") ||
		(*format != "json" && *format != "markdown" && *format != "lean") {
		return fail(2, fmt.Errorf("invalid arguments (see -help)"))
	}

	raw, inputPath, inputInfo, err := readInput(*path, stdin, *maxBytes)
	if err != nil {
		return fail(1, err)
	}
	specHash := fmt.Sprintf("%x", sha256.Sum256(raw))

	var cert *certificate
	switch *mode {
	case "solve":
		s, err := parseSolveSpec(raw)
		if err != nil {
			return fail(2, err)
		}
		cert, err = solveSpecCertificate(s)
		if err != nil {
			return fail(1, err)
		}
	case "verify":
		cert, err = parseCertificate(raw)
		if err != nil {
			return fail(2, err)
		}
		if err := verifyCertificate(cert); err != nil {
			return fail(1, err)
		}
	}

	var leanCode string
	if *emit != "" || *format == "lean" {
		leanCode, err = renderLean(cert, specHash)
		if err != nil {
			return fail(1, err)
		}
		if *emit != "" {
			opts := safefile.PublishOptions{
				Force:      *force,
				Mode:       0o600,
				TempPrefix: ".pell-cert-",
			}
			if inputPath != "" {
				opts.NoAliasPaths = []string{inputPath}
			}
			if inputInfo != nil {
				opts.NoAliasInfos = []os.FileInfo{inputInfo}
			}
			if err := safefile.PublishAtomic(*emit, []byte(leanCode), opts); err != nil {
				return fail(1, err)
			}
		}
	}

	if err := writeOutput(stdout, *mode, *format, cert, specHash, leanCode); err != nil {
		return fail(1, err)
	}
	return 0
}

func readInput(path string, reader io.Reader, limit int64) ([]byte, string, os.FileInfo, error) {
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
			return nil, "", nil, fmt.Errorf("input must be a regular file")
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
		err = fmt.Errorf("input exceeds max-bytes (%d)", limit)
	}
	return raw, inputPath, inputInfo, err
}

func writeOutput(out io.Writer, mode, format string, cert *certificate, specHash, leanCode string) error {
	switch format {
	case "json":
		enc := json.NewEncoder(out)
		enc.SetIndent("", "  ")
		if mode == "solve" {
			return enc.Encode(cert)
		}
		sols := make([]string, len(cert.Solutions))
		for i, s := range cert.Solutions {
			sols[i] = s.String()
		}
		return enc.Encode(verifyReport{
			Status:            "verified",
			ID:                cert.ID,
			SpecSHA256:        specHash,
			Primes:            cert.Primes,
			CutoffK:           cert.CutoffK,
			DiscriminantCount: len(cert.Discriminants),
			SolutionCount:     len(cert.Solutions),
			Solutions:         sols,
		})
	case "lean":
		_, err := io.WriteString(out, leanCode)
		return err
	default:
		var md strings.Builder
		fmt.Fprintf(&md, "# Pell-Lucas smooth-pair certificate: %s\n\n", cert.ID)
		fmt.Fprintf(&md, "- Primes `S`: `%v`\n", cert.Primes)
		fmt.Fprintf(&md, "- Lehmer cutoff `K`: `%d`\n", cert.CutoffK)
		fmt.Fprintf(&md, "- Squarefree discriminants: `%d`\n", len(cert.Discriminants))
		fmt.Fprintf(&md, "- Verified smooth pairs `(n, n+1)`: `%d`\n\n", len(cert.Solutions))
		md.WriteString("| D | Factors | x1 | y1 | CF Steps |\n")
		md.WriteString("|---:|---|---:|---:|---:|\n")
		for _, dc := range cert.Discriminants {
			fmt.Fprintf(&md, "| %s | %v | %s | %s | %d |\n", dc.D, dc.Factors, dc.X1, dc.Y1, len(dc.CFTrace))
		}
		md.WriteString("\n## Solutions\n\n")
		if len(cert.Solutions) == 0 {
			md.WriteString("None.\n")
		} else {
			sols := make([]string, len(cert.Solutions))
			for i, s := range cert.Solutions {
				sols[i] = s.String()
			}
			md.WriteString(strings.Join(sols, ", ") + "\n")
		}
		_, err := io.WriteString(out, md.String())
		return err
	}
}
