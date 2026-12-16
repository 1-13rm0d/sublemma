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
	flags := flag.NewFlagSet("orbit-cert", flag.ContinueOnError)
	flags.SetOutput(stderr)
	path := flags.String("spec", "", "orbit JSON file or - for stdin")
	format := flags.String("format", "json", "output format: json, markdown, or lean")
	emit := flags.String("emit", "", "write a Lean certificate to this file on completion")
	wrapper := flags.String("wrapper", "standalone", "Lean wrapper: standalone or oma")
	force := flags.Bool("force", false, "replace an existing regular, singly linked output")
	maxBytes := flags.Int64("max-bytes", 4194304, "maximum bytes in the spec")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	fail := func(code int, err error) int {
		fmt.Fprintln(stderr, "orbit-cert:", safefile.SanitizeField(err.Error()))
		return code
	}
	var emitSet bool
	flags.Visit(func(f *flag.Flag) { emitSet = emitSet || f.Name == "emit" })
	if flags.NArg() != 0 || *path == "" || *maxBytes <= 0 || *maxBytes >= int64(math.MaxInt) ||
		((*force || emitSet) && *emit == "") ||
		(*format != "json" && *format != "markdown" && *format != "lean") ||
		(*wrapper != "standalone" && *wrapper != "oma") {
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
	if s.mode == modeModularSieve && *wrapper != "standalone" {
		return fail(2, fmt.Errorf("modular_sieve only supports -wrapper standalone"))
	}
	r := replay(s, fmt.Sprintf("%x", sha256.Sum256(raw)), *format == "json")
	status := 0
	var certificate string
	if r.Status == unresolved {
		status = 1
	} else {
		needLean := *emit != "" || *format == "lean"
		if needLean {
			if s.mode == modeModularSieve && s.sieve != nil {
				var ok bool
				certificate, ok = renderModularSieveLeanBounded(s, r)
				if !ok {
					markSieveBudgetExhausted(&r, "max_output_bytes")
					certificate = ""
					status = 1
					needLean = false
				}
			} else {
				certificate = renderLean(s, r, *wrapper)
			}
		}
		if needLean && *emit != "" {
			opts := safefile.PublishOptions{
				Force:      *force,
				Mode:       0o600,
				TempPrefix: ".orbit-cert-",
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

func writeReport(out io.Writer, format string, r report, lean string) error {
	switch format {
	case "json":
		enc := json.NewEncoder(out)
		enc.SetIndent("", "  ")
		return enc.Encode(r)
	case "lean":
		if lean == "" {
			lean = fmt.Sprintf("-- %s: %s\n", r.ID, r.Status)
		}
		_, err := io.WriteString(out, lean)
		return err
	default:
		var md strings.Builder
		if r.Sieve != nil {
			fmt.Fprintf(&md, "# Modular sieve for %s\n\nStatus **%s**. Base `%s`, offsets `%v`, modulus `%s`, range `[%d, %d)` (%d chunks, %d survivors).\n",
				r.ID, r.Status, r.Sieve.Base, r.Sieve.Offsets, r.Sieve.Modulus, r.Sieve.Start, r.Sieve.Stop, r.Sieve.ChunkCount, r.Sieve.SurvivorCount)
			if r.Sieve.Budget != "" {
				fmt.Fprintf(&md, "\nBudget exhausted: `%s`.\n", r.Sieve.Budget)
			}
			_, err := io.WriteString(out, md.String())
			return err
		}
		fmt.Fprintf(&md, "# Orbit replay for %s\n\nStatus **%s**. %d distinct states, %d transitions computed, %d memo hits.\n\n",
			r.ID, r.Status, r.States, r.Transitions, r.MemoHits)
		md.WriteString("| Seed | Status | Step | Value | Prefix | Period | Budget |\n")
		md.WriteString("|---|---|---:|---|---:|---:|---|\n")
		for _, item := range r.Results {
			step, value, prefix, period := "", "", "", ""
			if item.Step != nil {
				step, value = fmt.Sprint(*item.Step), fmt.Sprint(item.Value)
			}
			if item.Prefix != nil {
				prefix, period = fmt.Sprint(*item.Prefix), fmt.Sprint(item.Period)
			}
			fmt.Fprintf(&md, "| %s | %s | %s | %s | %s | %s | %s |\n",
				item.Seed, item.Status, step, value, prefix, period, item.Budget)
		}
		_, err := io.WriteString(out, md.String())
		return err
	}
}
