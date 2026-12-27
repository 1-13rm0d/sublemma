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
	"syscall"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) (code int) {
	fail := func(code int, message string) int {
		fmt.Fprintln(stderr, "exact-algebra:", safefile.SanitizeField(message))
		return code
	}
	// Deep validators and arithmetic helpers raise only typed CLI failures.
	// Unexpected programmer errors retain their stack trace.
	defer func() {
		if recovered := recover(); recovered != nil {
			if f, ok := recovered.(failure); ok {
				code = fail(f.code, f.message)
				return
			}
			panic(recovered)
		}
	}()
	flags := flag.NewFlagSet("exact-algebra", flag.ContinueOnError)
	flags.SetOutput(stderr)
	path := flags.String("spec", "", "JSON spec file or - for stdin")
	format := flags.String("format", "json", "report format: json, markdown, or lean")
	emit := flags.String("emit", "", "atomically write Lean source to this file")
	force := flags.Bool("force", false, "replace an existing regular, singly linked output")
	maxBytes := flags.Int64("max-bytes", 4194304, "maximum input size in bytes")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	explicit := map[string]bool{}
	flags.Visit(func(f *flag.Flag) { explicit[f.Name] = true })
	if flags.NArg() != 0 || *path == "" || *maxBytes < 1 || *maxBytes >= int64(math.MaxInt) ||
		(explicit["emit"] && *emit == "") ||
		(*force && *emit == "") ||
		(*format != "json" && *format != "markdown" && *format != "lean") {
		return fail(2, "invalid arguments (see -help)")
	}
	raw, inputPath, input, err := readSpec(*path, stdin, *maxBytes)
	if err != nil {
		return fail(1, err.Error())
	}
	s := parseSpec(raw)
	if s.mode == "scalar_compare" && (*format == "lean" || *emit != "") {
		return fail(2, "scalar_compare supports only JSON and Markdown reports, without Lean emission")
	}
	r := s.solve(fmt.Sprintf("%x", sha256.Sum256(raw)))
	var lean string
	if *emit != "" || *format == "lean" {
		lean = renderLean(&s, &r)
		if *emit != "" {
			opts := safefile.PublishOptions{
				Force:      *force,
				Mode:       0o600,
				TempPrefix: ".exact-algebra-",
			}
			if inputPath != "" {
				opts.NoAliasPaths = []string{inputPath}
			}
			if input != nil {
				opts.NoAliasInfos = []os.FileInfo{input}
			}
			if err := safefile.PublishAtomic(*emit, []byte(lean), opts); err != nil {
				return fail(1, err.Error())
			}
		}
	}
	exitCode := 0
	switch *format {
	case "lean":
		_, err = io.WriteString(stdout, lean)
	case "json", "markdown":
		if *format == "markdown" {
			if _, err := fmt.Fprintf(stdout, "# Exact algebra — %s\n\n**%s**\n\n```json\n", r.Mode, r.Status); err != nil {
				return fail(1, err.Error())
			}
		}
		encoder := json.NewEncoder(stdout)
		encoder.SetIndent("", "  ")
		if s.mode == "scalar_compare" {
			encoder.SetEscapeHTML(false) // Keep < and > readable in review evidence.
		}
		err = encoder.Encode(r)
		if err == nil && *format == "markdown" {
			_, err = io.WriteString(stdout, "```\n")
		}
	}
	if err != nil {
		return fail(1, err.Error())
	}
	return exitCode
}

func readSpec(path string, stdin io.Reader, maxBytes int64) ([]byte, string, os.FileInfo, error) {
	var info os.FileInfo
	var absolute string
	var err error
	if path != "-" {
		f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
		if err != nil {
			return nil, "", nil, err
		}
		defer f.Close()
		info, err = f.Stat()
		if err != nil {
			return nil, "", nil, err
		}
		if !info.Mode().IsRegular() {
			return nil, "", nil, errors.New("spec must be a regular file")
		}
		absolute, err = filepath.Abs(path)
		if err != nil {
			return nil, "", nil, err
		}
		stdin = f
	} else if f, ok := stdin.(*os.File); ok {
		info, err = f.Stat()
		if err != nil {
			return nil, "", nil, err
		}
	}
	raw, err := io.ReadAll(io.LimitReader(stdin, maxBytes+1))
	if err == nil && int64(len(raw)) > maxBytes {
		err = errors.New("budget_exceeded: max-bytes")
	}
	return raw, absolute, info, err
}
