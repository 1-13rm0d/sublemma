package main

import (
	"bufio"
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

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	flags := flag.NewFlagSet("finite-enum", flag.ContinueOnError)
	flags.SetOutput(stderr)
	path := flags.String("spec", "", "JSON spec file or - for stdin")
	format := flags.String("format", "json", "stdout format: json, markdown, or lean")
	emit := flags.String("emit", "", "atomically write a Lean certificate to this file")
	force := flags.Bool("force", false, "replace an existing regular singly linked output")
	maxBytes := flags.Int64("max-bytes", 4194304, "maximum spec input bytes")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	fail := func(code int, err error) int {
		fmt.Fprintln(stderr, "finite-enum:", safefile.SanitizeField(err.Error()))
		return code
	}
	explicit := map[string]bool{}
	flags.Visit(func(f *flag.Flag) { explicit[f.Name] = true })
	if flags.NArg() != 0 || *path == "" || *maxBytes <= 0 || *maxBytes == math.MaxInt64 ||
		(explicit["emit"] && *emit == "") ||
		(*force && *emit == "") ||
		(*format != "json" && *format != "markdown" && *format != "lean") {
		return fail(2, errors.New("invalid arguments (see -help)"))
	}
	raw, input, err := readSpec(*path, stdin, *maxBytes)
	if err != nil {
		return fail(1, err)
	}
	s, err := parseSpec(raw)
	if err != nil {
		return fail(2, err)
	}
	if s.Mode == "row_choices" && (explicit["emit"] || *format == "lean") {
		return fail(2, errors.New("row_choices does not support -emit or -format lean"))
	}
	var output *destination
	if *emit != "" {
		output, err = newDestination(*emit, input, *force)
		if err != nil {
			return fail(1, err)
		}
	}
	r := execute(s, *emit != "" || *format == "lean")
	var lean string
	code := 0
	switch r.Status {
	case "computed":
		// row_choices produces JSON/Markdown only; -emit and -format lean are rejected above.
	case "proved", "counterexample", "verified", "found", "counted":
		if output != nil || *format == "lean" {
			lean = renderLean(s, r)
		}
		if output != nil {
			if err := output.write(lean); err != nil {
				return fail(1, err)
			}
		}
	default:
		code = 1
	}
	if err := writeReport(stdout, *format, s, r, lean); err != nil {
		return fail(1, err)
	}
	if code != 0 && r.Error != "" {
		return fail(code, errors.New(r.Error))
	}
	return code
}

func readSpec(path string, stdin io.Reader, maxBytes int64) ([]byte, pathIdentity, error) {
	var input pathIdentity
	if path != "-" {
		file, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
		if err != nil {
			return nil, input, err
		}
		defer file.Close()
		input.info, err = file.Stat()
		if err != nil {
			return nil, input, err
		}
		if !input.info.Mode().IsRegular() {
			return nil, input, errors.New("spec file must be regular")
		}
		resolved, err := filepath.EvalSymlinks(path)
		if err != nil {
			return nil, input, err
		}
		input.path, err = filepath.Abs(resolved)
		if err != nil {
			return nil, input, err
		}
		current, err := os.Lstat(input.path)
		if err != nil {
			return nil, input, err
		}
		if !os.SameFile(input.info, current) {
			return nil, input, errors.New("spec file changed while opening")
		}
		stdin = file
	} else if file, ok := stdin.(*os.File); ok {
		var err error
		input.info, err = file.Stat()
		if err != nil {
			return nil, input, err
		}
	}
	if input.info != nil && input.info.Size() > maxBytes {
		return nil, input, fmt.Errorf("spec exceeds %d bytes", maxBytes)
	}
	raw, err := io.ReadAll(io.LimitReader(stdin, maxBytes+1))
	if err == nil && int64(len(raw)) > maxBytes {
		err = fmt.Errorf("spec exceeds %d bytes", maxBytes)
	}
	return raw, input, err
}

type witnessRow struct {
	A []value `json:"a"`
	B []value `json:"b"`
}

func writeReport(w io.Writer, format string, s *spec, r *result, lean string) error {
	switch format {
	case "lean":
		if lean == "" {
			lean = "-- finite-enum: " + r.Status + "\n"
		}
		_, err := io.WriteString(w, lean)
		return err
	case "json":
		return writeJSON(w, s, r)
	default:
		return writeMarkdown(w, s, r)
	}
}

// Append tuple rows one at a time so large tables do not need a second copy of
// the result in memory. Report metadata has stable struct order.
func writeJSON(w io.Writer, s *spec, r *result) error {
	header, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return err
	}
	out := bufio.NewWriter(w)
	out.Write(header[:len(header)-2])
	if r.Status == "counterexample" {
		if err := appendJSON(out, ",\n  \"counterexample\": ", tuple(s.outer, r.counterexample)); err != nil {
			return err
		}
	}
	if r.witnesses != nil {
		out.WriteString(",\n  \"witnesses\": [")
		for a, b := range r.witnesses {
			if err := appendReportRow(out, a, witnessRow{tuple(s.outer, a), tuple(s.inner, b)}); err != nil {
				return err
			}
		}
		out.WriteString("\n  ]")
	}
	if r.Count != nil {
		out.WriteString(",\n  \"satisfying\": [")
		for i, a := range r.satisfying[:r.shown] {
			if err := appendReportRow(out, i, tuple(s.outer, a)); err != nil {
				return err
			}
		}
		out.WriteByte(']')
	}
	out.WriteString("\n}\n")
	return out.Flush()
}

func appendJSON(out *bufio.Writer, prefix string, value any) error {
	raw, err := json.Marshal(value)
	if err != nil {
		return err
	}
	if _, err := out.WriteString(prefix); err != nil {
		return err
	}
	_, err = out.Write(raw)
	return err
}

func appendReportRow(out *bufio.Writer, i int, row any) error {
	prefix := "\n    "
	if i > 0 {
		prefix = "," + prefix
	}
	return appendJSON(out, prefix, row)
}

func writeMarkdown(w io.Writer, s *spec, r *result) error {
	out := bufio.NewWriter(w)
	fmt.Fprintf(out, "# %s\n\n**%s** (%d decisions)\n", r.Mode, r.Status, r.Decisions)
	if r.Error != "" {
		fmt.Fprintf(out, "\n%s\n", r.Error)
	}
	if r.Count != nil {
		fmt.Fprintf(out, "\nCount **%d** (%d tuples shown)\n", *r.Count, r.shown)
	}
	if r.ExpectedCount != nil {
		fmt.Fprintf(out, "\nExpected **%d**\n", *r.ExpectedCount)
	}
	// The JSON representation also preserves exact integers and Boolean type in
	// the Markdown report, including for tuples with no coordinates.
	row := func(v any) {
		raw, _ := json.Marshal(v)
		fmt.Fprintf(out, "\n- `%s`", raw)
	}
	if r.Status == "counterexample" {
		row(tuple(s.outer, r.counterexample))
	}
	for a, b := range r.witnesses {
		row(witnessRow{tuple(s.outer, a), tuple(s.inner, b)})
	}
	for _, a := range r.satisfying[:r.shown] {
		row(tuple(s.outer, a))
	}
	for _, block := range r.Blocks {
		row(block)
	}
	for _, choice := range r.RowChoices {
		row(choice)
	}
	out.WriteByte('\n')
	return out.Flush()
}
