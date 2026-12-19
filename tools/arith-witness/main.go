package main

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"syscall"
	"time"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	flags := flag.NewFlagSet("arith-witness", flag.ContinueOnError)
	flags.SetOutput(stderr)
	path := flags.String("spec", "", "problem JSON file or - for stdin")
	finiteBandPath := flags.String("finite-band", "", "finite-band OMA proof JSON spec file or - for stdin (mutually exclusive with -spec)")
	format := flags.String("format", "json", "output format: json, markdown, or lean")
	emit := flags.String("emit", "", "write a Lean certificate to this file on success")
	wrapper := flags.String("wrapper", "standalone", "Lean wrapper: standalone or oma")
	force := flags.Bool("force", false, "replace an existing regular, singly linked output")
	witness := flags.String("verify-witness", "", "verify an inline JSON assignment or witness envelope")
	limit := flags.Uint64("max-evals", math.MaxUint64, "maximum evaluated assignments")
	maxBytes := flags.Int64("max-bytes", 4194304, "maximum bytes in the spec or verification JSON")
	timeout := flags.Duration("timeout", 0, "optional positive search/verification time limit")
	require := flags.Bool("require-found", false, "exit 3 when search finishes without a witness")
	if err := flags.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	fail := func(code int, err error) int {
		fmt.Fprintln(stderr, "arith-witness:", safefile.SanitizeField(err.Error()))
		return code
	}
	set := map[string]bool{}
	flags.Visit(func(f *flag.Flag) { set[f.Name] = true })
	hasSpec := set["spec"]
	hasFB := set["finite-band"]
	if flags.NArg() != 0 || hasSpec == hasFB || (hasSpec && *path == "") || (hasFB && *finiteBandPath == "") ||
		*maxBytes < 1 || *maxBytes == math.MaxInt64 || *limit == 0 ||
		(set["timeout"] && *timeout <= 0) || (*force && *emit == "") || (set["emit"] && *emit == "") {
		return fail(2, fmt.Errorf("invalid arguments (see -help)"))
	}
	if *format != "json" && *format != "markdown" && *format != "lean" {
		return fail(2, fmt.Errorf("invalid format %q", *format))
	}
	if *wrapper != "standalone" && *wrapper != "oma" {
		return fail(2, fmt.Errorf("invalid wrapper %q", *wrapper))
	}
	if hasFB {
		switch *format {
		case "json", "markdown", "lean":
		default:
			return fail(2, fmt.Errorf("invalid format %q", *format))
		}
		for _, unsupported := range []string{"verify-witness", "wrapper", "max-evals", "timeout", "require-found"} {
			if set[unsupported] {
				return fail(2, fmt.Errorf("-%s cannot be combined with -finite-band", unsupported))
			}
		}
		raw, inputPath, input, err := readSpec(*finiteBandPath, stdin, *maxBytes)
		if err != nil {
			return fail(1, err)
		}
		if !utf8.Valid(raw) {
			return fail(2, fmt.Errorf("spec is not valid UTF-8"))
		}
		fbSpec, err := parseFiniteBandSpec(raw)
		if err != nil {
			return fail(2, err)
		}
		if *emit != "" {
			if _, err := inspectDestination(*emit, inputPath, input, *force); err != nil {
				return fail(1, err)
			}
		}
		fbRes, lean, err := solveAndEmitFiniteBand(fbSpec, raw)
		if err != nil {
			return fail(1, err)
		}
		if fbRes.Status == "proved" && *emit != "" {
			if err := writeCertificate(*emit, inputPath, input, *force, lean); err != nil {
				return fail(1, err)
			}
		}
		if err := writeFiniteBandResult(stdout, *format, lean, fbRes); err != nil {
			return fail(1, err)
		}
		if fbRes.Status != "proved" {
			return 1
		}
		return 0
	}
	raw, inputPath, input, err := readSpec(*path, stdin, *maxBytes)
	if err != nil {
		return fail(1, err)
	}
	if !utf8.Valid(raw) {
		return fail(2, fmt.Errorf("spec is not valid UTF-8"))
	}
	s, err := parseSpec(raw)
	if err != nil {
		return fail(2, err)
	}
	if *emit != "" {
		if _, err := inspectDestination(*emit, inputPath, input, *force); err != nil {
			return fail(1, err)
		}
	}
	start := time.Now()
	ctx := context.Background()
	if *timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithDeadline(ctx, start.Add(*timeout))
		defer cancel()
	}
	r := &result{
		ID: s.ID, Mode: s.Mode, SpecSHA256: fmt.Sprintf("%x", sha256.Sum256(raw)),
		SearchedIntervals: []interval{}, coverage: make([]bounds, len(s.Vars)),
	}
	b := &budget{ctx: ctx, left: s.MaxNodes}
	if set["verify-witness"] {
		if int64(len(*witness)) > *maxBytes || !utf8.ValidString(*witness) {
			r.Status = "invalid_witness"
			err = fmt.Errorf("witness JSON exceeds max-bytes or is invalid UTF-8")
		} else {
			err = verify(s, b, []byte(*witness), r)
		}
	} else {
		err = search(s, b, *limit, r)
	}
	if err == nil && ctx.Err() != nil {
		err = errBudget
		r.Witness, r.Divisors, r.values = nil, nil, nil
	}
	code := 0
	switch {
	case errors.Is(err, errBudget):
		r.Status = "budget_exceeded"
		code = 1
		if !set["verify-witness"] && *require {
			code = 3
		}
	case err != nil:
		code = 1
		if r.Status == "" {
			r.Status = "error"
		}
		r.Error = err.Error()
	case r.Status == "exhausted" && *require:
		code = 3
	}
	r.ElapsedMS = time.Since(start).Milliseconds()
	for i, box := range r.coverage {
		if box.lo != nil {
			r.SearchedIntervals = append(r.SearchedIntervals, interval{s.Vars[i].Name, box.lo.String(), box.hi.String()})
		}
	}
	var lean string
	if r.Status == "found" && (*emit != "" || *format == "lean") {
		lean = renderLean(s, r, *wrapper)
		if *emit != "" {
			if err := writeCertificate(*emit, inputPath, input, *force, lean); err != nil {
				return fail(1, err)
			}
		}
	}
	if err := writeResult(stdout, *format, lean, s, r); err != nil {
		return fail(1, err)
	}
	if r.Error != "" {
		return fail(code, errors.New(r.Error))
	}
	return code
}

func readSpec(path string, stdin io.Reader, maxBytes int64) ([]byte, string, os.FileInfo, error) {
	var info os.FileInfo
	var resolved string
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
			return nil, "", nil, fmt.Errorf("spec must be a regular file")
		}
		resolved, err = filepath.EvalSymlinks(path)
		if err != nil {
			return nil, "", nil, err
		}
		resolved, err = filepath.Abs(resolved)
		if err != nil {
			return nil, "", nil, err
		}
		stdin = f
	} else if f, ok := stdin.(*os.File); ok {
		var err error
		info, err = f.Stat()
		if err != nil {
			return nil, "", nil, err
		}
	}
	raw, err := io.ReadAll(io.LimitReader(stdin, maxBytes+1))
	if err == nil && int64(len(raw)) > maxBytes {
		err = fmt.Errorf("spec exceeds max-bytes (%d)", maxBytes)
	}
	return raw, resolved, info, err
}

func writeResult(w io.Writer, format, lean string, s *spec, r *result) error {
	if format == "json" {
		enc := json.NewEncoder(w)
		enc.SetIndent("", "  ")
		return enc.Encode(r)
	}
	if format == "lean" && lean != "" {
		_, err := io.WriteString(w, lean)
		return err
	}
	var out strings.Builder
	prefix := ""
	if format == "lean" {
		prefix = "-- "
	}
	fmt.Fprintf(&out, "%s%s — %s\n%sEvaluated %d assignments (%d predicates), visited %d, elapsed %d ms.\n",
		prefix, r.ID, r.Status, prefix, r.Evaluated, r.PredicateEvaluated, r.Visited, r.ElapsedMS)
	for _, box := range r.SearchedIntervals {
		fmt.Fprintf(&out, "%s- %s interval [%s, %s]\n", prefix, box.Name, box.Min, box.Max)
	}
	for _, v := range s.Vars {
		if value, ok := r.Witness[v.Name]; ok {
			fmt.Fprintf(&out, "- %s = %s\n", v.Name, value)
		}
	}
	dividend := make([]string, 0, len(r.Divisors))
	for value := range r.Divisors {
		dividend = append(dividend, value)
	}
	sort.Strings(dividend)
	for _, value := range dividend {
		fmt.Fprintf(&out, "- Proper divisor of %s is %s\n", value, r.Divisors[value])
	}
	if r.Error != "" {
		fmt.Fprintf(&out, "%s%s\n", prefix, safefile.SanitizeField(r.Error))
	}
	_, err := io.WriteString(w, out.String())
	return err
}
