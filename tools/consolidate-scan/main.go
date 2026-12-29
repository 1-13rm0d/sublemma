package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

// CatalogEntry is one normalized declaration record in the exported JSONL catalog.
type CatalogEntry struct {
	SchemaVersion  int      `json:"schema_version"`
	DeclName       string   `json:"decl_name"`
	DeclKind       string   `json:"decl_kind"`
	Visibility     string   `json:"visibility"`
	Module         string   `json:"module"`
	Origin         string   `json:"origin"`
	TypeSignature  string   `json:"type_signature"`
	ConstantsUsed  []string `json:"constants_used"`
	Imports        []string `json:"imports"`
	LineCount      int      `json:"line_count"`
	StartLine      int      `json:"start_line"`
	EndLine        int      `json:"end_line"`
	LeanToolchain  string   `json:"lean_toolchain"`
	Axioms         []string `json:"axioms"`
	AxiomsVerified bool     `json:"axioms_verified"`
	HasSorry       bool     `json:"has_sorry"`
	SourcePath     string   `json:"source_path"`
	SourceSHA256   string   `json:"source_sha256"`
	Docstring      string   `json:"docstring,omitempty"`
	ProblemID      string   `json:"problem_id,omitempty"`
	ArtifactKind   string   `json:"artifact_kind,omitempty"`
}

// Decode exact field names once each. encoding/json otherwise accepts case
// variants, duplicate keys and null values for non-nullable scalars.
func decode(line []byte) (CatalogEntry, error) {
	var e CatalogEntry
	if !utf8.Valid(line) {
		return e, errors.New("invalid UTF-8")
	}
	d := json.NewDecoder(bytes.NewReader(line))
	if t, err := d.Token(); err != nil || t != json.Delim('{') {
		return e, errors.New("expected JSON object")
	}
	fields := map[string]any{}
	v := reflect.ValueOf(&e).Elem()
	for i := 0; i < v.NumField(); i++ {
		name, _, _ := strings.Cut(v.Type().Field(i).Tag.Get("json"), ",")
		fields[name] = v.Field(i).Addr().Interface()
	}
	for d.More() {
		k, err := d.Token()
		if err != nil {
			return e, err
		}
		key := k.(string)
		target, ok := fields[key]
		if !ok {
			return e, errors.New("unknown or duplicate field")
		}
		delete(fields, key)
		var raw json.RawMessage
		if err := d.Decode(&raw); err != nil {
			return e, err
		}
		if string(raw) == "null" {
			return e, fmt.Errorf("null %s", key)
		}
		if list, ok := target.(*[]string); ok {
			var values []*string
			if err := json.Unmarshal(raw, &values); err != nil {
				return e, err
			}
			for _, s := range values {
				if s == nil {
					return e, errors.New("null array item")
				}
				*list = append(*list, *s)
			}
		} else if err := json.Unmarshal(raw, target); err != nil {
			return e, err
		}
	}
	if _, err := d.Token(); err != nil || len(bytes.Trim(line[d.InputOffset():], " \t\n\r")) != 0 {
		return e, errors.New("invalid object ending")
	}
	if e.SchemaVersion != 1 || strings.TrimSpace(e.DeclName) == "" || e.LineCount < 0 || e.StartLine < 0 || e.EndLine < 0 {
		return e, errors.New("invalid version, name or line metadata")
	}
	switch e.Origin {
	case "sublemma_lemma", "sublemma_proof", "mathstore_own":
	default:
		return e, errors.New("invalid origin")
	}
	return e, nil
}

const (
	maxInput = 256 << 20
	maxLine  = 32 << 20
	maxRows  = 500000
)

func readCatalog(r io.Reader, limit int64, lineLimit, rowLimit int, opts ScanOptions) ([]candidate, int, os.FileMode, error) {
	lr := &io.LimitedReader{R: r, N: limit + 1}
	s := bufio.NewScanner(lr)
	s.Buffer(make([]byte, 64<<10), lineLimit+2)
	var rows []candidate
	n := 0
	mode := os.FileMode(0644)
	for s.Scan() {
		n++
		if lr.N == 0 || n > rowLimit || len(s.Bytes()) > lineLimit {
			return nil, 0, 0, errors.New("catalog exceeds bounds")
		}
		e, err := decode(s.Bytes())
		if err != nil {
			return nil, 0, 0, fmt.Errorf("row %d: %w", n, err)
		}
		if e.Origin == "mathstore_own" {
			mode = 0600
		}
		if eligible(e, opts.ExcludeNames) {
			rows = append(rows, prepare(e))
		}
	}
	return rows, n, mode, s.Err()
}

// Inspect the original spelling, including components preceding "..".
func checkParents(path string) error {
	for i, c := range path {
		if i == 0 || c != filepath.Separator {
			continue
		}
		info, err := os.Lstat(path[:i])
		if err != nil {
			return err
		}
		if !info.IsDir() {
			return errors.New("non-directory or symlink in path")
		}
	}
	return nil
}

func parseExcludeNames(csv string) (map[string]bool, error) {
	names := make(map[string]bool)
	if csv == "" {
		return names, nil
	}
	for _, token := range strings.Split(csv, ",") {
		name := strings.TrimSpace(token)
		if name == "" || strings.ContainsRune(name, '.') || strings.IndexFunc(name, unicode.IsSpace) >= 0 {
			return nil, fmt.Errorf("--exclude-name: expected a nonempty short name without dots or whitespace, got %q", token)
		}
		names[name] = true
	}
	return names, nil
}

func run(args []string, in io.Reader, out, diag io.Writer) error {
	fs := flag.NewFlagSet("consolidate-scan", flag.ContinueOnError)
	fs.SetOutput(diag)
	input := fs.String("in", "-", "catalog JSONL file or - for stdin")
	md := fs.String("out-md", "", "Markdown output path")
	js := fs.String("out-json", "", "JSON output path")
	format := fs.String("format", "markdown", "stdout format (markdown or json)")
	force := fs.Bool("force", false, "replace regular output files")
	top := fs.Int("top", 10, "limit per section")
	cfg := defaultMDL
	fs.Int64Var(&cfg.CHdr, "c-hdr", cfg.CHdr, "fixed header/import cost in lines")
	fs.Int64Var(&cfg.CCall, "c-call", cfg.CCall, "replacement cost per member in lines")
	fs.Int64Var(&cfg.MinGain, "min-mdl-gain", cfg.MinGain, "minimum net savings in lines")
	gamma := fs.Int64("gamma", cfg.MinGain, "alias for -min-mdl-gain")
	threshold := fs.Float64("min-sim", .45, "minimum similarity (0,1]")
	scan := fs.String("scan-mode", string(scanModeAuto), "candidate search (auto, lsh or exact)")
	summary := fs.Bool("summary", false, "write JSON counts to stderr")
	var scanOpts ScanOptions
	fs.Func("exclude-name", "comma-separated short names to exclude (default main,solution, empty disables)", func(csv string) error {
		names, err := parseExcludeNames(csv)
		scanOpts.ExcludeNames = names
		return err
	})
	if err := fs.Parse(args); err != nil {
		return err
	}
	switch scanMode(*scan) {
	case scanModeAuto, scanModeExact, scanModeLSH:
	default:
		return fmt.Errorf("invalid --scan-mode %q (expected auto, lsh or exact)", *scan)
	}
	emptyOutput := false
	var gainSet, gammaSet bool
	fs.Visit(func(f *flag.Flag) {
		switch f.Name {
		case "min-mdl-gain":
			gainSet = true
		case "gamma":
			gammaSet = true
		}
		if (f.Name == "out-md" || f.Name == "out-json") && f.Value.String() == "" {
			emptyOutput = true
		}
	})
	if emptyOutput {
		return errors.New("empty output path")
	}
	if gammaSet {
		if gainSet && cfg.MinGain != *gamma {
			return errors.New("conflicting -min-mdl-gain and -gamma")
		}
		cfg.MinGain = *gamma
	}
	if err := cfg.validate(); err != nil {
		return err
	}
	if fs.NArg() != 0 || *top < 1 || !(*threshold > 0 && *threshold <= 1) || (*format != "markdown" && *format != "json") {
		return errors.New("invalid arguments, top, min-sim or format")
	}
	opts := safefile.PublishOptions{Force: *force}
	if *input != "-" {
		if err := checkParents(*input); err != nil {
			return err
		}
		data, _, info, err := safefile.ReadSpec(*input, in, maxInput)
		if err != nil {
			return err
		}
		in = bytes.NewReader(data)
		opts.NoAliasPaths = []string{*input}
		opts.NoAliasInfos = []os.FileInfo{info}
	} else if f, ok := in.(*os.File); ok {
		info, err := f.Stat()
		if err != nil {
			return err
		}
		opts.NoAliasInfos = []os.FileInfo{info}
	}
	rows, n, mode, err := readCatalog(in, maxInput, maxLine, maxRows, scanOpts)
	if err != nil {
		return err
	}
	report, _, err := rankWithStats(rows, n, *top, *threshold, scanMode(*scan), cfg)
	if err != nil {
		return err
	}
	type output struct {
		path, format string
		mode         os.FileMode
	}
	var files []output
	seen := map[string]bool{}
	for _, f := range []output{{*md, "markdown", mode}, {*js, "json", mode}} {
		if f.path == "" {
			continue
		}
		abs, err := filepath.Abs(f.path)
		if err != nil {
			return err
		}
		if seen[abs] || strings.Contains("/"+f.path+"/", "/../") {
			return errors.New("aliased or unsafe output path")
		}
		seen[abs] = true
		if err := checkParents(f.path); err != nil {
			return err
		}
		if *input != "-" {
			if err := safefile.RejectAlias(*input, f.path); err != nil {
				return err
			}
		}
		if fi, err := os.Lstat(f.path); err == nil {
			if !*force || !fi.Mode().IsRegular() {
				return errors.New("output exists or is not regular")
			}
			if len(files) > 0 {
				if err := safefile.RejectAlias(f.path, files[0].path); err != nil {
					return err
				}
			}
			f.mode &= fi.Mode().Perm()
			if f.mode == 0 {
				return errors.New("empty permission intersection")
			}
		} else if !os.IsNotExist(err) {
			return err
		}
		files = append(files, f)
	}
	if len(files) == 0 {
		if err := render(out, *format, report); err != nil {
			return err
		}
	}
	for _, f := range files {
		var buf bytes.Buffer
		if err := render(&buf, f.format, report); err != nil {
			return err
		}
		opts.Mode = f.mode
		if err := safefile.PublishAtomic(f.path, buf.Bytes(), opts); err != nil {
			return err
		}
	}
	if *summary {
		return json.NewEncoder(diag).Encode(report.Counts)
	}
	return nil
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr); err != nil && !errors.Is(err, flag.ErrHelp) {
		fmt.Fprintln(os.Stderr, "consolidate-scan:", err)
		os.Exit(1)
	}
}
