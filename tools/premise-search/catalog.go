package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"strings"
	"syscall"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const (
	catalogSchemaVersion = 1

	originSublemmaLemma = "sublemma_lemma"
	originSublemmaProof = "sublemma_proof"
	originMathstoreOwn  = "mathstore_own"
	originMathlib4      = "mathlib4"
	originTemplate      = "template"

	defaultToolchain     = "leanprover/lean4:v4.35.0-rc2"
	maxCatalogLineBytes  = 4 << 20   // 4 MiB per JSONL line
	maxTemplateFileBytes = 2 << 20   // 2 MiB per template .md file
	maxIndexFileBytes    = 768 << 20 // v2 combined Mathlib cache is about 663 MiB
)

// CatalogEntry matches tools/catalog-export/catalog.go schema_version 1.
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

var (
	validOrigins = map[string]bool{
		originSublemmaLemma: true,
		originSublemmaProof: true,
		originMathstoreOwn:  true,
		originMathlib4:      true,
	}
	semverTagRe = regexp.MustCompile(`^v[0-9]+\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9][A-Za-z0-9.-]*)?$`)
)

// normalizeToolchain canonicalizes short tags (v4.33.1, lean:v4.33.1) or full
// leanprover/lean4:<tag> strings into canonical `leanprover/lean4:<tag>` form.
func normalizeToolchain(raw string) (string, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return "", errors.New("toolchain must not be empty")
	}
	s = strings.TrimPrefix(s, "leanprover/lean4:")
	s = strings.TrimPrefix(s, "lean:")
	if !semverTagRe.MatchString(s) {
		return "", fmt.Errorf("invalid Lean toolchain %q (expected vX.Y.Z[-pre] or leanprover/lean4:vX.Y.Z[-pre])", raw)
	}
	return "leanprover/lean4:" + s, nil
}

// decodeCatalogEntry strictly decodes a single JSONL CatalogEntry line,
// rejecting invalid UTF-8, non-objects, unknown or duplicate keys, and
// unexpected schema_version.
func decodeCatalogEntry(line []byte) (CatalogEntry, error) {
	var e CatalogEntry
	if !utf8.Valid(line) {
		return e, errors.New("invalid UTF-8")
	}
	d := json.NewDecoder(bytes.NewReader(line))
	if tok, err := d.Token(); err != nil || tok != json.Delim('{') {
		return e, errors.New("expected JSON object")
	}
	fields := make(map[string]any, 21)
	v := reflect.ValueOf(&e).Elem()
	t := v.Type()
	for i := 0; i < v.NumField(); i++ {
		name, _, _ := strings.Cut(t.Field(i).Tag.Get("json"), ",")
		fields[name] = v.Field(i).Addr().Interface()
	}
	seen := make(map[string]bool, len(fields))
	for d.More() {
		rawKey, err := d.Token()
		key, ok := rawKey.(string)
		if err != nil || !ok {
			return e, errors.New("invalid JSON key")
		}
		if seen[key] {
			return e, fmt.Errorf("duplicate key %q", key)
		}
		dst, known := fields[key]
		if !known {
			return e, fmt.Errorf("unknown field %q", key)
		}
		seen[key] = true
		var rawVal json.RawMessage
		if err := d.Decode(&rawVal); err != nil {
			return e, fmt.Errorf("decode %q: %w", key, err)
		}
		if bytes.Equal(bytes.TrimSpace(rawVal), []byte("null")) {
			return e, fmt.Errorf("null value for field %q", key)
		}
		if _, isStrSlice := dst.(*[]string); isStrSlice {
			if err := decodeNonNullStringSlice(rawVal, dst.(*[]string)); err != nil {
				return e, fmt.Errorf("unmarshal %q: %w", key, err)
			}
			continue
		}
		if err := json.Unmarshal(rawVal, dst); err != nil {
			return e, fmt.Errorf("unmarshal %q: %w", key, err)
		}
	}
	if tok, err := d.Token(); err != nil || tok != json.Delim('}') {
		return e, errors.New("unterminated JSON object")
	}
	if _, err := d.Token(); err != io.EOF {
		return e, errors.New("trailing data after JSON object")
	}
	if e.SchemaVersion != catalogSchemaVersion {
		return e, fmt.Errorf("unsupported schema_version %d (want %d)", e.SchemaVersion, catalogSchemaVersion)
	}
	if strings.TrimSpace(e.DeclName) == "" {
		return e, errors.New("decl_name is required")
	}
	if !validOrigins[e.Origin] {
		return e, fmt.Errorf("unsupported origin %q", e.Origin)
	}
	if strings.TrimSpace(e.LeanToolchain) != "" {
		tc, err := normalizeToolchain(e.LeanToolchain)
		if err != nil {
			return e, err
		}
		e.LeanToolchain = tc
	}
	return e, nil
}

// decodeNonNullStringSlice decodes a JSON array of strings and rejects null elements.
func decodeNonNullStringSlice(raw []byte, dst *[]string) error {
	var elems []json.RawMessage
	if err := json.Unmarshal(raw, &elems); err != nil {
		return err
	}
	out := make([]string, len(elems))
	for i, el := range elems {
		trimmed := bytes.TrimSpace(el)
		if bytes.Equal(trimmed, []byte("null")) {
			return fmt.Errorf("null element at index %d", i)
		}
		if err := json.Unmarshal(trimmed, &out[i]); err != nil {
			return fmt.Errorf("element %d: %w", i, err)
		}
	}
	*dst = out
	return nil
}

// loadCatalogFile streams a schema_version 1 JSONL catalog file via FD-pinned
// O_NOFOLLOW|O_NONBLOCK regular-file verification, calling fn for each valid entry.
func loadCatalogFile(path string, fn func(CatalogEntry) error) error {
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return fmt.Errorf("open catalog %q: %w", path, err)
	}
	defer f.Close()
	fi, err := f.Stat()
	if err != nil {
		return fmt.Errorf("stat catalog %q: %w", path, err)
	}
	if !fi.Mode().IsRegular() {
		return fmt.Errorf("catalog %q must be a regular non-symlink file", path)
	}

	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), maxCatalogLineBytes)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := bytes.TrimSpace(sc.Bytes())
		if len(line) == 0 {
			continue
		}
		entry, err := decodeCatalogEntry(line)
		if err != nil {
			return fmt.Errorf("%s:%d: %w", path, lineNo, err)
		}
		if err := fn(entry); err != nil {
			return err
		}
	}
	if err := sc.Err(); err != nil {
		return fmt.Errorf("scan catalog %q: %w", path, err)
	}
	return nil
}

// templateEntry represents an indexed Markdown proof-shape template from templates/*.md.
type templateEntry struct {
	Name       string
	SourcePath string
	Title      string
	Body       string
}

func loadTemplatesDir(dir string) ([]templateEntry, error) {
	if strings.TrimSpace(dir) == "" {
		return nil, nil
	}
	df, err := os.OpenFile(dir, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, fmt.Errorf("open templates dir %q: %w", dir, err)
	}
	defer df.Close()
	fi, err := df.Stat()
	if err != nil {
		return nil, fmt.Errorf("stat templates dir %q: %w", dir, err)
	}
	if !fi.IsDir() {
		return nil, fmt.Errorf("templates dir %q must be a non-symlink directory", dir)
	}
	entries, err := df.ReadDir(-1)
	if err != nil {
		return nil, fmt.Errorf("read templates dir %q: %w", dir, err)
	}
	var names []string
	for _, e := range entries {
		name := e.Name()
		if strings.EqualFold(name, "README.md") || !strings.HasSuffix(strings.ToLower(name), ".md") {
			continue
		}
		names = append(names, name)
	}
	sort.Strings(names)

	out := make([]templateEntry, 0, len(names))
	for _, name := range names {
		full := filepath.Join(dir, name)
		data, ok, err := safefile.ReadRegularBounded(full, maxTemplateFileBytes, "template")
		if err != nil {
			return nil, fmt.Errorf("read template %q: %w", full, err)
		}
		if !ok {
			continue
		}
		if !utf8.Valid(data) {
			return nil, fmt.Errorf("template %q is not valid UTF-8", full)
		}
		body := strings.ReplaceAll(string(data), "\r\n", "\n")
		title := strings.TrimSuffix(name, filepath.Ext(name))
		for _, line := range strings.Split(body, "\n") {
			t := strings.TrimSpace(line)
			if strings.HasPrefix(t, "# ") {
				title = strings.TrimSpace(strings.TrimPrefix(t, "# "))
				break
			}
		}
		out = append(out, templateEntry{
			Name:       strings.TrimSuffix(name, filepath.Ext(name)),
			SourcePath: filepath.Join("templates", name),
			Title:      title,
			Body:       body,
		})
	}
	return out, nil
}
