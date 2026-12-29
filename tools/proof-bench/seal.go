package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

type task struct {
	ID        string   `json:"task_id"`
	Statement string   `json:"statement,omitempty"`
	Hash      string   `json:"statement_sha256"`
	Family    string   `json:"family"`
	Prefix    string   `json:"module_prefix"`
	Decl      string   `json:"decl,omitempty"`
	Stratum   string   `json:"stratum,omitempty"`
	Toolchain string   `json:"toolchain,omitempty"`
	Forbidden []string `json:"forbidden_constants,omitempty"`
}

type manifest struct {
	Tasks        []task        `json:"tasks"`
	Canary       []string      `json:"canary,omitempty"`
	SealMetadata *sealMetadata `json:"seal_metadata,omitempty"`
	Pin          string        `json:"sha256,omitempty"`
}

type prefixCount struct {
	Prefix string `json:"prefix"`
	Count  int    `json:"count"`
}

type sealMetadata struct {
	Allow    []string      `json:"allow_import_prefixes"`
	Excluded int           `json:"excluded_disallowed_import"`
	Top      []prefixCount `json:"top_excluded_prefixes"`
}

func (s *sealMetadata) addPrefixes(value string) error {
	if value == "" {
		return nil
	}
	for _, p := range strings.Split(value, ",") {
		p = strings.TrimSpace(p)
		if p == "" {
			return errors.New("empty import prefix")
		}
		if !slices.Contains(s.Allow, p) {
			s.Allow = append(s.Allow, p)
		}
	}
	return nil
}

func (s sealMetadata) disallowed(statement string) map[string]bool {
	roots := map[string]bool{}
imports:
	for _, m := range imported.FindAllStringSubmatch(importCode(strip(statement)), -1) {
		for _, p := range s.Allow {
			if m[1] == p || strings.HasPrefix(m[1], p+".") {
				continue imports
			}
		}
		root, _, _ := strings.Cut(m[1], ".")
		roots[root] = true
	}
	return roots
}

func beforePrefix(a, b prefixCount) bool {
	if a.Count != b.Count {
		return a.Count > b.Count
	}
	return a.Prefix < b.Prefix
}

func (s *sealMetadata) filter(ts []task) []task {
	counts := map[string]int{}
	kept := ts[:0]
	for _, t := range ts {
		roots := s.disallowed(t.Statement)
		if len(roots) == 0 {
			kept = append(kept, t)
			continue
		}
		s.Excluded++
		for root := range roots {
			counts[root]++
		}
	}
	s.Top = make([]prefixCount, 0, len(counts))
	for p, n := range counts {
		s.Top = append(s.Top, prefixCount{p, n})
	}
	sort.Slice(s.Top, func(i, j int) bool { return beforePrefix(s.Top[i], s.Top[j]) })
	return kept
}

func (s sealMetadata) valid() bool {
	var canonical sealMetadata
	if len(s.Allow) == 0 || canonical.addPrefixes(strings.Join(s.Allow, ",")) != nil || !slices.Equal(s.Allow, canonical.Allow) ||
		s.Excluded < 0 || s.Top == nil || (s.Excluded == 0) != (len(s.Top) == 0) {
		return false
	}
	seen := map[string]bool{}
	remaining := s.Excluded
	for i, p := range s.Top {
		if first(p.Prefix) == "" || seen[p.Prefix] || p.Count <= 0 || p.Count > s.Excluded || i > 0 && !beforePrefix(s.Top[i-1], p) {
			return false
		}
		seen[p.Prefix] = true
		remaining -= min(remaining, p.Count)
	}
	return remaining == 0
}

func (m manifest) hash() string { m.Pin = ""; b, _ := json.Marshal(m); return digest(string(b)) }

func strip(s string) string {
	return leanlex.BlankComments(s, leanlex.BlankOptions{MultilineStrings: true, FullCharLiterals: true})
}

// Split off the optional proof introducer without flattening Lean layout.
func splitHeader(s string) (string, bool) {
	s = strings.TrimSpace(strip(s))
	if before, ok := strings.CutSuffix(s, "by"); ok {
		if header, ok := strings.CutSuffix(strings.TrimSpace(before), ":="); ok {
			return strings.TrimSpace(header), true
		}
	}
	return strings.TrimSpace(strings.TrimSuffix(s, ":=")), false
}

func normalized(s string) string {
	header, _ := splitHeader(s)
	return strings.Join(strings.Fields(header), " ")
}

// Keep the preamble and skip assignments inside binders and literals.
func sftHeader(code string) string {
	depth, start := 0, -1
	for _, tok := range leanlex.Lex(code) {
		switch code[tok.Start:tok.End] {
		case "theorem", "lemma":
			if depth == 0 {
				start = tok.Start
			}
		case "(", "[", "{", "⟨", "⦃":
			depth++
		case ")", "]", "}", "⟩", "⦄":
			depth--
		case ":":
			if start >= 0 && depth == 0 && strings.HasPrefix(code[tok.Start:], ":=") {
				if declaration.MatchString(strip(code[start:tok.Start])) {
					return strings.TrimSpace(code[:tok.Start])
				}
				return ""
			}
		}
	}
	return ""
}

var (
	hexHash     = regexp.MustCompile("^[0-9a-f]{64}$")
	declaration = regexp.MustCompile(`\b(?:theorem|lemma)\s+([^\s(:{]+)`)
	namespace   = regexp.MustCompile(`(?m)^\s*namespace\s+(\S+)`)
	imported    = regexp.MustCompile(`(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?((?:«[^»]*»|[^\s«])+)`)
	variant     = regexp.MustCompile(`[_-](?:v|part|variant)?[0-9]+$`)
)

// strip preserves literals for statement hashes. Mask them only for imports.
func importCode(code string) string {
	tokens := leanlex.Lex(code)
	for i, t := range tokens {
		switch t.Kind {
		case leanlex.TokenString, leanlex.TokenRawString, leanlex.TokenInterpString:
			tokens[i].Kind = leanlex.TokenBlockComment
		}
	}
	return leanlex.BlankCommentsFromTokens(code, tokens)
}

func projectImport(code string) string {
	for _, m := range imported.FindAllStringSubmatch(importCode(code), -1) {
		root, _, _ := strings.Cut(m[1], ".")
		switch root {
		case "Mathlib", "Init", "Std", "Batteries", "Lean":
			continue
		}
		return m[1]
	}
	return ""
}

func match(r *regexp.Regexp, s string) string {
	if m := r.FindStringSubmatch(s); m != nil {
		return m[1]
	}
	return ""
}

func first(values ...string) string {
	for _, s := range values {
		if strings.TrimSpace(s) != "" {
			return strings.TrimSpace(s)
		}
	}
	return ""
}

func module(s string) string {
	s = strings.ReplaceAll(strings.TrimSuffix(s, ".lean"), "/", ".")
	if i := strings.LastIndexAny(s, ".:"); i > 0 {
		return s[:i]
	}
	return s
}

type row struct {
	task
	Problem  string `json:"problem_id"`
	Goal     string `json:"goal_statement"`
	Lean     string `json:"statement_lean"`
	Failed   string `json:"failed_code"`
	Repaired string `json:"repaired_code"`
	Module   string `json:"module"`
	Path     string `json:"path"`
	Tier     string `json:"tier"`
	Target   string `json:"target_decl"`
}

const statementHashRule = "expected SHA-256 of the canonicalized Lean statement (comments stripped, trailing ':=' / ':= by' removed, whitespace collapsed to single spaces)"

var errStatementHashFormat = errors.New("statement_sha256 must be 64 lowercase hex characters, " + statementHashRule)

func statementHashMismatch(got, expected string) error {
	return fmt.Errorf("statement_sha256 mismatch (got %s, expected %s), %s", got, expected, statementHashRule)
}

func (r row) canonical() (task, error) {
	t := r.task
	t.ID = first(t.ID, r.Problem)
	t.Statement = first(t.Statement, r.Goal, r.Lean)
	if t.ID == "" || r.Problem != "" && t.ID != r.Problem {
		return task{}, errors.New("missing or ambiguous task ID or statement")
	}
	if t.Hash != "" && !hexHash.MatchString(t.Hash) {
		return task{}, errStatementHashFormat
	}
	if t.Statement == "" && t.Hash != "" && first(t.Family) != "" && first(t.Prefix) != "" {
		t.Family, t.Prefix = first(t.Family), first(t.Prefix)
		return t, nil
	}
	if t.Statement == "" {
		t.Statement = sftHeader(r.Failed)
		if t.Statement == "" {
			t.Statement = sftHeader(r.Repaired)
		}
	}
	norm := normalized(t.Statement)
	if norm == "" || first(r.Goal) != "" && normalized(r.Goal) != norm || first(r.Lean) != "" && normalized(r.Lean) != norm {
		return task{}, errors.New("missing or ambiguous statement")
	}
	h := digest(norm)
	if t.Hash != "" && t.Hash != h {
		return task{}, statementHashMismatch(t.Hash, h)
	}
	t.Hash = h
	code := strip(t.Statement + "\n" + r.Failed + "\n" + r.Repaired)
	t.Decl = first(t.Decl, r.Target, match(declaration, code))
	t.Family = first(t.Family, variant.ReplaceAllString(first(t.Decl, t.ID), ""), t.ID)
	qualified := ""
	if strings.Contains(t.Decl, ".") {
		qualified = module(t.Decl)
	}
	t.Prefix = first(t.Prefix, r.Module, module(r.Path), match(namespace, code), qualified, projectImport(code), module(t.ID))
	t.Stratum = first(t.Stratum, r.Tier, "default")
	t.Toolchain = first(t.Toolchain, "unspecified")
	return t, nil
}

func loadManifest(path string) (manifest, error) {
	b, err := read(path)
	if err != nil {
		return manifest{}, err
	}
	return pinned(b)
}

func pinned(b []byte) (manifest, error) {
	var m manifest
	if err := decode(b, &m); err != nil {
		return m, err
	}
	if len(m.Tasks) == 0 || len(m.Canary) == 0 || m.Pin != m.hash() {
		return m, errors.New("manifest empty or SHA-256 mismatch")
	}
	ids := map[string]bool{}
	if m.SealMetadata != nil && !m.SealMetadata.valid() {
		return m, errors.New("invalid seal metadata")
	}
	for _, t := range m.Tasks {
		if m.SealMetadata != nil && len(m.SealMetadata.disallowed(t.Statement)) > 0 {
			return m, errors.New("disallowed manifest import")
		}
		if !hexHash.MatchString(t.Hash) {
			return m, errStatementHashFormat
		}
		if first(t.ID) == "" || first(t.Prefix) == "" || first(t.Family) == "" || ids[t.ID] {
			return m, errors.New("invalid manifest task")
		}
		norm := normalized(t.Statement)
		if norm == "" {
			return m, errors.New("invalid statement")
		}
		if h := digest(norm); h != t.Hash {
			return m, statementHashMismatch(t.Hash, h)
		}
		ids[t.ID] = true
	}
	for _, id := range m.Canary {
		if !ids[id] {
			return m, errors.New("invalid canary")
		}
		delete(ids, id)
	}
	if hits := compare(m.Tasks, nil); len(hits) > 0 {
		return m, fmt.Errorf("duplicate manifest axis: %v", hits[0])
	}
	return m, nil
}

func source(b []byte) ([]task, error) {
	b = bytes.TrimSpace(b)
	var rows []row
	opts := strictjson.Options{MaxBytes: limit}
	switch {
	case len(b) == 0:
		return nil, errors.New("empty input")
	case b[0] == '[':
		if err := strictjson.DecodeBytes(b, &rows, opts); err != nil {
			return nil, err
		}
	default:
		single := json.Valid(b)
		if single {
			var obj map[string]json.RawMessage
			if err := json.Unmarshal(b, &obj); err != nil {
				return nil, err
			}
			if obj["tasks"] != nil {
				m, err := pinned(b)
				return m.Tasks, err
			}
		}
		lines := [][]byte{b}
		if !single {
			lines = bytes.Split(b, []byte("\n"))
		}
		for i, line := range lines {
			if len(bytes.TrimSpace(line)) == 0 {
				continue
			}
			var r row
			if err := strictjson.DecodeBytes(line, &r, opts); err != nil {
				return nil, fmt.Errorf("line %d: %w", i+1, err)
			}
			rows = append(rows, r)
		}
	}
	if len(rows) == 0 {
		return nil, errors.New("empty source")
	}
	var out []task
	for i, r := range rows {
		t, err := r.canonical()
		if err != nil {
			return nil, fmt.Errorf("row %d: %w", i+1, err)
		}
		out = append(out, t)
	}
	return out, nil
}

func collect(paths []string) ([]task, error) {
	if len(paths) == 0 {
		return nil, errors.New("missing input files")
	}
	var all []task
	for _, path := range paths {
		b, err := read(path)
		if err != nil {
			return nil, err
		}
		ts, err := source(b)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", path, err)
		}
		all = append(all, ts...)
	}
	return all, nil
}

func (t task) axes() []string {
	axes := []string{t.ID, t.Hash, t.Family, t.Prefix}
	if strings.TrimSpace(t.Prefix) == "" {
		return axes[:3]
	}
	return axes
}

type hit struct {
	Axis   string `json:"axis"`
	Target string `json:"target"`
	Other  string `json:"other"`
}

func compare(ts, excluded []task) []hit {
	index := [4]map[string]string{{}, {}, {}, {}}
	add := func(t task) {
		for i, v := range t.axes() {
			index[i][v] = t.ID
		}
	}
	for _, t := range excluded {
		add(t)
	}
	hits := []hit{}
	for _, t := range ts {
		for i, v := range t.axes() {
			if id := index[i][v]; id != "" {
				hits = append(hits, hit{[]string{"task_id", "statement_sha256", "family", "module_prefix"}[i], t.ID, id})
			}
		}
		if excluded == nil {
			add(t)
		}
	}
	return hits
}

// Round-robin over sorted strata, in stable task order within each.
func sample(ts []task, n int) []string {
	groups := map[string][]string{}
	var keys, ids []string
	for _, t := range ts {
		if groups[t.Stratum] == nil {
			keys = append(keys, t.Stratum)
		}
		groups[t.Stratum] = append(groups[t.Stratum], t.ID)
	}
	sort.Strings(keys)
	for i := 0; len(ids) < n; i++ {
		for _, k := range keys {
			if i < len(groups[k]) && len(ids) < n {
				ids = append(ids, groups[k][i])
			}
		}
	}
	return ids
}

func audit(f *flag.FlagSet, args []string) error {
	sealing := f.Name() == "seal"
	ex := paths(f, "exclude-jsonl")
	var in *[]string
	var path, out, block string
	var small, machine bool
	var n, k int
	var metadata sealMetadata
	if sealing {
		f.Func("allow-import-prefixes", "comma-separated allowed Lean module prefixes", metadata.addPrefixes)
		in = paths(f, "candidates")
		f.StringVar(&out, "out-manifest", "", "sealed JSON")
		f.StringVar(&block, "out-blocklist", "", "hash-only JSON")
		f.BoolVar(&small, "allow-small", false, "allow small fixtures")
		f.IntVar(&n, "size", 350, "task count")
		f.IntVar(&k, "canary-size", 24, "canary count")
	} else {
		in = paths(f, "targets")
		f.StringVar(&path, "manifest", "", "sealed JSON")
		f.BoolVar(&machine, "json", false, "JSON report")
	}
	if err := parse(f, args); err != nil {
		return err
	}
	var ts []task
	var err error
	if path != "" {
		if len(*in) > 0 {
			return errors.New("choose manifest or targets")
		}
		m, e := loadManifest(path)
		if e != nil {
			return e
		}
		ts = m.Tasks
	} else {
		ts, err = collect(*in)
		if err != nil {
			return err
		}
	}
	if len(metadata.Allow) > 0 {
		ts = metadata.filter(ts)
		top, _ := json.Marshal(metadata.Top)
		fmt.Fprintf(os.Stderr, "excluded_disallowed_import=%d top_excluded_prefixes=%s\n", metadata.Excluded, top)
	}
	negatives, err := collect(*ex)
	if err != nil {
		return err
	}
	sort.Slice(ts, func(i, j int) bool { return ts[i].ID < ts[j].ID })
	intra := compare(ts, nil)
	blocked := compare(ts, negatives)
	hits := append(intra, blocked...)
	if machine {
		if err := emit(map[string]any{
			"blocklist_overlap":    len(blocked),
			"intra_target_overlap": len(intra),
			"overlap":              len(hits),
			"matches":              hits,
		}); err != nil {
			return err
		}
	} else {
		for _, h := range hits {
			fmt.Fprintf(os.Stderr, "%s: %q matches %q\n", h.Axis, h.Target, h.Other)
		}
	}
	if len(blocked) > 0 || (sealing && len(intra) > 0) {
		return overlap
	}
	if !sealing {
		if !machine {
			if len(intra) > 0 {
				fmt.Printf("blocklist_overlap=0 intra_target_overlap=%d\n", len(intra))
			} else {
				fmt.Println("overlap=0")
			}
		}
		return nil
	}
	set := map[string]bool{}
	f.Visit(func(fl *flag.Flag) { set[fl.Name] = true })
	if small && !set["size"] {
		n = min(n, len(ts))
	}
	if small && !set["canary-size"] {
		k = min(k, n)
	}
	if out == "" || n < 1 || n > 400 || (!small && n < 300) || n > len(ts) || k < 1 || k > n {
		return errors.New("require -out-manifest, sufficient tasks and valid size/canary-size")
	}
	for _, p := range append(*in, *ex...) {
		for _, q := range []string{out, block} {
			if q != "" {
				if err := safefile.RejectAlias(p, q); err != nil {
					return err
				}
			}
		}
	}
	for _, t := range ts {
		if t.Statement == "" {
			return errors.New("blocklist cannot supply tasks")
		}
	}
	m := manifest{Tasks: ts[:n], Canary: sample(ts[:n], k)}
	if len(metadata.Allow) > 0 {
		m.SealMetadata = &metadata
	}
	m.Pin = m.hash()
	if block != "" {
		a, err := outputName(out)
		if err != nil {
			return err
		}
		b, err := outputName(block)
		if err != nil {
			return err
		}
		if a == b {
			return errors.New("outputs alias")
		}
		var list []map[string]string
		for _, t := range m.Tasks {
			list = append(list, map[string]string{"problem_id": t.ID, "statement_sha256": t.Hash, "family": t.Family, "module_prefix": t.Prefix})
		}
		if err := safefile.WriteJSONAtomic(block, list); err != nil {
			return err
		}
	}
	return safefile.WriteJSONAtomic(out, m)
}

func outputName(path string) (string, error) {
	dir, name := filepath.Split(path)
	if dir == "" {
		dir = "."
	}
	real, err := filepath.EvalSymlinks(dir)
	if err != nil {
		return "", err
	}
	return filepath.Abs(filepath.Join(real, name))
}
