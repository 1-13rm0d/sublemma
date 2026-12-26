package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const (
	// CatalogSchemaVersion is emitted in every JSONL record.
	CatalogSchemaVersion = 1

	OriginSublemmaLemma = "sublemma_lemma"
	OriginSublemmaProof = "sublemma_proof"
	OriginMathstoreOwn  = "mathstore_own"

	maxLeanFileBytes = 16 << 20 // 16 MiB fail-closed read bound per .lean file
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

// ExportOptions configures a read-only catalog export run.
type ExportOptions struct {
	RepoRoot      string
	LemmasDir     string
	ProofsDir     string
	IncludeProofs bool
	MathstoreDB   string
	OutPath       string
	PythonBin     string
	AllowLiveDB   bool
}

// ExportSummary summarizes a completed catalog export.
type ExportSummary struct {
	TotalEntries  int            `json:"total_entries"`
	FilesScanned  int            `json:"files_scanned"`
	MathstoreRows int            `json:"mathstore_rows"`
	ByOrigin      map[string]int `json:"by_origin"`
	ByDeclKind    map[string]int `json:"by_decl_kind"`
	SchemaVersion int            `json:"schema_version"`
}

// SortEntries puts catalog entries into a canonical deterministic order so
// repeated exports diff cleanly.
func SortEntries(entries []CatalogEntry) {
	sort.Slice(entries, func(i, j int) bool {
		a, b := entries[i], entries[j]
		if a.Origin != b.Origin {
			return a.Origin < b.Origin
		}
		if a.Module != b.Module {
			return a.Module < b.Module
		}
		if a.SourcePath != b.SourcePath {
			return a.SourcePath < b.SourcePath
		}
		if a.StartLine != b.StartLine {
			return a.StartLine < b.StartLine
		}
		if a.DeclName != b.DeclName {
			return a.DeclName < b.DeclName
		}
		if a.DeclKind != b.DeclKind {
			return a.DeclKind < b.DeclKind
		}
		return a.SourceSHA256 < b.SourceSHA256
	})
}

// NormalizeEntry guarantees non-nil slices and sorted unique lists before serialization.
func NormalizeEntry(e *CatalogEntry) {
	e.SchemaVersion = CatalogSchemaVersion
	if e.ConstantsUsed == nil {
		e.ConstantsUsed = []string{}
	} else {
		e.ConstantsUsed = uniqueSorted(e.ConstantsUsed)
	}
	if e.Imports == nil {
		e.Imports = []string{}
	} else {
		e.Imports = uniqueSorted(e.Imports)
	}
	if e.Axioms == nil {
		e.Axioms = []string{}
	} else {
		e.Axioms = uniqueSorted(e.Axioms)
	}
	if e.Visibility == "" {
		e.Visibility = "public"
	}
}

// EncodeJSONL writes sorted entries as compact, newline-delimited JSON.
func EncodeJSONL(w io.Writer, entries []CatalogEntry) error {
	for i := range entries {
		e := entries[i]
		NormalizeEntry(&e)
		raw, err := json.Marshal(e)
		if err != nil {
			return fmt.Errorf("marshal entry %q (%s): %w", e.DeclName, e.SourcePath, err)
		}
		if _, err := w.Write(raw); err != nil {
			return err
		}
		if _, err := w.Write([]byte("\n")); err != nil {
			return err
		}
	}
	return nil
}

// ExportCatalog collects normalized entries from all configured read-only sources.
func ExportCatalog(opts ExportOptions) ([]CatalogEntry, ExportSummary, error) {
	summary := ExportSummary{
		ByOrigin:      make(map[string]int),
		ByDeclKind:    make(map[string]int),
		SchemaVersion: CatalogSchemaVersion,
	}

	if !opts.IncludeProofs {
		opts.ProofsDir = ""
	}
	if opts.OutPath == "-" {
		opts.OutPath = ""
	}
	for _, path := range []string{opts.RepoRoot, opts.LemmasDir, opts.ProofsDir, opts.MathstoreDB, opts.OutPath} {
		if path != "" {
			if err := checkComponents(path); err != nil {
				return nil, summary, err
			}
		}
	}
	var rootToolchain string
	if strings.TrimSpace(opts.RepoRoot) != "" {
		for _, source := range []struct {
			name string
			dir  *string
		}{{"lemmas", &opts.LemmasDir}, {"proofs", &opts.ProofsDir}} {
			if *source.dir != "" || source.name == "proofs" && !opts.IncludeProofs {
				continue
			}
			path := filepath.Join(opts.RepoRoot, source.name)
			if _, err := os.Lstat(path); err == nil {
				*source.dir = path
			} else if !errors.Is(err, os.ErrNotExist) {
				return nil, summary, err
			}
		}
		var err error
		rootToolchain, err = readToolchainFile(filepath.Join(opts.RepoRoot, "lean-toolchain"), opts.OutPath)
		if err != nil {
			return nil, summary, err
		}
	}
	if strings.TrimSpace(opts.LemmasDir) == "" && strings.TrimSpace(opts.ProofsDir) == "" && strings.TrimSpace(opts.MathstoreDB) == "" {
		return nil, summary, errors.New("at least one source (--lemmas-dir, --proofs-dir, or --mathstore-db) is required")
	}

	var entries []CatalogEntry
	if strings.TrimSpace(opts.LemmasDir) != "" {
		lemmasEntries, files, err := scanLeanTree(opts.RepoRoot, opts.LemmasDir, OriginSublemmaLemma, rootToolchain, opts.OutPath)
		if err != nil {
			return nil, summary, fmt.Errorf("scan lemmas dir %s: %w", opts.LemmasDir, err)
		}
		entries = append(entries, lemmasEntries...)
		summary.FilesScanned += files
	}

	if opts.IncludeProofs && strings.TrimSpace(opts.ProofsDir) != "" {
		proofEntries, files, err := scanLeanTree(opts.RepoRoot, opts.ProofsDir, OriginSublemmaProof, rootToolchain, opts.OutPath)
		if err != nil {
			return nil, summary, fmt.Errorf("scan proofs dir %s: %w", opts.ProofsDir, err)
		}
		entries = append(entries, proofEntries...)
		summary.FilesScanned += files
	}

	if strings.TrimSpace(opts.MathstoreDB) != "" {
		msEntries, msRows, err := exportMathstoreDB(opts)
		if err != nil {
			return nil, summary, fmt.Errorf("export mathstore %s: %w", opts.MathstoreDB, err)
		}
		entries = append(entries, msEntries...)
		summary.MathstoreRows = msRows
	}

	for i := range entries {
		NormalizeEntry(&entries[i])
	}
	SortEntries(entries)

	summary.TotalEntries = len(entries)
	for _, e := range entries {
		summary.ByOrigin[e.Origin]++
		summary.ByDeclKind[e.DeclKind]++
	}
	return entries, summary, nil
}

func scanLeanTree(repoRoot, dir, origin, fallbackToolchain, outPath string) ([]CatalogEntry, int, error) {
	info, err := os.Lstat(dir)
	if err != nil {
		return nil, 0, err
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return nil, 0, fmt.Errorf("refusing symlink: %s", dir)
	}
	if !info.IsDir() {
		return nil, 0, fmt.Errorf("%s is not a directory", dir)
	}

	var leanFiles []string
	err = filepath.WalkDir(dir, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		name := d.Name()
		if d.IsDir() {
			if path != dir && (name == ".lake" || name == ".git" || name == "build") {
				return filepath.SkipDir
			}
			return nil
		}
		if d.Type()&os.ModeSymlink != 0 {
			return fmt.Errorf("refusing symlink in Lean tree: %s", path)
		}
		if name == "lean-toolchain" && outPath != "" && outPath != "-" {
			return safefile.RejectAlias(path, outPath)
		}
		if strings.HasSuffix(name, ".lean") {
			leanFiles = append(leanFiles, path)
		}
		return nil
	})
	if err != nil {
		return nil, 0, err
	}
	sort.Strings(leanFiles)

	checkAlias := outPath != "" && outPath != "-"
	var entries []CatalogEntry
	for _, path := range leanFiles {
		if checkAlias {
			if err := safefile.RejectAlias(path, outPath); err != nil {
				return nil, 0, err
			}
		}
		raw, exists, err := safefile.ReadRegularBounded(path, maxLeanFileBytes, "lean source")
		if err != nil {
			return nil, 0, err
		}
		if !exists {
			return nil, 0, fmt.Errorf("lean source disappeared: %s", path)
		}
		sum := sha256.Sum256(raw)
		shaHex := hex.EncodeToString(sum[:])

		relPath := relSlash(repoRoot, path)
		modName := deriveModuleName(dir, path)
		toolchain, err := nearestToolchain(path, dir, fallbackToolchain, outPath)
		if err != nil {
			return nil, 0, err
		}

		parsed := ParseLeanSource(string(raw), ParseMeta{
			Module:         modName,
			Origin:         origin,
			LeanToolchain:  toolchain,
			SourcePath:     relPath,
			SourceSHA256:   shaHex,
			Axioms:         []string{},
			AxiomsVerified: false,
		})
		entries = append(entries, parsed...)
	}
	return entries, len(leanFiles), nil
}

func relSlash(repoRoot, path string) string {
	if strings.TrimSpace(repoRoot) != "" {
		absRoot, err1 := filepath.Abs(repoRoot)
		absPath, err2 := filepath.Abs(path)
		if err1 == nil && err2 == nil {
			if rel, err := filepath.Rel(absRoot, absPath); err == nil && !strings.HasPrefix(rel, "..") {
				return filepath.ToSlash(rel)
			}
		}
	}
	return filepath.ToSlash(filepath.Clean(path))
}

func deriveModuleName(baseDir, filePath string) string {
	rel, err := filepath.Rel(baseDir, filePath)
	if err != nil {
		rel = filepath.Base(filePath)
	}
	rel = filepath.ToSlash(rel)
	rel = strings.TrimSuffix(rel, ".lean")
	return strings.ReplaceAll(rel, "/", ".")
}

// Inspect the original spelling before Abs or Join can erase a symlink/.. pair.
func checkComponents(path string) error {
	for i := 0; i <= len(path); i++ {
		if i == 0 || i < len(path) && !os.IsPathSeparator(path[i]) {
			continue
		}
		info, err := os.Lstat(path[:i])
		if errors.Is(err, os.ErrNotExist) && i == len(path) {
			return nil
		}
		if err != nil {
			return err
		}
		if i < len(path) && !info.IsDir() && info.Mode()&os.ModeSymlink == 0 {
			return fmt.Errorf("%s is not a directory", path[:i])
		}
		if info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("refusing symlink: %s", path[:i])
		}
	}
	return nil
}

func nearestToolchain(filePath, stopDir, fallback, out string) (string, error) {
	for cur := filepath.Dir(filePath); ; cur = filepath.Dir(cur) {
		tc, err := readToolchainFile(filepath.Join(cur, "lean-toolchain"), out)
		if err != nil || tc != "" {
			return tc, err
		}
		if cur == filepath.Clean(stopDir) || cur == filepath.Dir(cur) {
			return fallback, nil
		}
	}
}

func readToolchainFile(path, out string) (string, error) {
	raw, exists, err := safefile.ReadRegularBounded(path, 4096, "lean-toolchain")
	if err != nil || !exists {
		return "", err
	}
	if out != "" && out != "-" {
		if err := safefile.RejectAlias(path, out); err != nil {
			return "", err
		}
	}
	return strings.TrimSpace(string(raw)), nil
}

func uniqueSorted(items []string) []string {
	if len(items) == 0 {
		return []string{}
	}
	seen := make(map[string]struct{}, len(items))
	out := make([]string, 0, len(items))
	for _, s := range items {
		s = strings.TrimSpace(s)
		if s == "" {
			continue
		}
		if _, ok := seen[s]; ok {
			continue
		}
		seen[s] = struct{}{}
		out = append(out, s)
	}
	sort.Strings(out)
	return out
}
