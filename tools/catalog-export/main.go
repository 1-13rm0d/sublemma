package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("catalog-export", flag.ContinueOnError)
	fs.SetOutput(stderr)

	var (
		repoRoot      string
		lemmasDir     string
		proofsDir     string
		includeProofs bool
		mathstoreDB   string
		outPath       string
		pythonBin     string
		printSummary  bool
	)
	fs.StringVar(&repoRoot, "repo-root", ".", "Sublemma repository root (used to resolve relative paths and default lemmas/proofs directories)")
	fs.StringVar(&lemmasDir, "lemmas-dir", "", "Directory of reusable Lean lemmas (defaults to <repo-root>/lemmas if present)")
	fs.StringVar(&proofsDir, "proofs-dir", "", "Directory of standalone Lean proofs (defaults to <repo-root>/proofs if present and --include-proofs=true)")
	fs.BoolVar(&includeProofs, "include-proofs", true, "Include standalone proofs from proofs/ when present")
	fs.StringVar(&mathstoreDB, "mathstore-db", "", "Optional path to mathstore.db (opened strictly read-only via mode=ro and PRAGMA query_only=ON)")
	fs.StringVar(&outPath, "out", "-", "Output JSONL file path ('-' writes to stdout)")
	fs.StringVar(&pythonBin, "python", "python3", "Python 3 executable used for stdlib read-only sqlite3 queries")
	fs.BoolVar(&printSummary, "summary", false, "Emit export summary JSON to stderr")

	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "catalog-export: unexpected positional arguments: %v\n", fs.Args())
		return 2
	}

	// Auto-resolve default lemmas/ and proofs/ directories only when repo-root is non-empty
	// and explicit overrides were not supplied.
	if strings.TrimSpace(repoRoot) != "" {
		if lemmasDir == "" {
			cand := filepath.Join(repoRoot, "lemmas")
			if info, err := os.Stat(cand); err == nil && info.IsDir() {
				lemmasDir = cand
			}
		}
		if includeProofs && proofsDir == "" {
			cand := filepath.Join(repoRoot, "proofs")
			if info, err := os.Stat(cand); err == nil && info.IsDir() {
				proofsDir = cand
			}
		}
	}

	writeToFile := outPath != "" && outPath != "-"
	if writeToFile && strings.TrimSpace(mathstoreDB) != "" {
		if err := safefile.RejectAlias(mathstoreDB, outPath); err != nil {
			fmt.Fprintf(stderr, "catalog-export: %v\n", err)
			return 1
		}
	}

	entries, summary, err := ExportCatalog(ExportOptions{
		RepoRoot:      repoRoot,
		LemmasDir:     lemmasDir,
		ProofsDir:     proofsDir,
		IncludeProofs: includeProofs,
		MathstoreDB:   mathstoreDB,
		OutPath:       outPath,
		PythonBin:     pythonBin,
	})
	if err != nil {
		fmt.Fprintf(stderr, "catalog-export: %v\n", err)
		return 1
	}

	var buf bytes.Buffer
	if err := EncodeJSONL(&buf, entries); err != nil {
		fmt.Fprintf(stderr, "catalog-export: %v\n", err)
		return 1
	}

	if writeToFile {
		if err := safefile.WriteAtomic(outPath, buf.Bytes(), 0o644); err != nil {
			fmt.Fprintf(stderr, "catalog-export: write %s: %v\n", outPath, err)
			return 1
		}
	} else {
		if _, err := stdout.Write(buf.Bytes()); err != nil {
			fmt.Fprintf(stderr, "catalog-export: write stdout: %v\n", err)
			return 1
		}
	}

	if printSummary {
		raw, err := json.Marshal(summary)
		if err == nil {
			fmt.Fprintf(stderr, "%s\n", raw)
		}
	}
	return 0
}
