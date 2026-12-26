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
		force, live   bool
		repoRoot      string
		lemmasDir     string
		proofsDir     string
		includeProofs bool
		mathstoreDB   string
		outPath       string
		pythonBin     string
		printSummary  bool
	)
	fs.StringVar(&repoRoot, "repo-root", ".", "Sublemma repository root (used for default lemmas/proofs directories)")
	fs.StringVar(&lemmasDir, "lemmas-dir", "", "Directory of reusable Lean lemmas (defaults to <repo-root>/lemmas if present)")
	fs.StringVar(&proofsDir, "proofs-dir", "", "Directory of standalone Lean proofs (defaults to <repo-root>/proofs if present and --include-proofs=true)")
	fs.BoolVar(&includeProofs, "include-proofs", true, "Include standalone proofs from proofs/ when present")
	fs.StringVar(&mathstoreDB, "mathstore-db", "", "Optional path to mathstore.db (opened strictly read-only via mode=ro and PRAGMA query_only=ON)")
	fs.BoolVar(&force, "force", false, "Replace an existing output file")
	fs.BoolVar(&live, "allow-live-db", false, "Allow ordinary SQLite reader locks and WAL sidecars")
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

	entries, summary, err := ExportCatalog(ExportOptions{
		AllowLiveDB:   live,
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

	if outPath == "" || outPath == "-" {
		err = EncodeJSONL(stdout, entries)
	} else {
		err = publishCatalog(outPath, entries, force, strings.TrimSpace(mathstoreDB) != "")
	}
	if err != nil {
		fmt.Fprintf(stderr, "catalog-export: write %s: %v\n", outPath, err)
		return 1
	}
	if printSummary {
		raw, err := json.Marshal(summary)
		if err == nil {
			fmt.Fprintf(stderr, "%s\n", raw)
		}
	}
	return 0
}

// PublishAtomic needs a single byte slice. Bound the staging buffer for file exports.
type stagingBuffer struct{ bytes.Buffer }

func (b *stagingBuffer) Write(p []byte) (int, error) {
	if len(p) > 256<<20-b.Len() {
		return 0, fmt.Errorf("catalog exceeds 256 MiB file limit")
	}
	return b.Buffer.Write(p)
}

func publishCatalog(path string, entries []CatalogEntry, force, private bool) error {
	mode := os.FileMode(0644)
	if private {
		mode = 0600
	}
	if info, err := os.Lstat(path); err == nil && force {
		mode &= info.Mode().Perm()
		// PublishAtomic treats zero as a request for its public default.
		if mode == 0 {
			return fmt.Errorf("cannot preserve restrictive permissions on %s", path)
		}
	} else if err != nil && !os.IsNotExist(err) {
		return err
	}
	var buf stagingBuffer
	if err := EncodeJSONL(&buf, entries); err != nil {
		return err
	}
	// The original components were inspected before resolving relative paths.
	abs, err := filepath.Abs(path)
	if err != nil {
		return err
	}
	return safefile.PublishAtomic(abs, buf.Bytes(), safefile.PublishOptions{Mode: mode, Force: force})
}
