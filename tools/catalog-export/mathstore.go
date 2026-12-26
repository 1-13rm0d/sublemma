package main

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"
)

const mathstoreExportTimeout = 120 * time.Second

// mathstoreReadOnlyPy opens a SQLite database strictly in read-only URI mode
// with PRAGMA query_only = ON and streams artifact rows as JSON lines.
// The database path is passed via sys.argv[1] and never interpolated into code.
const mathstoreReadOnlyPy = `
import json
import sqlite3
import sys
import urllib.parse

db_path = sys.argv[1]
encoded = urllib.parse.quote(db_path, safe="/:")
uri = f"file:{encoded}?mode=ro"

conn = sqlite3.connect(uri, uri=True)
try:
    conn.execute("PRAGMA query_only = ON")
    cur = conn.cursor()
    tables = {row[0] for row in cur.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    if "artifacts" not in tables:
        sys.stderr.write("mathstore database missing required 'artifacts' table\n")
        sys.exit(2)
    has_problems = "problems" in tables
    if has_problems:
        query = """
            SELECT a.sha256, a.problem_id, a.kind, a.lean_code, a.toolchain,
                   a.axioms_json, a.comparator_ready, a.provenance,
                   COALESCE(p.origin, ''), COALESCE(p.source_ref, '')
            FROM artifacts a
            LEFT JOIN problems p ON p.id = a.problem_id
            ORDER BY a.problem_id ASC, a.sha256 ASC
        """
    else:
        query = """
            SELECT a.sha256, a.problem_id, a.kind, a.lean_code, a.toolchain,
                   a.axioms_json, a.comparator_ready, a.provenance,
                   '', ''
            FROM artifacts a
            ORDER BY a.problem_id ASC, a.sha256 ASC
        """
    for row in cur.execute(query):
        rec = {
            "sha256": row[0] or "",
            "problem_id": row[1] or "",
            "kind": row[2] or "",
            "lean_code": row[3] or "",
            "toolchain": row[4] or "",
            "axioms_json": row[5] or "[]",
            "comparator_ready": bool(row[6]),
            "provenance": row[7] or "",
            "problem_origin": row[8] or "",
            "source_ref": row[9] or "",
        }
        sys.stdout.write(json.dumps(rec, ensure_ascii=False) + "\n")
finally:
    conn.close()
`

type mathstoreArtifactRow struct {
	SHA256          string `json:"sha256"`
	ProblemID       string `json:"problem_id"`
	Kind            string `json:"kind"`
	LeanCode        string `json:"lean_code"`
	Toolchain       string `json:"toolchain"`
	AxiomsJSON      string `json:"axioms_json"`
	ComparatorReady bool   `json:"comparator_ready"`
	Provenance      string `json:"provenance"`
	ProblemOrigin   string `json:"problem_origin"`
	SourceRef       string `json:"source_ref"`
}

func exportMathstoreDB(dbPath, pythonBin string) ([]CatalogEntry, int, error) {
	if strings.TrimSpace(dbPath) == "" {
		return nil, 0, errors.New("empty mathstore DB path")
	}
	info, err := os.Lstat(dbPath)
	if err != nil {
		return nil, 0, fmt.Errorf("stat mathstore DB: %w", err)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return nil, 0, fmt.Errorf("refusing symlink mathstore DB: %s", dbPath)
	}
	if !info.Mode().IsRegular() {
		return nil, 0, fmt.Errorf("mathstore DB is not a regular file: %s", dbPath)
	}
	absPath, err := filepath.Abs(dbPath)
	if err != nil {
		return nil, 0, fmt.Errorf("abs mathstore DB: %w", err)
	}

	if strings.TrimSpace(pythonBin) == "" {
		pythonBin = "python3"
	}
	ctx, cancel := context.WithTimeout(context.Background(), mathstoreExportTimeout)
	defer cancel()

	cmd := exec.CommandContext(ctx, pythonBin, "-I", "-c", mathstoreReadOnlyPy, absPath)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(stderr.String())
		if msg != "" {
			return nil, 0, fmt.Errorf("read-only sqlite export failed (%w): %s", err, msg)
		}
		return nil, 0, fmt.Errorf("read-only sqlite export failed: %w", err)
	}

	var entries []CatalogEntry
	rows := 0
	scanner := bufio.NewScanner(&stdout)
	scanner.Buffer(make([]byte, 64<<10), 32<<20)
	for scanner.Scan() {
		line := bytes.TrimSpace(scanner.Bytes())
		if len(line) == 0 {
			continue
		}
		var row mathstoreArtifactRow
		if err := json.Unmarshal(line, &row); err != nil {
			return nil, rows, fmt.Errorf("decode mathstore row %d: %w", rows+1, err)
		}
		rows++

		axioms, err := parseAxiomsJSON(row.AxiomsJSON)
		if err != nil {
			return nil, rows, fmt.Errorf("artifact %s (%s): invalid axioms_json: %w", row.SHA256, row.ProblemID, err)
		}

		shortSHA := row.SHA256
		if len(shortSHA) > 12 {
			shortSHA = shortSHA[:12]
		}
		sourcePath := fmt.Sprintf("mathstore:%s#%s", row.ProblemID, shortSHA)
		meta := ParseMeta{
			Module:         row.ProblemID,
			Origin:         OriginMathstoreOwn,
			LeanToolchain:  strings.TrimSpace(row.Toolchain),
			SourcePath:     sourcePath,
			SourceSHA256:   row.SHA256,
			Axioms:         axioms,
			AxiomsVerified: row.ComparatorReady,
			ProblemID:      row.ProblemID,
			ArtifactKind:   row.Kind,
		}

		parsed := ParseLeanSource(row.LeanCode, meta)
		if len(parsed) == 0 && strings.TrimSpace(row.LeanCode) != "" {
			// Preserve non-empty artifact snippets even if no top-level declaration keyword was matched.
			lines := strings.Count(row.LeanCode, "\n") + 1
			parsed = []CatalogEntry{{
				SchemaVersion:  CatalogSchemaVersion,
				DeclName:       row.ProblemID,
				DeclKind:       "artifact",
				Visibility:     "public",
				Module:         meta.Module,
				Origin:         meta.Origin,
				TypeSignature:  "",
				ConstantsUsed:  []string{},
				Imports:        []string{},
				LineCount:      lines,
				StartLine:      1,
				EndLine:        lines,
				LeanToolchain:  meta.LeanToolchain,
				Axioms:         axioms,
				AxiomsVerified: meta.AxiomsVerified,
				SourcePath:     meta.SourcePath,
				SourceSHA256:   meta.SourceSHA256,
				ProblemID:      meta.ProblemID,
				ArtifactKind:   meta.ArtifactKind,
			}}
		}
		entries = append(entries, parsed...)
	}
	if err := scanner.Err(); err != nil {
		return nil, rows, fmt.Errorf("scan mathstore export stream: %w", err)
	}
	return entries, rows, nil
}

func parseAxiomsJSON(raw string) ([]string, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return []string{}, nil
	}
	var axioms []string
	if err := json.Unmarshal([]byte(trimmed), &axioms); err != nil {
		return nil, err
	}
	return uniqueSorted(axioms), nil
}
