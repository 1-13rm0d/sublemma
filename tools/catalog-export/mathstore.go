package main

import (
	"bufio"
	"bytes"
	"context"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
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
uri = f"file:{encoded}?mode=ro" + sys.argv[2]

conn = sqlite3.connect(uri, uri=True)
try:
    conn.execute("PRAGMA query_only = ON")
    query = """SELECT sha256, problem_id, kind, lean_code, toolchain,
                      axioms_json, comparator_ready
               FROM artifacts ORDER BY problem_id, sha256"""
    for sha, problem, kind, code, toolchain, axioms, ready in conn.execute(query):
        if type(sha) is not str or len(sha) != 64 or any(c not in "0123456789abcdefABCDEF" for c in sha):
            raise ValueError(f"artifact {problem}: expected 64 hex digits in sha256")
        if ready is not None and (type(ready) is not int or ready not in (0, 1)):
            raise ValueError(f"artifact {sha}: invalid comparator_ready")
        if axioms is not None and type(axioms) is not str:
            raise ValueError(f"artifact {sha}: invalid axioms_json storage type")
        rec = dict(sha256=sha, problem_id=problem, kind=kind, lean_code=code,
                   toolchain=toolchain, axioms_json=axioms, comparator_ready=ready)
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
	ComparatorReady *int   `json:"comparator_ready"`
}

func exportMathstoreDB(opts ExportOptions) ([]CatalogEntry, int, error) {
	db, err := filepath.Abs(opts.MathstoreDB)
	if err != nil {
		return nil, 0, err
	}
	out := opts.OutPath
	if out != "" {
		out, err = filepath.Abs(out)
		if err != nil {
			return nil, 0, err
		}
	}
	var wal, shm, dirty bool
	for _, suffix := range []string{"", "-wal", "-shm", "-journal"} {
		path := db + suffix
		info, err := os.Lstat(path)
		if err != nil && (suffix == "" || !os.IsNotExist(err)) {
			return nil, 0, err
		}
		if out != "" {
			if path == out {
				return nil, 0, fmt.Errorf("output path %s aliases input %s", out, path)
			}
			if info != nil {
				if err := safefile.RejectAlias(path, out); err != nil {
					return nil, 0, err
				}
			}
		}
		if info == nil {
			continue
		}
		if !info.Mode().IsRegular() {
			return nil, 0, fmt.Errorf("expected regular SQLite file: %s", path)
		}
		switch suffix {
		case "-wal":
			wal = true
			dirty = info.Size() > 0
		case "-shm":
			shm = true
		case "-journal":
			dirty = dirty || info.Size() > 0
		}
	}
	mode := "&immutable=1"
	if opts.AllowLiveDB {
		mode = ""
	} else if dirty || wal && shm {
		return nil, 0, fmt.Errorf("immutable zero-lock read unsafe with uncheckpointed WAL/journal: checkpoint or snapshot the database, or use --allow-live-db")
	}
	python := opts.PythonBin
	if strings.TrimSpace(python) == "" {
		python = "python3"
	}
	return runExtractor(python, db, mode, mathstoreExportTimeout)
}

type diagnostic struct{ buf bytes.Buffer }

func (d *diagnostic) Write(p []byte) (int, error) {
	d.buf.Write(p[:min(len(p), (64<<10)-d.buf.Len())])
	return len(p), nil
}

func runExtractor(python, db, mode string, timeout time.Duration) ([]CatalogEntry, int, error) {
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, python, "-I", "-c", mathstoreReadOnlyPy, db, mode)
	cmd.Env = []string{"PATH=" + os.Getenv("PATH"), "PYTHONUTF8=1", "LC_ALL=C.UTF-8", "LANG=C.UTF-8"}
	cmd.WaitDelay = time.Second
	var stderr diagnostic
	cmd.Stderr = &stderr
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return nil, 0, err
	}
	if err := cmd.Start(); err != nil {
		return nil, 0, err
	}
	stop := context.AfterFunc(ctx, func() { stdout.Close() })
	entries, rows, err := readRows(stdout, 32<<20, 256<<20, 100000)
	if err != nil {
		cancel()
	}
	waitErr := cmd.Wait()
	stop()
	if ctx.Err() == context.DeadlineExceeded {
		return nil, rows, fmt.Errorf("SQLite export timed out after %s: %w", timeout, ctx.Err())
	}
	if err != nil {
		return nil, rows, err
	}
	if waitErr != nil {
		return nil, rows, fmt.Errorf("read-only sqlite export failed (%w): %s", waitErr, strings.TrimSpace(stderr.buf.String()))
	}
	return entries, rows, nil
}

func readRows(r io.Reader, lineLimit int, byteLimit int64, rowLimit int) ([]CatalogEntry, int, error) {
	stream := &io.LimitedReader{R: r, N: byteLimit + 1}
	var entries []CatalogEntry
	rows := 0
	scanner := bufio.NewScanner(stream)
	scanner.Buffer(make([]byte, min(64<<10, lineLimit)), lineLimit)
	for scanner.Scan() {
		if stream.N == 0 || rows >= rowLimit {
			return nil, rows, fmt.Errorf("mathstore byte or row budget exceeded")
		}
		line := scanner.Bytes()
		var row mathstoreArtifactRow
		if err := json.Unmarshal(line, &row); err != nil {
			return nil, rows, fmt.Errorf("decode mathstore row %d: %w", rows+1, err)
		}
		rows++
		if !validDigest(row.SHA256) {
			return nil, rows, fmt.Errorf("artifact %s: expected 64 hex digits in sha256", row.ProblemID)
		}
		row.SHA256 = strings.ToLower(row.SHA256)
		if v := row.ComparatorReady; v != nil && *v != 0 && *v != 1 {
			return nil, rows, fmt.Errorf("artifact %s: invalid comparator_ready", row.SHA256)
		}

		axioms, err := parseAxiomsJSON(row.AxiomsJSON)
		if err != nil {
			return nil, rows, fmt.Errorf("artifact %s (%s): invalid axioms_json: %w", row.SHA256, row.ProblemID, err)
		}

		shortSHA := row.SHA256[:12]
		sourcePath := fmt.Sprintf("mathstore:%s#%s", row.ProblemID, shortSHA)
		meta := ParseMeta{
			Module:         row.ProblemID,
			Origin:         OriginMathstoreOwn,
			LeanToolchain:  strings.TrimSpace(row.Toolchain),
			SourcePath:     sourcePath,
			SourceSHA256:   row.SHA256,
			Axioms:         axioms,
			AxiomsVerified: row.ComparatorReady != nil && *row.ComparatorReady == 1,
			ProblemID:      row.ProblemID,
			ArtifactKind:   row.Kind,
		}

		parsed := ParseLeanSource(row.LeanCode, meta)
		if len(parsed) == 0 && strings.TrimSpace(row.LeanCode) != "" {
			// Preserve non-empty artifact snippets even if no top-level declaration keyword was matched.
			_, code, imports, _ := lexSource(row.LeanCode)
			_, sorry := extractConstantsAndSorry(code, len(row.LeanCode), "", nil)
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
				Imports:        imports,
				HasSorry:       sorry,
				LineCount:      lines,
				StartLine:      1,
				EndLine:        lines,
				LeanToolchain:  meta.LeanToolchain,
				Axioms:         axioms,
				AxiomsVerified: false,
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
	if raw == "" {
		return []string{}, nil
	}
	var axioms []string
	if err := json.Unmarshal([]byte(raw), &axioms); err != nil {
		return nil, err
	}
	if axioms == nil {
		return nil, fmt.Errorf("expected array")
	}
	for _, a := range axioms {
		if strings.TrimSpace(a) == "" {
			return nil, fmt.Errorf("expected nonempty string")
		}
	}
	return uniqueSorted(axioms), nil
}

func validDigest(s string) bool {
	if len(s) != 64 {
		return false
	}
	_, err := hex.DecodeString(s)
	return err == nil
}
