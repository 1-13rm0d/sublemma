package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestParseLeanSourceNamespacesModifiersAndDocstrings(t *testing.T) {
	src := strings.Join([]string{
		"module",
		"",
		"public import Mathlib.Data.Nat.Prime.Basic",
		"import Init.Data.Nat.Basic",
		"",
		"@[expose] public section",
		"",
		"namespace Sublemma.Test",
		"",
		"/-- Sample helper lemma. -/",
		"@[simp]",
		"private lemma helper_add {n m : ℕ} (hn : 0 < n) :",
		"    0 < n + m := by",
		"  exact Nat.add_pos_left hn m",
		"",
		"theorem _root_.global_thm (x : ℕ) : x = x := rfl",
		"",
		"def myDef (k : ℕ) : ℕ :=",
		"  k + 1",
		"",
		"lemma stub_goal (x : ℕ) : x = x := by sorry",
		"",
		"end Sublemma.Test",
		"",
	}, "\n")

	entries := ParseLeanSource(src, ParseMeta{
		Module:        "Sublemma.Test",
		Origin:        OriginSublemmaLemma,
		LeanToolchain: "leanprover/lean4:v4.35.0-rc2",
		SourcePath:    "lemmas/Sublemma/Test.lean",
		SourceSHA256:  "abc123",
	})

	if len(entries) != 4 {
		t.Fatalf("expected 4 declarations, got %d: %+v", len(entries), entries)
	}

	// 1. private lemma with @[simp] + preceding docstring
	e0 := entries[0]
	if e0.DeclName != "Sublemma.Test.helper_add" {
		t.Errorf("entry[0].DeclName = %q, want Sublemma.Test.helper_add", e0.DeclName)
	}
	if e0.DeclKind != "lemma" || e0.Visibility != "private" {
		t.Errorf("entry[0] kind/vis = %q/%q, want lemma/private", e0.DeclKind, e0.Visibility)
	}
	if e0.Docstring != "Sample helper lemma." {
		t.Errorf("entry[0].Docstring = %q, want %q", e0.Docstring, "Sample helper lemma.")
	}
	if e0.StartLine != 11 || e0.EndLine != 14 || e0.LineCount != 4 {
		t.Errorf("entry[0] lines = %d..%d (%d), want 11..14 (4)", e0.StartLine, e0.EndLine, e0.LineCount)
	}
	wantImports := []string{"Init.Data.Nat.Basic", "Mathlib.Data.Nat.Prime.Basic"}
	if !reflect.DeepEqual(e0.Imports, wantImports) {
		t.Errorf("entry[0].Imports = %v, want %v", e0.Imports, wantImports)
	}
	if !strings.Contains(e0.TypeSignature, "0 < n + m") || strings.Contains(e0.TypeSignature, "Nat.add_pos_left") {
		t.Errorf("unexpected entry[0].TypeSignature = %q", e0.TypeSignature)
	}
	if !containsStr(e0.ConstantsUsed, "Nat.add_pos_left") {
		t.Errorf("entry[0].ConstantsUsed = %v, expected Nat.add_pos_left", e0.ConstantsUsed)
	}
	if containsStr(e0.ConstantsUsed, "hn") || containsStr(e0.ConstantsUsed, "helper_add") {
		t.Errorf("entry[0].ConstantsUsed = %v, should exclude binder vars and self", e0.ConstantsUsed)
	}
	if e0.HasSorry {
		t.Errorf("entry[0].HasSorry = true, want false")
	}

	// 2. _root_.global_thm ignores active namespace
	if entries[1].DeclName != "global_thm" {
		t.Errorf("entry[1].DeclName = %q, want global_thm", entries[1].DeclName)
	}

	// 3. def
	if entries[2].DeclName != "Sublemma.Test.myDef" || entries[2].DeclKind != "def" {
		t.Errorf("entry[2] = %q (%q), want Sublemma.Test.myDef (def)", entries[2].DeclName, entries[2].DeclKind)
	}

	// 4. sorry detection
	if !entries[3].HasSorry {
		t.Errorf("entry[3].HasSorry = false, want true for stub_goal")
	}
}

func TestParseRealSublemmaArithmeticFile(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatalf("abs repo root: %v", err)
	}
	lemmasDir := filepath.Join(repoRoot, "lemmas")
	entries, summary, err := ExportCatalog(ExportOptions{
		RepoRoot:      repoRoot,
		LemmasDir:     lemmasDir,
		IncludeProofs: false,
	})
	if err != nil {
		t.Fatalf("ExportCatalog on lemmas failed: %v", err)
	}
	if summary.FilesScanned < 8 || summary.TotalEntries < 10 {
		t.Fatalf("unexpectedly small lemmas export: %+v", summary)
	}

	foundPow := false
	foundEreal := false
	for _, e := range entries {
		if e.SchemaVersion != CatalogSchemaVersion {
			t.Fatalf("bad schema_version %d", e.SchemaVersion)
		}
		if e.Origin != OriginSublemmaLemma {
			t.Fatalf("unexpected origin %q", e.Origin)
		}
		if e.LeanToolchain == "" {
			t.Fatalf("empty lean_toolchain for %s", e.DeclName)
		}
		if e.HasSorry {
			t.Errorf("lemmas entry %s unexpectedly has_sorry=true", e.DeclName)
		}
		if containsStr(e.ConstantsUsed, "_") {
			t.Errorf("lemmas entry %s unexpectedly contains wildcard '_' in ConstantsUsed", e.DeclName)
		}
		if containsStr(e.Imports, "Mathlib") {
			t.Errorf("lemmas entry %s unexpectedly imports monolith Mathlib: %v", e.DeclName, e.Imports)
		}
		if e.DeclName == "Sublemma.NumberTheory.pow_dvd_split" {
			foundPow = true
			if e.SourcePath != "lemmas/Sublemma/NumberTheory/Arithmetic.lean" {
				t.Errorf("pow_dvd_split SourcePath = %q", e.SourcePath)
			}
			if !containsStr(e.Imports, "Mathlib.Data.Nat.Factorization.PrimePow") {
				t.Errorf("pow_dvd_split Imports = %v, want Mathlib.Data.Nat.Factorization.PrimePow", e.Imports)
			}
		}
		if e.DeclName == "Sublemma.NumberTheory.ereal_lt_of_le_nat" {
			foundEreal = true
		}
	}
	if !foundPow || !foundEreal {
		t.Fatalf("missing expected Arithmetic.lean lemmas: foundPow=%v foundEreal=%v", foundPow, foundEreal)
	}
}

func TestExportMathstoreReadOnlyAndImmutable(t *testing.T) {
	if _, err := exec.LookPath("python3"); err != nil {
		t.Skip("python3 not available")
	}

	tmpDir := t.TempDir()
	dbPath := filepath.Join(t.TempDir(), "mathstore.db")

	createPy := `
import sqlite3, sys
conn = sqlite3.connect(sys.argv[1])
conn.executescript("""
CREATE TABLE problems (
    id TEXT PRIMARY KEY NOT NULL,
    origin TEXT NOT NULL,
    source_ref TEXT,
    statement_lean TEXT NOT NULL,
    statement_sha256 TEXT NOT NULL,
    informal_statement TEXT,
    faithfulness TEXT NOT NULL,
    domain_tags TEXT NOT NULL DEFAULT '[]',
    created_at TEXT NOT NULL,
    updated_at TEXT NOT NULL
);
CREATE TABLE artifacts (
    sha256 TEXT PRIMARY KEY NOT NULL,
    problem_id TEXT NOT NULL,
    kind TEXT NOT NULL,
    lean_code TEXT NOT NULL,
    toolchain TEXT NOT NULL,
    axioms_json TEXT NOT NULL DEFAULT '[]',
    comparator_ready BOOLEAN NOT NULL DEFAULT FALSE,
    provenance TEXT NOT NULL,
    created_at TEXT NOT NULL
);
""")
lean_src = """module
import Init
namespace Demo
theorem add_zero_demo (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n
end Demo
"""
conn.execute(
    "INSERT INTO problems VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
    ("demo-01", "prove2me", "ref-1", "theorem add_zero_demo ...", "deadbeef", "n+0=n", "faithful", '["nt"]', "2026-12-26T00:00:00Z", "2026-12-26T00:00:00Z"),
)
conn.execute(
    "INSERT INTO artifacts VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
    ("0123456789abcdef"*4, "demo-01", "proof", lean_src, "leanprover/lean4:v4.35.0-rc2", '["propext","Quot.sound"]', 1, "unit-test", "2026-12-26T00:00:00Z"),
)
conn.commit()
conn.close()
`
	cmd := exec.Command("python3", "-I", "-c", createPy, dbPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("create fixture db failed: %v\n%s", err, out)
	}

	// Enforce OS-level read-only permissions on both DB file and verify zero byte changes.
	if err := os.Chmod(dbPath, 0o444); err != nil {
		t.Fatalf("chmod 0444: %v", err)
	}
	if err := os.Chmod(filepath.Dir(dbPath), 0555); err != nil {
		t.Fatal(err)
	}
	defer os.Chmod(filepath.Dir(dbPath), 0755)
	beforeBytes, err := os.ReadFile(dbPath)
	if err != nil {
		t.Fatalf("read db before: %v", err)
	}
	beforeSum := sha256Hex(beforeBytes)

	outFile1 := filepath.Join(tmpDir, "out1.jsonl")
	outFile2 := filepath.Join(tmpDir, "out2.jsonl")

	var stdout, stderr bytes.Buffer
	code := run([]string{"--repo-root", "", "--include-proofs=false", "--mathstore-db", dbPath, "--out", outFile1, "--summary"}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("run 1 failed (exit %d): %s", code, stderr.String())
	}

	stdout.Reset()
	stderr.Reset()
	code = run([]string{"--repo-root", "", "--include-proofs=false", "--mathstore-db", dbPath, "--out", outFile2}, &stdout, &stderr)
	if code != 0 {
		t.Fatalf("run 2 failed (exit %d): %s", code, stderr.String())
	}

	// Verify DB bytes unchanged and no WAL/SHM/journal sidecar created.
	afterBytes, err := os.ReadFile(dbPath)
	if err != nil {
		t.Fatalf("read db after: %v", err)
	}
	if sha256Hex(afterBytes) != beforeSum {
		t.Fatalf("mathstore.db bytes changed during read-only export")
	}
	for _, suffix := range []string{"-wal", "-shm", "-journal"} {
		if _, err := os.Lstat(dbPath + suffix); !os.IsNotExist(err) {
			t.Fatalf("unexpected SQLite sidecar created: %s", dbPath+suffix)
		}
	}

	// Verify byte-for-byte determinism across repeated exports.
	b1, err := os.ReadFile(outFile1)
	if err != nil {
		t.Fatalf("read out1: %v", err)
	}
	b2, err := os.ReadFile(outFile2)
	if err != nil {
		t.Fatalf("read out2: %v", err)
	}
	if !bytes.Equal(b1, b2) {
		t.Fatalf("non-deterministic JSONL output:\nrun1=%s\nrun2=%s", b1, b2)
	}

	checkMode(t, outFile1, 0600)
	entries := decodeJSONL(t, b1)
	if len(entries) != 1 {
		t.Fatalf("expected 1 entry, got %d", len(entries))
	}
	e := entries[0]
	if e.DeclName != "Demo.add_zero_demo" {
		t.Errorf("DeclName = %q, want Demo.add_zero_demo", e.DeclName)
	}
	if e.Origin != OriginMathstoreOwn {
		t.Errorf("Origin = %q, want %q", e.Origin, OriginMathstoreOwn)
	}
	if e.ProblemID != "demo-01" || e.ArtifactKind != "proof" {
		t.Errorf("ProblemID/ArtifactKind = %q/%q", e.ProblemID, e.ArtifactKind)
	}
	if !e.AxiomsVerified {
		t.Errorf("AxiomsVerified = false, want true")
	}
	wantAxioms := []string{"Quot.sound", "propext"}
	if !reflect.DeepEqual(e.Axioms, wantAxioms) {
		t.Errorf("Axioms = %v, want %v", e.Axioms, wantAxioms)
	}
	if e.SourcePath != "mathstore:demo-01#0123456789ab" {
		t.Errorf("SourcePath = %q", e.SourcePath)
	}
}

func TestFailClosedOnInvalidInputs(t *testing.T) {
	tmpDir := t.TempDir()

	// 1. Missing DB must fail (never auto-create SQLite file).
	missingDB := filepath.Join(tmpDir, "missing.db")
	var stdout, stderr bytes.Buffer
	if code := run([]string{"--repo-root", "", "--include-proofs=false", "--mathstore-db", missingDB}, &stdout, &stderr); code == 0 {
		t.Fatalf("expected non-zero exit for missing DB")
	}
	if _, err := os.Lstat(missingDB); !os.IsNotExist(err) {
		t.Fatalf("missing DB file was created unexpectedly")
	}

	// 2. Symlink DB must be refused.
	realFile := filepath.Join(tmpDir, "real.db")
	fixture(t, realFile, "")
	linkDB := filepath.Join(tmpDir, "link.db")
	if err := os.Symlink(realFile, linkDB); err != nil {
		t.Fatalf("symlink: %v", err)
	}
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"--repo-root", "", "--include-proofs=false", "--mathstore-db", linkDB}, &stdout, &stderr); code == 0 || !strings.Contains(stderr.String(), "symlink") {
		t.Fatalf("expected non-zero exit for symlink DB")
	}

	// 3. --out aliasing --mathstore-db must be refused.
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"--repo-root", "", "--include-proofs=false", "--mathstore-db", realFile, "--out", realFile}, &stdout, &stderr); code == 0 || !strings.Contains(stderr.String(), "aliases input") {
		t.Fatalf("expected non-zero exit when --out aliases --mathstore-db")
	}

	// 4. Non-mathstore SQLite DB (missing artifacts table) must fail cleanly.
	if _, err := exec.LookPath("python3"); err == nil {
		emptyDB := filepath.Join(tmpDir, "empty.db")
		cmd := exec.Command("python3", "-I", "-c", "import sqlite3, sys; c=sqlite3.connect(sys.argv[1]); c.execute('CREATE TABLE other(x INT)'); c.commit(); c.close()", emptyDB)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("create empty db: %v\n%s", err, out)
		}
		stdout.Reset()
		stderr.Reset()
		if code := run([]string{"--repo-root", "", "--include-proofs=false", "--mathstore-db", emptyDB}, &stdout, &stderr); code == 0 {
			t.Fatalf("expected non-zero exit for DB missing artifacts table")
		}
	}

	// 5. No sources configured must fail.
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"--repo-root", "", "--include-proofs=false"}, &stdout, &stderr); code == 0 {
		t.Fatalf("expected non-zero exit when no sources are configured")
	}
}

func decodeJSONL(t *testing.T, data []byte) []CatalogEntry {
	t.Helper()
	var out []CatalogEntry
	sc := bufio.NewScanner(bytes.NewReader(data))
	sc.Buffer(make([]byte, 65536), 64<<20)
	for sc.Scan() {
		line := bytes.TrimSpace(sc.Bytes())
		if len(line) == 0 {
			continue
		}
		var record map[string]any
		if err := json.Unmarshal(line, &record); err != nil {
			t.Fatal(err)
		}
		for keys, sample := range map[string]any{
			"decl_name decl_kind visibility module origin type_signature lean_toolchain source_path source_sha256": "",
			"schema_version line_count start_line end_line":                                                        float64(0),
			"axioms_verified has_sorry":                                                                            false,
			"constants_used imports axioms":                                                                        []any{},
		} {
			for _, key := range strings.Fields(keys) {
				if reflect.TypeOf(record[key]) != reflect.TypeOf(sample) {
					t.Fatalf("missing or mistyped %s: %v", key, record)
				}
			}
		}
		var e CatalogEntry
		if err := json.Unmarshal(line, &e); err != nil {
			t.Fatalf("invalid JSONL line %q: %v", line, err)
		}
		out = append(out, e)
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("scanner error: %v", err)
	}
	return out
}

func containsStr(xs []string, target string) bool {
	for _, x := range xs {
		if x == target {
			return true
		}
	}
	return false
}

func sha256Hex(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}
