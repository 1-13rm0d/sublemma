package main

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func fixture(t *testing.T, path, extra string) {
	t.Helper()
	cmd := exec.Command("python3", "-I", "-c", `
import sqlite3,sys
c=sqlite3.connect(sys.argv[1])
c.execute("CREATE TABLE artifacts(sha256,problem_id,kind,lean_code,toolchain,axioms_json,comparator_ready)")
c.execute("INSERT INTO artifacts VALUES(?,?,?,?,?,?,?)",("A"*64,"demo","proof","def foo := 1","lean",None,0))
c.commit()
`+extra+"\nc.commit()", path)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
}

func checkMode(t *testing.T, path string, want os.FileMode) {
	t.Helper()
	info, err := os.Stat(path)
	if err != nil {
		t.Fatal(err)
	}
	if info.Mode().Perm() != want {
		t.Errorf("%s mode %o want %o", path, info.Mode().Perm(), want)
	}
}

func invoke(t *testing.T, want string, args ...string) []byte {
	t.Helper()
	var stdout, stderr bytes.Buffer
	status := run(append([]string{"--repo-root", ""}, args...), &stdout, &stderr)
	if (status == 0) != (want == "") || !strings.Contains(stderr.String(), want) {
		t.Fatalf("%v status %d want %q: %s", args, status, want, stderr.String())
	}
	return stdout.Bytes()
}

func put(t *testing.T, path, data string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(data), 0700); err != nil {
		t.Fatal(err)
	}
}

func TestProtectedInputs(t *testing.T) {
	dir := t.TempDir()
	db := dir + "/catalog ?#.db"
	fixture(t, db, "")
	for _, suffix := range []string{"", "-wal", "-journal", "-shm"} {
		path := db + suffix
		invoke(t, "aliases input", "--mathstore-db", db, "--out", path, "--force")
		if suffix != "" {
			put(t, path, "")
		}
		link := dir + "/copy" + suffix
		if err := os.Link(path, link); err != nil {
			t.Fatal(err)
		}
		invoke(t, "aliases input", "--mathstore-db", db, "--out", link, "--force")
	}
	invoke(t, "checkpoint", "--mathstore-db", db)
	for _, name := range []string{"lean-toolchain", "source.lean"} {
		path := dir + "/" + name
		put(t, path, "def foo := 1")
		link := path + ".copy"
		if err := os.Link(path, link); err != nil {
			t.Fatal(err)
		}
		for _, out := range []string{path, link} {
			invoke(t, "aliases input", "--lemmas-dir", dir, "--out", out, "--force")
		}
	}
}

func TestDiscoveryAndPublication(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	put(t, "source.lean", "def foo := 1")
	invoke(t, "at least one source", "--proofs-dir", "proofs", "--include-proofs=false")
	invoke(t, "", "--lemmas-dir", ".", "--out", "out")
	checkMode(t, "out", 0644)
	put(t, "out", "saved")
	var stderr bytes.Buffer
	if run([]string{"--lemmas-dir", ".", "--out", "out"}, io.Discard, &stderr) == 0 {
		t.Fatal("overwrote output")
	}
	if b, _ := os.ReadFile("out"); string(b) != "saved" {
		t.Fatal("clobbered")
	}
	if err := os.Chmod("out", 0400); err != nil {
		t.Fatal(err)
	}
	invoke(t, "", "--lemmas-dir", ".", "--out", "out", "--force")
	checkMode(t, "out", 0400)
	fixture(t, "db", "")
	invoke(t, "", "--mathstore-db", "db", "--out", "out", "--force")
	checkMode(t, "out", 0400)
	put(t, "db-journal", "active")
	invoke(t, "checkpoint", "--mathstore-db", "db")
	invoke(t, "not a directory", "--repo-root", "source.lean")
	put(t, "lean-toolchain", strings.Repeat("x", 4097))
	invoke(t, "exceeds", "--lemmas-dir", ".")
	if err := os.Symlink(dir, "link"); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"link/", "link/../"} {
		invoke(t, "symlink", "--mathstore-db", path+"db")
		invoke(t, "symlink", "--lemmas-dir", path+".")
		invoke(t, "symlink", "--mathstore-db", "db", "--out", path+"out")
	}
}

func TestSQLiteModes(t *testing.T) {
	for _, wal := range []bool{false, true} {
		db := filepath.Join(t.TempDir(), "snapshot ?#.db")
		fixture(t, db, "")
		script := `
import sqlite3,sys
c=sqlite3.connect(sys.argv[1])
`
		if wal {
			script += `
c.execute("PRAGMA journal_mode=WAL")
c.execute("UPDATE artifacts SET lean_code='def live := 2'")
c.commit()
`
		} else {
			script += "c.execute('BEGIN EXCLUSIVE')\n"
		}
		cmd := exec.Command("python3", "-I", "-c", script+"print('ready',flush=True)\ninput()", db)
		stdin, err := cmd.StdinPipe()
		if err != nil {
			t.Fatal(err)
		}
		stdout, err := cmd.StdoutPipe()
		if err != nil {
			t.Fatal(err)
		}
		cmd.Stderr = os.Stderr
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() {
			io.WriteString(stdin, "\n")
			stdin.Close()
			if err := cmd.Wait(); err != nil {
				t.Error(err)
			}
		})
		if !bufio.NewScanner(stdout).Scan() {
			t.Fatal("writer not ready")
		}
		args := []string{"--mathstore-db", db}
		want := "foo"
		if wal {
			invoke(t, "--allow-live-db", args...)
			args = append(args, "--allow-live-db")
			want = "live"
		}
		got := decodeJSONL(t, invoke(t, "", args...))
		if len(got) != 1 || got[0].DeclName != want || got[0].AxiomsVerified || got[0].HasSorry || len(got[0].Axioms) != 0 || len(got[0].Imports) != 0 || got[0].SourceSHA256 != strings.Repeat("a", 64) {
			t.Fatal(got)
		}
	}
}

func TestMetadata(t *testing.T) {
	for _, bad := range []string{"comparator_ready=2", "comparator_ready=-1", "comparator_ready='false'", "comparator_ready=1.0", "sha256=NULL", "sha256='xyz'", "axioms_json=1", "axioms_json='[null]', comparator_ready=1"} {
		db := t.TempDir() + "/db"
		fixture(t, db, "c.execute(\"UPDATE artifacts SET "+bad+"\")")
		invoke(t, strings.Split(bad, "=")[0], "--mathstore-db", db)
	}
	for _, bad := range []string{"null", "{}", "[null]", "[1]", `[""]`, `[" "]`, " "} {
		if _, err := parseAxiomsJSON(bad); err == nil {
			t.Error(bad)
		}
	}
	for _, good := range []string{"", "[]", `["A"]`} {
		if _, err := parseAxiomsJSON(good); err != nil {
			t.Error(err)
		}
	}
}

func TestRowLimitsAndFallback(t *testing.T) {
	row := map[string]any{"sha256": strings.Repeat("a", 64), "lean_code": "import Foo\nexample : True := by sorry", "comparator_ready": 1}
	line, _ := json.Marshal(row)
	n := len(line)
	for _, tc := range []struct{ size, total, rows int }{{n, 2 * n, 2}, {n + 1, n - 1, 2}, {n + 1, 2 * n, 0}} {
		if _, _, err := readRows(bytes.NewReader(line), tc.size, int64(tc.total), tc.rows); err == nil {
			t.Error(tc)
		}
	}
	got, _, err := readRows(bytes.NewReader(line), n+1, int64(n), 1)
	if err != nil || len(got) != 1 || got[0].DeclKind != "artifact" || !got[0].HasSorry || got[0].AxiomsVerified || strings.Join(got[0].Imports, ",") != "Foo" {
		t.Fatal(got, err)
	}
	for _, v := range []any{true, "false", 2, -1, 1.5} {
		row["comparator_ready"] = v
		line, _ = json.Marshal(row)
		if _, _, err := readRows(bytes.NewReader(line), 1024, 1024, 1); err == nil {
			t.Error(v)
		}
	}
}

func TestExtractorLifecycle(t *testing.T) {
	t.Setenv("PRIVATE_TEST", "secret")
	for _, tc := range []struct{ script, want string }{
		{"test -z \"$PRIVATE_TEST\" && test \"$1\" = -I && test \"$PYTHONUTF8\" = 1", ""},
		{"head -c 100000 /dev/zero >&2; exit 1", "failed"},
		{"echo malformed; exec sleep 20", "decode"},
		{"exec sleep 20", "timed out"},
	} {
		path := t.TempDir() + "/python"
		put(t, path, "#!/bin/sh\n"+tc.script)
		_, _, err := runExtractor(path, "", "", time.Second)
		if tc.want == "" {
			if err != nil {
				t.Error(err)
			}
			continue
		}
		if err == nil || !strings.Contains(err.Error(), tc.want) || len(err.Error()) > 66000 || errors.Is(err, context.DeadlineExceeded) != (tc.want == "timed out") {
			t.Errorf("unexpected result for %s", tc.script)
		}
	}
}

func TestRowMetadataControls(t *testing.T) {
	for _, value := range []any{nil, 0, 1} {
		row := map[string]any{"comparator_ready": value, "lean_code": "def foo := 1", "sha256": strings.Repeat("A", 64), "axioms_json": "[]"}
		data, _ := json.Marshal(row)
		got, _, err := readRows(bytes.NewReader(data), 1024, 1024, 1)
		if err != nil || len(got) != 1 || got[0].AxiomsVerified != (value == 1) {
			t.Fatal(value, got, err)
		}
	}
	for _, digest := range []string{"", strings.Repeat("g", 64), strings.Repeat("f", 63), strings.Repeat("0", 65)} {
		data, _ := json.Marshal(map[string]any{"sha256": digest, "problem_id": "sample"})
		if _, _, err := readRows(bytes.NewReader(data), 1024, 1024, 1); err == nil || !strings.Contains(err.Error(), "sample") {
			t.Errorf("digest %q: %v", digest, err)
		}
	}
	row := map[string]any{"sha256": strings.Repeat("f", 64), "lean_code": "example := \"sorry\" -- admit\n/- sorryAx -/"}
	data, _ := json.Marshal(row)
	got, _, err := readRows(bytes.NewReader(data), 1024, 1024, 1)
	if err != nil || len(got) != 1 || got[0].HasSorry {
		t.Fatal(got, err)
	}
}

func TestRootToolchainAndOutputLinks(t *testing.T) {
	dir := t.TempDir()
	root := dir + "/lean-toolchain"
	put(t, root, "lean")
	db := dir + "/db"
	fixture(t, db, "")
	invoke(t, "aliases input", "--repo-root", dir, "--mathstore-db", db, "--force", "--out", root)
	if err := os.Symlink(db, dir+"/alias"); err != nil {
		t.Fatal(err)
	}
	invoke(t, "symlink", "--mathstore-db", db, "--out", dir+"/alias", "--force")
	if err := os.Symlink(root, db+"-wal"); err != nil {
		t.Fatal(err)
	}
	invoke(t, "regular SQLite", "--mathstore-db", db, "--allow-live-db")
}

func TestScanLeanTreeExplicitRoot(t *testing.T) {
	names := []string{"build", ".lake", ".git"}
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			root := filepath.Join(t.TempDir(), name)
			for _, sub := range append([]string{"."}, names...) {
				dir := filepath.Join(root, sub)
				if err := os.MkdirAll(dir, 0700); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(dir, "Foo.lean"), []byte("def foo := 1"), 0600); err != nil {
					t.Fatal(err)
				}
			}
			got, files, err := scanLeanTree(root, root, "test", "", "")
			if err != nil {
				t.Fatal(err)
			}
			if files != 1 || len(got) != 1 || got[0].SourcePath != "Foo.lean" || got[0].DeclName != "foo" {
				t.Fatalf("expected only root Foo.lean, got %d files and entries %+v", files, got)
			}
		})
	}
}
