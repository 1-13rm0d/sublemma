package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func sample() row {
	r := row{Module: "Demo", Decl: "yes", Tactic: "trivial", Before: []string{"⊢ True"}, After: []string{}, Constants: []string{}, Line: 1}
	r.Hash = r.hash()
	return r
}

func TestCanonicalDedup(t *testing.T) {
	a := sample()
	if a.Hash != "24d4ec9222c99f44c1152ecce14972c0dd78809ce6e656c75325dbb7dd02c1f9" {
		t.Fatal(a.Hash)
	}
	b, c, d := a, a, a
	b.Module = "Z"
	c.Col = 1
	d.Tactic = "exact True.intro"
	d.Hash = d.hash()
	d.Line = 2
	for _, input := range [][]row{{d, c, b, a}, {a, b, d, c}} {
		if got := dedup(input); !reflect.DeepEqual(got, []row{a, d}) {
			t.Fatal(got)
		}
	}
}

func TestMalformed(t *testing.T) {
	data, _ := json.Marshal(sample())
	good := string(data)
	if _, err := readRows(strings.NewReader(good), "", nil); err != nil {
		t.Fatal(err)
	}
	for _, pair := range [][2]string{
		{"{", `{"x":1,`}, {"{", `{"col":0,`}, {`"col":0,`, ""}, {`"col"`, `"Col"`},
		{`"Demo"`, `""`}, {`"yes"`, `""`}, {`"trivial"`, `""`}, {`["⊢ True"]`, "[]"},
		{`"goals_after":[]`, `"goals_after":null`}, {`"constants_used":[]`, `"constants_used":null`},
		{`"line":1`, `"line":-1`}, {`"col":0`, `"col":-1`}, {sample().Hash, strings.Repeat("0", 64)},
		{good, good + "\n" + good}, {good, good + "\n\n"},
	} {
		bad := strings.Replace(good, pair[0], pair[1], 1)
		if _, err := readRows(strings.NewReader(bad), "", nil); err == nil {
			t.Errorf("accepted %s", bad)
		}
	}
}

func fixture(t *testing.T, name, data string) string {
	t.Helper()
	dir, err := os.MkdirTemp(".", ".mine-")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := os.RemoveAll(dir); err != nil {
			t.Error(err)
		}
	})
	path := filepath.Join(dir, name)
	if err := os.WriteFile(path, []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
	return path
}

func TestBlocks(t *testing.T) {
	path := fixture(t, "block.json", `[{"problem_id":"bad","family":"Hold","module_prefix":"Math.Test"}]`)
	blocks, err := loadBlocks(path)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		mod, decl string
		blocked   bool
	}{
		{"Math.Test.Basic", "ok", true}, {"Other", "X.bad", true}, {"Other", "Hold.foo", true}, {"Math.Testing", "badger", false},
	} {
		r := sample()
		r.Module, r.Decl = tc.mod, tc.decl
		data, _ := json.Marshal(r)
		if _, err := parse(data, "", blocks); (err != nil) != tc.blocked {
			t.Errorf("%v: %v", tc, err)
		}
	}
	for _, bad := range []string{
		"null", "[]", `[{"family":"x"}]`,
		`[{"problem_id":"bad","family":"Hold","module_prefix":"Mathlib.Test."}]`,
		`[{"problem_id":".","family":"Hold","module_prefix":"Math.Test"}]`,
		`[{"problem_id":"bad","family":"A..B","module_prefix":"Math.Test"}]`,
	} {
		if _, err := loadBlocks(fixture(t, "block", bad)); err == nil {
			t.Error(bad)
		}
	}
}

func leanBinary(t *testing.T) string {
	t.Helper()
	lean := os.Getenv("SUBLEMMA_LEAN_BIN")
	if lean == "" {
		lean = "lean"
	}
	version, err := exec.Command(lean, "--version").CombinedOutput()
	if err != nil || !bytes.Contains(version, []byte("version 4.35.0-rc2,")) {
		if os.Getenv("SUBLEMMA_REQUIRE_LEAN_CORE") == "1" {
			t.Fatalf("%s: %v", version, err)
		}
		t.Skip("Lean 4.35.0-rc2 unavailable")
	}
	return lean
}

func TestLean(t *testing.T) {
	lean := leanBinary(t)
	src := fixture(t, "Smoke.lean", "theorem demo (n : Nat) : n + 0 = n := by exact Nat.add_zero n\n")
	out, reportPath := src+".jsonl", src+".json"
	args := []string{"extract", "-lean-bin", lean, "-files", src, "-out", out, "-report", reportPath}
	if err := run(args); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"validate", "-in", out, "-json"}); err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(out)
	if err != nil {
		t.Fatal(err)
	}
	rows, err := readRows(bytes.NewReader(data), "", nil)
	if err != nil || !slices.ContainsFunc(rows, func(r row) bool {
		return r.Module == "Smoke" && r.Decl == "demo" && r.Tactic == "exact Nat.add_zero n" && r.Line == 1 && r.Col == 41 && strings.Contains(r.Before[0], "⊢ n + 0 = n") && len(r.After) == 0 && slices.Contains(r.Constants, "Nat.add_zero")
	}) {
		t.Fatalf("%s: %v", data, err)
	}
	var rep report
	raw, err := os.ReadFile(reportPath)
	if err != nil || json.Unmarshal(raw, &rep) != nil || rep.Total.Hash != digest(data) || rep.Total.Count != len(rows) || rep.Total.Raw < len(rows) {
		t.Fatalf("%s: %v", raw, err)
	}
	block := fixture(t, "block.json", `[{"problem_id":"demo","family":"Other","module_prefix":"Other"}]`)
	if err := run(append(args, "-blocklist", block)); err == nil || !strings.Contains(err.Error(), "blocked") {
		t.Fatalf("expected contamination error, got %v", err)
	}
}

func TestSourceNames(t *testing.T) {
	lake := t.TempDir()
	dir := filepath.Join(lake, ".lake", "packages", "mathlib", "A")
	if err := os.MkdirAll(dir, 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "B.lean"), nil, 0600); err != nil {
		t.Fatal(err)
	}
	for _, mod := range []string{"", ".Foo", "Foo.", "A..B", "A.B"} {
		for _, c := range []config{
			{modules: []string{mod}, lake: lake},
			{files: []string{fixture(t, mod+".lean", "")}},
		} {
			c.out, c.timeout = filepath.Join(t.TempDir(), "out"), 1
			_, err := c.sources(nil)
			if (err == nil) != (mod == "A.B") || (err != nil && !strings.HasPrefix(err.Error(), "invalid ")) {
				t.Errorf("modules %q files %q: %v", c.modules, c.files, err)
			}
		}
	}
}

func TestPeakRSSBeforeStart(t *testing.T) {
	if got := peakRSS(&exec.Cmd{}); got != 0 {
		t.Errorf("peak RSS before start = %d, want 0", got)
	}
}

func TestJobsParity(t *testing.T) {
	lean := leanBinary(t)
	files := []string{
		fixture(t, "Z.lean", "theorem duplicate : True := by trivial\n"),
		fixture(t, "B.lean", "theorem second (n : Nat) : n = n := by rfl\n"),
		fixture(t, "A.lean", "theorem first : True := by trivial\n"),
	}
	type summary struct {
		module, hash string
		count        int
	}
	extract := func(jobs string) ([]byte, []summary) {
		t.Helper()
		out := files[0] + jobs + ".jsonl"
		if err := run([]string{"extract", "-lean-bin", lean, "-files", strings.Join(files, ","), "-jobs", jobs, "-out", out, "-report", out + ".json"}); err != nil {
			t.Fatal(err)
		}
		data, err := os.ReadFile(out)
		if err != nil {
			t.Fatal(err)
		}
		raw, err := os.ReadFile(out + ".json")
		if err != nil {
			t.Fatal(err)
		}
		var rep report
		if err := json.Unmarshal(raw, &rep); err != nil {
			t.Fatal(err)
		}
		var modules []summary
		for _, m := range rep.Modules {
			modules = append(modules, summary{m.Module, m.Hash, m.Count})
		}
		if len(modules) != 3 || modules[0].module != "A" || modules[1].module != "B" ||
			modules[0].count == 0 || modules[1].count == 0 || modules[2] != (summary{"Z", digest(nil), 0}) ||
			rep.Total.Count != bytes.Count(data, []byte("\n")) || rep.Total.Hash != digest(data) {
			t.Fatalf("jobs %s: %s", jobs, raw)
		}
		return data, modules
	}
	want, serial := extract("1")
	got, parallel := extract("4")
	if !bytes.Equal(got, want) || !slices.Equal(parallel, serial) {
		t.Fatalf("serial %v\n%sparallel %v\n%s", serial, want, parallel, got)
	}
}

func TestInvalidJobs(t *testing.T) {
	for _, jobs := range []string{"0", "-1", "65", "999"} {
		err := run([]string{"extract", "-jobs", jobs})
		if err == nil || !strings.Contains(err.Error(), "-jobs must be between 1 and 64") {
			t.Errorf("-jobs %s: %v", jobs, err)
		}
	}
}

func TestJobsCancel(t *testing.T) {
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("requires sh")
	}
	// The last module emits a blocked raw row only once all siblings are running.
	lean := fixture(t, "lean", `#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$4" != Z ]; then
	echo $$ > "$4.pid"
	exec sleep 30
fi
for mod in A B C; do
	while [ ! -s "$mod.pid" ]; do sleep 0.01; done
done
echo '{"module":"Z","decl_name":"bad","tactic":"trivial","goals_before":["True"],"goals_after":[],"constants_used":[],"line":1,"col":0}'
`)
	if err := os.Chmod(lean, 0700); err != nil {
		t.Fatal(err)
	}
	block := fixture(t, "block.json", `[{"problem_id":"bad","family":"Hold","module_prefix":"Other"}]`)
	var files []string
	for _, mod := range []string{"A", "B", "C", "Z"} {
		files = append(files, fixture(t, mod+".lean", ""))
	}
	out := lean + ".jsonl"
	err := run([]string{"extract", "-lean-bin", lean, "-files", strings.Join(files, ","), "-jobs", "4", "-timeout", "5s", "-blocklist", block, "-out", out, "-report", out + ".json"})
	if err == nil || !strings.Contains(err.Error(), "Z: line 1: blocked") {
		t.Fatalf("expected original contamination error, got %v", err)
	}
	for _, path := range []string{out, out + ".json"} {
		if _, err := os.Lstat(path); !os.IsNotExist(err) {
			t.Errorf("%s should be absent: %v", path, err)
		}
	}
	for _, mod := range []string{"A", "B", "C"} {
		pid, err := os.ReadFile(filepath.Join(filepath.Dir(lean), mod+".pid"))
		if err != nil {
			t.Fatal(err)
		}
		if exec.Command("sh", "-c", `kill -0 "$1"`, "check", strings.TrimSpace(string(pid))).Run() == nil {
			t.Errorf("%s still running", mod)
		}
	}
}
