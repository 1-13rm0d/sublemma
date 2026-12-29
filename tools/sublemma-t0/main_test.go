package main

import (
	"bytes"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

func TestCLIValidation(t *testing.T) {
	for _, args := range [][]string{
		nil,
		{"--query", "x", "--min-score", "NaN"},
		{"--query", "x", "--min-score", "+Inf"},
		{"--query", "x", "--min-score", "0"},
		{"--query", "x", "--budget", "-1s"},
		{"--query", "x", "--budget", "0"},
		{"--query", "x", "--lean-url", "file:///tmp"},
		{"--query", "x", "--lean-url", "http://"},
		{"--query", "x", "--lean-url", "https://x?y"},
		{"--statement", "-"},
	} {
		var b bytes.Buffer
		if run(append([]string{"--index", "../index.json"}, args...), strings.NewReader(strings.Repeat("x", 1<<20+1)), &b) == nil || b.Len() != 0 {
			t.Error(args)
		}
	}
}

func TestFiles(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "goal.lean")
	link := filepath.Join(dir, "link")
	dest := filepath.Join(dir, "result.json")
	idx := filepath.Join(dir, "index.json")
	data, err := os.ReadFile("../index.json")
	if err != nil {
		t.Fatal(err)
	}
	check := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	check(os.WriteFile(idx, data, 0600))
	check(os.WriteFile(src, []byte(goal), 0600))
	check(os.Symlink(src, link))
	check(os.Symlink(dir, link+"dir"))
	invoke := func(path, out string, force bool) error {
		var b bytes.Buffer
		args := []string{"--index", idx, "--statement", path, "--out", out}
		if force {
			args = append(args, "--force")
		}
		return run(args, strings.NewReader(""), &b)
	}
	for _, path := range []string{link, filepath.Join(link+"dir", "goal.lean"), dir} {
		if invoke(path, dest, true) == nil {
			t.Fatal(path)
		}
	}
	for _, out := range []string{src, idx, link} {
		if invoke(src, out, true) == nil {
			t.Fatal(out)
		}
	}
	check(invoke(src, dest, false))
	if invoke(src, dest, false) == nil {
		t.Fatal("clobbered")
	}
	check(os.Chmod(dest, 0600))
	check(invoke(src, dest, true))
	info, err := os.Stat(dest)
	check(err)
	if info.Mode().Perm() != 0600 {
		t.Fatal(info.Mode())
	}
	b, err := os.ReadFile(dest)
	check(err)
	var r result
	check(json.Unmarshal(b, &r))
	unresolved(t, r)
	for _, mode := range []os.FileMode{0, 0111, 0666, 0777} {
		check(os.Chmod(dest, mode))
		check(invoke(src, dest, true))
		info, err := os.Stat(dest)
		check(err)
		if info.Mode().Perm() != mode&0644 {
			t.Fatal(info.Mode())
		}
	}
	check(os.WriteFile(src, make([]byte, 1<<20+1), 0600))
	if invoke(src, dest, true) == nil {
		t.Fatal("oversize")
	}
}

func TestNativeDispatch(t *testing.T) {
	t.Setenv("SUBLEMMA_T0_SENTINEL", "secret")
	dir, err := filepath.Abs(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", dir)
	for _, tc := range []struct{ name, query, want string }{
		{"evolve-cex", "evolve-cex cap-set 2 3", "refuted_t0"},
		{"farkas-cert", "farkas-cert {}", "proved_t0"},
	} {
		script := `#!/bin/sh
[ -z "${SUBLEMMA_T0_SENTINEL+x}" ] || exit 2
[ "$LC_ALL" = C ] && [ . -ef "$TMPDIR" ] || exit 3
while [ $# -gt 1 ]; do
	case "$1" in
		-emit|-emit-lean)
			[ . -ef "${2%/*}" ] || exit 4
			printf "%s" "` + proof + `" > "$2"
			exit $?
			;;
	esac
	shift
done
exit 1
`
		if err := os.WriteFile(filepath.Join(dir, tc.name), []byte(script), 0700); err != nil {
			t.Fatal(err)
		}
		u := server(t, 200, `{"ok":true,"axioms":[]}`)
		var b bytes.Buffer
		err := run([]string{"--index", "../index.json", "--query", tc.query, "--lean-url", string(u)}, strings.NewReader(""), &b)
		var r result
		if err != nil || json.Unmarshal(b.Bytes(), &r) != nil || r.Verdict != tc.want {
			t.Fatal(err, b.String())
		}
	}
}

func TestCLIUnmatchedRemote(t *testing.T) {
	var requests atomic.Int32
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		requests.Add(1)
		w.WriteHeader(http.StatusInternalServerError)
	}))
	defer s.Close()
	var b bytes.Buffer
	start := time.Now()
	err := run([]string{"--index", "../index.json", "--statement", "-", "--lean-url", s.URL + "/"}, strings.NewReader(goal+" -- sorry"), &b)
	elapsed := time.Since(start)
	var r result
	if err != nil || json.Unmarshal(b.Bytes(), &r) != nil {
		t.Fatal(err, b.String())
	}
	unresolved(t, r)
	if r.Version != 1 || len(r.Matched) != 0 || len(r.Stages) == 0 || r.Stages[0].Name != "statement_audit" || r.Stages[0].Status != "passed" {
		t.Fatal(r)
	}
	if requests.Load() != 0 || r.Wall >= 50 || elapsed >= 500*time.Millisecond {
		t.Fatalf("requests=%d wall_ms=%d elapsed=%v result=%+v", requests.Load(), r.Wall, elapsed, r)
	}
}
