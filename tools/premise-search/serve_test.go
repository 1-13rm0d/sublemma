package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"sync"
	"testing"
	"time"
)

func serveFixture(t *testing.T) (string, searchHandler) {
	t.Helper()
	var entries []CatalogEntry
	for i := 0; i < 70; i++ {
		tc := defaultToolchain
		if i == 69 {
			tc = "leanprover/lean4:v4.33.1"
		}
		e := sampleEntry(fmt.Sprintf("prime%d", i), originMathlib4, tc, "Nat.Prime p → p > 1", []string{"Nat.Prime"})
		e.ProblemID = fmt.Sprintf("p%d", i)
		entries = append(entries, e)
	}
	path := filepath.Join(t.TempDir(), "test.idx")
	if err := SaveIndex(path, BuildIndex(entries, nil, BuildOptions{}), nil); err != nil {
		t.Fatal(err)
	}
	idx, err := LoadIndex(path)
	if err != nil {
		t.Fatal(err)
	}
	return path, searchHandler{idx, SearchQuery{ScanMode: "bmw", Toolchain: defaultToolchain, TopK: 10, TokenBudget: 100, AllowCrossToolchainSublemma: true, ExcludeProblemIDs: parseCSVSet("p0"), ExcludeSHA256s: parseCSVSet("sha-prime1")}}
}

func servePost(client *http.Client, url, body string) (queryResponse, error) {
	var q queryResponse
	res, err := client.Post(url+"/query", "application/json", strings.NewReader(body))
	if err != nil {
		return q, err
	}
	defer res.Body.Close()
	if res.StatusCode != 200 {
		return q, fmt.Errorf("POST: %s", res.Status)
	}
	err = json.NewDecoder(res.Body).Decode(&q)
	q.ElapsedMS = 0
	return q, err
}

func TestServeParity(t *testing.T) {
	path, h := serveFixture(t)
	srv := httptest.NewServer(h)
	defer srv.Close()
	for _, tc := range []struct{ extra, flags string }{
		{"", ""},
		{`,"scan_mode":"linear","top_k":4,"token_budget":0`, "-scan-mode linear -top-k 4 -token-budget 0"},
		{`,"scan_mode":"bmw","token_budget":50`, "-token-budget 50"},
		{`,"toolchain":"v4.33.1"`, "-toolchain v4.33.1"},
		{`,"exclude_problem_ids":["p10"],"exclude_sha256s":["sha-prime11"],"token_budget":0,"top_k":80`, "-exclude-problem-id p0,p10 -exclude-sha256 sha-prime1,sha-prime11 -token-budget 0 -top-k 80"},
	} {
		args := []string{"-index", path, "-query", "Nat.Prime", "-token-budget", "100", "-exclude-problem-id", "p0", "-exclude-sha256", "sha-prime1"}
		var buf bytes.Buffer
		if err := run(append(args, strings.Fields(tc.flags)...), nil, &buf, io.Discard); err != nil {
			t.Fatal(err)
		}
		var want queryResponse
		if err := json.Unmarshal(buf.Bytes(), &want); err != nil {
			t.Fatal(err)
		}
		want.ElapsedMS = 0
		want.ID = "x"
		got, err := servePost(srv.Client(), srv.URL, `{"id":"x","query":"Nat.Prime"`+tc.extra+"}")
		if err != nil || want.ResultCnt == 0 || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: err=%v got=%+v want=%+v", tc.flags, err, got, want)
		}
	}
}

func TestServeConcurrent(t *testing.T) {
	_, h := serveFixture(t)
	srv := httptest.NewServer(h)
	defer srv.Close()
	var wg sync.WaitGroup
	for i := range 20 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			body := fmt.Sprintf(`{"query":"Nat.Prime","id":"%d","scan_mode":"%s","exclude_problem_ids":["p%d"]}`, i, []string{"bmw", "linear"}[i%2], i)
			for range 5 {
				q, err := servePost(srv.Client(), srv.URL, body)
				if err != nil || q.ID != fmt.Sprint(i) || q.ResultCnt == 0 {
					t.Errorf("request %d: %+v %v", i, q, err)
					return
				}
				for _, hit := range q.Results {
					if hit.ProblemID == fmt.Sprintf("p%d", i) {
						t.Errorf("excluded hit %v", hit)
					}
				}
			}
		}()
	}
	wg.Wait()
}

func TestServeHTTP(t *testing.T) {
	_, h := serveFixture(t)
	h.defaults.ScanMode = "linear"
	check := func(method, path, body string, status int, allow string) string {
		t.Helper()
		w := httptest.NewRecorder()
		h.ServeHTTP(w, httptest.NewRequest(method, path, strings.NewReader(body)))
		if w.Code != status || w.Header().Get("Allow") != allow || w.Header().Get("Content-Type") != "application/json" || !json.Valid(w.Body.Bytes()) || (status >= 400 && !strings.Contains(w.Body.String(), `"error"`)) {
			t.Fatalf("%s %s %.80q: %d %s", method, path, body, w.Code, w.Body.String())
		}
		return w.Body.String()
	}
	var health map[string]any
	if err := json.Unmarshal([]byte(check("GET", "/healthz", "", 200, "")), &health); err != nil || !reflect.DeepEqual(health, map[string]any{"ok": true, "index_version": 3.0, "docs": 70.0, "scan_mode": "linear"}) {
		t.Fatal(health, err)
	}
	check("GET", "/other", "", 404, "")
	check("GET", "/query", "", 405, "POST")
	check("HEAD", "/healthz", "", 405, "GET")
	check("POST", "/query", strings.Repeat(" ", 1<<20+1), 413, "")
	for _, body := range []string{"{", "[]", "{}", `{"query":"x"}{}`, `{"query":"x","query":"y"}`, "{\"query\":\"\xff\"}"} {
		check("POST", "/query", body, 400, "")
	}
	for _, field := range []string{`"other":1`, `"id":null`, `"exclude_problem_ids":[null]`, `"top_k":0`, `"top_k":-1`, `"token_budget":-1`, `"scan_mode":"fast"`, `"scan_mode":""`, `"toolchain":"bad"`} {
		check("POST", "/query", `{"query":"x",`+field+"}", 400, "")
	}
}

func TestServeValidAddresses(t *testing.T) {
	for _, addr := range []string{
		"127.0.0.1:8788", "127.0.0.1:0", "[::1]:8788", "localhost:8788", "unix:/tmp/premise.sock",
	} {
		if err := validateServeAddr(addr); err != nil {
			t.Errorf("validateServeAddr(%q): %v", addr, err)
		}
	}
}

func TestServeRejectBeforeLoadIndex(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "missing.idx")
	const loopback = "--serve requires a loopback address"
	const socket = "expected a clean Unix socket path"
	for _, tc := range []struct{ addr, want string }{
		{"0.0.0.0:8788", loopback},
		{"[::]:8788", loopback},
		{":8788", loopback},
		{"192.168.1.5:8788", loopback},
		{"example.com:8788", loopback},
		{"127.0.0.1:", "invalid port \"\""},
		{"127.0.0.1:99999", "invalid port \"99999\""},
		{"", "missing port in address"},
		{"unix:", socket},
		{"unix:@abstract", socket},
		{"unix:a\x00b", socket},
		{"unix:a/../b", socket},
	} {
		err := run([]string{"-serve", tc.addr, "-index", missing}, nil, io.Discard, io.Discard)
		if err == nil || errors.Is(err, os.ErrNotExist) || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("-serve %q: got %v, want %q before index load", tc.addr, err, tc.want)
		}
	}
}

func TestServeReject(t *testing.T) {
	for _, addr := range []string{"0.0.0.0:8788", "[::]:8788", ":8788", "192.168.1.5:8788", "example.com:8788", "unix:", "unix:@abstract", "127.0.0.1:"} {
		if ln, err := listenLocal(addr); err == nil {
			ln.Close()
			t.Errorf("accepted %q", addr)
		}
	}
	for _, flag := range []string{"catalog", "templates-dir", "build-index", "query", "queries", "out"} {
		err := run([]string{"--serve", "127.0.0.1:0", "--index", "missing", "--" + flag, "x"}, nil, io.Discard, io.Discard)
		if err == nil || !strings.Contains(err.Error(), "--"+flag) {
			t.Errorf("%s: %v", flag, err)
		}
	}
	if err := run([]string{"--serve", "localhost:0"}, nil, io.Discard, io.Discard); err == nil {
		t.Error("accepted missing index")
	}
}

func TestServeShutdown(t *testing.T) {
	_, h := serveFixture(t)
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(dir, "s")
	for _, addr := range []string{"127.0.0.1:0", "localhost:0", "unix:" + path} {
		ln, err := listenLocal(addr)
		if err != nil {
			t.Fatal(err)
		}
		ctx, cancel := context.WithCancel(context.Background())
		defer cancel()
		done := make(chan error, 1)
		go func() { done <- runServer(ctx, ln, h.idx, h.defaults) }()
		client := &http.Client{Timeout: 3 * time.Second}
		url := "http://" + ln.Addr().String()
		if ln.Addr().Network() == "unix" {
			url = "http://localhost"
			client.Transport = &http.Transport{DialContext: func(ctx context.Context, _, _ string) (net.Conn, error) {
				return (&net.Dialer{}).DialContext(ctx, "unix", path)
			}}
		}
		q, err := servePost(client, url, `{"query":"Nat.Prime"}`)
		if err != nil || q.ResultCnt == 0 {
			t.Fatal(q, err)
		}
		cancel()
		select {
		case err := <-done:
			if err != nil {
				t.Fatal(err)
			}
		case <-time.After(6 * time.Second):
			t.Fatal("shutdown timed out")
		}
		if _, err := os.Lstat(path); !errors.Is(err, os.ErrNotExist) {
			t.Fatal("socket remains", err)
		}
	}
	if err := os.WriteFile(path, []byte("keep"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(path+"-missing", path+"-link"); err != nil {
		t.Fatal(err)
	}
	for _, p := range []string{path, path + "-link"} {
		if ln, err := listenLocal("unix:" + p); err == nil {
			ln.Close()
			t.Fatalf("accepted %s", p)
		}
		if _, err := os.Lstat(p); err != nil {
			t.Fatal(err)
		}
	}
}

func TestServeReplace(t *testing.T) {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(dir, "s")
	ln, err := listenLocal("unix:" + path)
	if err != nil {
		t.Fatal(err)
	}
	defer ln.Close()
	if err := os.Rename(path, path+".old"); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte("keep"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := ln.Close(); err != nil {
		t.Fatal(err)
	}
	if b, err := os.ReadFile(path); err != nil || string(b) != "keep" {
		t.Fatalf("replacement lost: %q %v", b, err)
	}
}
