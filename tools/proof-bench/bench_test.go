package main

import (
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
)

func put(t *testing.T, path, s string) string {
	t.Helper()
	if err := os.WriteFile(path, []byte(s), 0600); err != nil {
		t.Fatal(err)
	}
	return path
}

func wantExit(t *testing.T, want int, args ...string) {
	t.Helper()
	if got := cli(args); got != want {
		t.Fatalf("%v: exit %d want %d", args, got, want)
	}
}

const candidate = `{"task_id":"a","statement":"theorem foo : True","family":"alpha","module_prefix":"A"}`
const negative = `{"problem_id":"b","goal_statement":"False","failed_code":"import B\ntheorem beta : False := by sorry","repaired_code":"import B"}`

func TestOverlap(t *testing.T) {
	dir := t.TempDir()
	a := put(t, dir+"/a", candidate)
	b := dir + "/b"
	for _, tc := range []struct{ axis, from, to string }{
		{"task_id", `"b"`, `"a"`},
		{"statement_sha256", `"False"`, `"theorem /- a /- nested -/ -/ foo -- line\n :   True"`},
		{"family", "beta", "alpha"},
		{"module_prefix", "import B", "import A"},
		{"", "beta", "gamma"},
	} {
		put(t, b, "["+strings.ReplaceAll(negative, tc.from, tc.to)+"]")
		ts, err := collect([]string{a})
		if err != nil {
			t.Fatal(err)
		}
		other, err := collect([]string{b})
		if err != nil {
			t.Fatal(err)
		}
		hits := compare(ts, other)
		want := 0
		if tc.axis != "" {
			want = 1
			if len(hits) != 1 || hits[0].Axis != tc.axis {
				t.Fatalf("%s: %v", tc.axis, hits)
			}
		}
		wantExit(t, want, "check-leak", "-targets", a, "-exclude-jsonl", b, "-json")
		wantExit(t, want, "seal", "-allow-small", "-candidates", a, "-exclude-jsonl", b, "-out-manifest", dir+"/m")
	}
	put(t, b, negative)
	wantExit(t, 1, "seal", "-allow-small", "-candidates", a+","+a, "-exclude-jsonl", b, "-out-manifest", dir+"/m")
	wantExit(t, 2, "seal", "-candidates", a, "-exclude-jsonl", b, "-out-manifest", dir+"/m")
	wantExit(t, 2, "check-leak", "-targets", a, "-exclude-jsonl", put(t, b, `{"problem_id":"b"}`))
	wantExit(t, 2, "check-leak", "-targets", a)
}

func TestCheckLeakCounts(t *testing.T) {
	_, block := fixture(t, 1) // t000, theorem f0 : True, family f0, module M0
	for _, tc := range []struct {
		name, id, statement, family, prefix string
		exit, blocked, intra                int
	}{
		{"clean", "c", "True", "gamma", "C", 0, 0, 0},
		{"shared family", "c", "True", "alpha", "C", 0, 0, 1},
		{"shared module", "c", "True", "gamma", "A", 0, 0, 1},
		{"shared both", "c", "True", "alpha", "A", 0, 0, 2},
		{"task_id", "t000", "True", "gamma", "C", 1, 1, 0},
		{"statement_sha256", "c", "theorem /- note -/ f0 :   True := by", "gamma", "C", 1, 1, 0},
		{"family", "c", "True", "f0", "C", 1, 1, 0},
		{"module_prefix", "c", "True", "gamma", "M0", 1, 1, 0},
		{"mixed", "t000", "theorem f0 : True", "alpha", "C", 1, 2, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			second, err := json.Marshal(task{ID: tc.id, Statement: tc.statement, Family: tc.family, Prefix: tc.prefix})
			if err != nil {
				t.Fatal(err)
			}
			targets := put(t, dir+"/targets", candidate+"\n"+string(second))
			args := []string{"check-leak", "-targets", targets, "-exclude-jsonl", block}
			wantExit(t, tc.exit, args...)
			checkLeakJSON(t, args, tc.exit, tc.blocked, tc.intra)
		})
	}
}

func checkLeakJSON(t *testing.T, args []string, exit, blocked, intra int) {
	t.Helper()
	dir := t.TempDir()
	out, err := os.Create(dir + "/report")
	if err != nil {
		t.Fatal(err)
	}
	func() {
		prev := os.Stdout
		os.Stdout = out
		defer func() { os.Stdout = prev }()
		wantExit(t, exit, append(args, "-json")...)
	}()
	if err := out.Close(); err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(out.Name())
	if err != nil {
		t.Fatal(err)
	}
	var report struct {
		Blocked *int  `json:"blocklist_overlap"`
		Intra   *int  `json:"intra_target_overlap"`
		Overlap int   `json:"overlap"`
		Matches []hit `json:"matches"`
	}
	if err := json.Unmarshal(data, &report); err != nil {
		t.Fatal(err)
	}
	if report.Blocked == nil || *report.Blocked != blocked ||
		report.Intra == nil || *report.Intra != intra ||
		report.Overlap != blocked+intra || len(report.Matches) != report.Overlap {
		t.Fatalf("want blocklist=%d intra=%d, got %s", blocked, intra, data)
	}
}

func fixture(t *testing.T, n int) (string, string) {
	t.Helper()
	dir := t.TempDir()
	lines := make([]string, n)
	for i := range lines {
		lines[i] = fmt.Sprintf(`{"problem_id":"t%03d","statement":"theorem f%d : True","module_prefix":"M%d","stratum":"s%d"}`, i, i, i, i%3)
	}
	path := dir + "/manifest"
	for i := 0; i < 2; i++ {
		a := put(t, dir+"/input", strings.Join(lines, "\n"))
		b := put(t, dir+"/exclude", negative)
		wantExit(t, 0, "seal", "-allow-small", "-candidates", a, "-exclude-jsonl", b, "-out-manifest", path+fmt.Sprint(i), "-out-blocklist", dir+"/block")
		slices.Reverse(lines)
	}
	first, _ := os.ReadFile(path + "0")
	second, _ := os.ReadFile(path + "1")
	if string(first) != string(second) {
		t.Fatal("unstable selection")
	}
	return path + "0", dir + "/block"
}

func TestManifest(t *testing.T) {
	path, block := fixture(t, 351)
	m, err := loadManifest(path)
	if err != nil {
		t.Fatal(err)
	}
	if len(m.Tasks) != 350 || len(m.Canary) != 24 {
		t.Fatal("wrong sizes")
	}
	counts := map[string]int{}
	for _, id := range m.Canary {
		for _, task := range m.Tasks {
			if id == task.ID {
				counts[task.Stratum]++
			}
		}
	}
	if len(counts) != 3 || counts["s0"] != 8 || counts["s1"] != 8 {
		t.Fatal(counts)
	}
	for _, p := range []string{block, path} {
		wantExit(t, 1, "check-leak", "-targets", put(t, t.TempDir()+"/a", strings.Replace(candidate, "foo", "f0", 1)), "-exclude-jsonl", p)
	}
	b, _ := os.ReadFile(path)
	put(t, path, strings.Replace(string(b), "M0", "altered", 1))
	if _, err := loadManifest(path); err == nil {
		t.Fatal("tampered manifest")
	}
}

func good() attempt {
	return attempt{ID: "a", Shot: 1, Tier: "tier1", Toolchain: "lean", Apply: true, Check: true, Cert: true, Clean: true, Axioms: []string{"Quot.sound", "propext", "Classical.choice"}, GPU: 1, CPU: 1, CertEnergy: 1, Hash: digest("a")}
}

func TestScore(t *testing.T) {
	a := good()
	b := a
	b.ID = "b"
	b.Cert = false
	b.Axioms = []string{"sorryAx"}
	b.Clean = false
	c := b
	c.Shot = 2
	c.Apply = false
	c.Check = false
	r, err := summarize([]attempt{a, b, c}, nil)
	if err != nil || r.Apply != 1 || r.Pass1 != .5 || r.Pass4 != .5 || r.Pass != .5 || r.Axioms != 2 || r.Forbidden != 2 || r.Total != 9 || *r.Wh != 7.5 || *r.Observed != 9 || *r.Efficiency != 1.0/9 || r.Dup != 1.0/3 {
		t.Fatal(r, err)
	}
	r, err = summarize([]attempt{b}, nil)
	if err != nil || r.Wh != nil || r.Observed != nil || *r.Efficiency != 0 {
		t.Fatal(r, err)
	}
	a.CPU = 0
	a.GPU = 0
	a.CertEnergy = 0
	a.Shot = 4
	r, err = summarize([]attempt{a}, []task{{ID: "a"}, {ID: "b"}})
	if err != nil || r.Pass1 != 0 || r.Pass4 != .5 || r.Efficiency != nil || *r.Wh != 0 {
		t.Fatal(r, err)
	}
	a.Shot = 5
	r, err = summarize([]attempt{a}, nil)
	if err != nil || r.Pass4 != 0 || r.Pass != 1 {
		t.Fatal(r, err)
	}
	if _, err := summarize([]attempt{a, a}, nil); err == nil {
		t.Fatal("duplicate shot")
	}
	if _, err := summarize([]attempt{a}, []task{{ID: "b"}}); err == nil {
		t.Fatal("unknown task")
	}
}

func TestParse(t *testing.T) {
	raw, _ := json.Marshal(good())
	if _, err := parseAttempt(raw); err != nil {
		t.Fatal(err)
	}
	var obj map[string]json.RawMessage
	json.Unmarshal(raw, &obj)
	for k, v := range obj {
		if k == "candidate_sha256" || k == "certify_energy_wh" {
			continue
		}
		delete(obj, k)
		b, _ := json.Marshal(obj)
		if _, err := parseAttempt(b); err == nil {
			t.Errorf("missing %s", k)
		}
		obj[k] = v
	}
	for _, prefix := range []string{`{"x":1,`, `{"shot_idx":3,`, `{"SHOT_IDX":2,`, `{` + "!"} {
		if _, err := parseAttempt(append([]byte(prefix), raw[1:]...)); err == nil {
			t.Errorf("accepted %s", prefix)
		}
	}
	for k, values := range map[string][]string{
		"shot_idx": {"0", "-1", "true", "1.5"}, "check_ok": {"false"}, "apply_ok": {"false"}, "forbidden_constants_ok": {"false"},
		"axioms": {"null", "[null]", `["sorryAx"]`}, "wall_ms": {"-1", "1e99"}, "gpu_energy_wh": {"NaN", "Inf", "1e500", "-1", "null"}, "api_cost_usd": {"-1"}, "cpu_energy_wh": {"-1"}, "prompt_tokens": {"-1"}, "completion_tokens": {"-1"}, "certify_energy_wh": {"-1"}, "candidate_sha256": {`"bad"`},
	} {
		for _, v := range values {
			key := `"` + k + `":`
			line := strings.Replace(string(raw), key+string(obj[k]), key+v, 1)
			if _, err := parseAttempt([]byte(line)); err == nil {
				t.Errorf("accepted %s=%s", k, v)
			}
		}
	}
}

func TestRun(t *testing.T) {
	path, _ := fixture(t, 1)
	out := t.TempDir() + "/attempts"
	t.Setenv("BENCH_TOKEN", "test")
	var calls atomic.Int32
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		calls.Add(1)
		var data map[string]any
		if err := json.NewDecoder(r.Body).Decode(&data); err != nil || r.Method != "POST" {
			t.Error(err)
		}
		switch r.URL.Path {
		case "/v1/chat/completions":
			if len(data) != 4 || data["messages"] == nil || data["max_tokens"] != 512.0 || data["temperature"] != 0.0 || data["model"] != "m" || r.Header.Get("Authorization") != "Bearer test" {
				t.Error(data)
			}
			fmt.Fprint(w, `{"choices":[{"message":{"content":"by trivial"}}],"usage":{"prompt_tokens":6,"completion_tokens":2}}`)
		case "/check", "/certify":
			if r.Header.Get("Authorization") != "" || data["target_decl"] != "f0" || data["lean_code"] != "theorem f0 : True := by trivial" {
				t.Error(data)
			}
			fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
		default:
			t.Error(r.URL.Path)
		}
	}))
	defer server.Close()
	args := []string{"run", "-manifest", path, "-endpoint", server.URL + "/v1", "-model", "m", "-lean-url", server.URL, "-api-key-env", "BENCH_TOKEN", "-canary-only", "-shots", "1", "-out-attempts", out}
	wantExit(t, 0, append(args, "-dry-run")...)
	if calls.Load() != 0 {
		t.Fatal("dry run made requests")
	}
	wantExit(t, 0, args...)
	if calls.Load() != 3 {
		t.Fatal(calls.Load())
	}
	b, err := os.ReadFile(out)
	if err != nil {
		t.Fatal(err)
	}
	a, err := parseAttempt(b)
	if err != nil || !a.Cert || a.Prompt != 6 || a.Completion != 2 {
		t.Fatal(a, err)
	}
	wantExit(t, 0, "score", "-attempts", out, "-manifest", path, "-json")
	wantExit(t, 2, args...)
	for _, url := range []string{"http://example.org", "http://localhost.evil", "http://localhost@evil", "http://0.0.0.0", "file:///etc", "https://"} {
		for _, flag := range []string{"-lean-url", "-endpoint"} {
			wantExit(t, 2, append(args, flag, url, "-dry-run")...)
		}
	}
}

func TestHoldout(t *testing.T) {
	_, block := fixture(t, 2)
	b, err := os.ReadFile(block)
	if err != nil {
		t.Fatal(err)
	}
	var entries []map[string]any
	if err := json.Unmarshal(b, &entries); err != nil || len(entries) != 2 || entries[0]["problem_id"] != "t000" || entries[0]["statement"] != nil {
		t.Fatalf("export-sft holdout: %s", b)
	}
	for _, k := range []string{"statement_sha256", "module_prefix", "family"} {
		if entries[0][k] == nil {
			t.Error(k)
		}
	}
}

func TestAmbiguousRows(t *testing.T) {
	for _, bad := range []string{
		`{"task_id":"a","statement":"False","goal_statement":"True"}`,
		`{"task_id":"a","statement":"False","TASK_ID":"b"}`,
		`{"task_id":"a","statement":"False","statement_sha256":"bad"}`,
		`{"task_id":"a","statement":"False","problem_id":"b"}`,
	} {
		if _, err := source([]byte(bad)); err == nil {
			t.Errorf("accepted %s", bad)
		}
	}
}

func TestAttemptBoundaries(t *testing.T) {
	b, _ := json.Marshal(good())
	for _, pair := range [][2]string{{digest("a"), ""}, {`"cpu_energy_wh":1`, `"cpu_energy_wh":-1e-500`}} {
		if _, err := parseAttempt([]byte(strings.Replace(string(b), pair[0], pair[1], 1))); err == nil {
			t.Error("accepted", pair)
		}
	}
	for mask := 0; mask < 32; mask++ {
		a := good()
		a.Apply = mask&1 != 0
		a.Check = mask&2 != 0
		a.Cert = mask&4 != 0
		a.Clean = mask&8 != 0
		if mask&16 == 0 {
			a.Axioms = []string{"custom"}
		}
		want := (!a.Check || a.Apply) && (!a.Cert || mask == 31)
		if (a.validate() == nil) != want {
			t.Error(mask)
		}
	}
}

func TestSFTHeader(t *testing.T) {
	const sft = `{"problem_id":"p1","goal_statement":"","failed_code":"theorem foo : True := by sorry","repaired_code":"theorem foo : True := by trivial"}`
	dir := t.TempDir()
	wantExit(t, 1, "check-leak", "-targets", put(t, dir+"/target", candidate), "-exclude-jsonl", put(t, dir+"/train", sft))
	for _, tc := range []struct{ raw, header string }{
		{sft, "theorem foo : True"},
		{`{"problem_id":"p2","failed_code":"broken","repaired_code":"import Mathlib\nnamespace X\nlemma bar (n : Nat := 1) : \":=\" = \":=\" := by rfl"}`, "import Mathlib\nnamespace X\nlemma bar (n : Nat := 1) : \":=\" = \":=\""},
	} {
		ts, err := source([]byte(tc.raw))
		if err != nil || len(ts) != 1 || ts[0].Statement != tc.header || ts[0].Hash != digest(normalized(tc.header)) {
			t.Errorf("%v %v", ts, err)
		}
	}
	if _, err := source([]byte(`{"problem_id":"x","failed_code":"-- theorem foo : True := by sorry","repaired_code":"import Mathlib"}`)); err == nil {
		t.Fatal("accepted missing header")
	}
}

func TestImports(t *testing.T) {
	for _, lib := range []string{"Mathlib", "Lean", "Init", "Std", "Batteries"} {
		rows, err := source([]byte(fmt.Sprintf(`[{"task_id":"A.a","statement":"import %[1]s\ntheorem a : True"},{"task_id":"B.b","statement":"import %[1]s\nlemma b : True"},{"task_id":"C.c","statement":"import %[1]s.Data\nimport %[1]sExtra\nlemma c : True"}]`, lib)))
		if err != nil || len(rows) != 3 || len(compare(rows, nil)) != 0 || rows[0].Prefix != "A" || rows[2].Prefix != lib+"Extra" {
			t.Errorf("%s: %v %v", lib, rows, err)
		}
	}
}

func TestBlankJSONL(t *testing.T) {
	ts, err := source([]byte(candidate + "\n\n \t\r\n" + negative))
	if err != nil || len(ts) != 2 {
		t.Fatal(ts, err)
	}
}

func TestPinnedWhitespace(t *testing.T) {
	for _, field := range []string{"id", "prefix", "family"} {
		a, err := (row{Problem: "x", Goal: "theorem x : True"}).canonical()
		if err != nil {
			t.Fatal(err)
		}
		switch field {
		case "id":
			a.ID = " \t"
		case "prefix":
			a.Prefix = " \t"
		case "family":
			a.Family = " \t"
		}
		m := manifest{Tasks: []task{a}, Canary: []string{a.ID}}
		m.Pin = m.hash()
		b, _ := json.Marshal(m)
		if _, err := pinned(b); err == nil {
			t.Error(field)
		}
	}
}

func TestRunCertifyFailure(t *testing.T) {
	path, _ := fixture(t, 2)
	out := t.TempDir() + "/rows"
	var calls atomic.Int32
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/v1/chat/completions":
			fmt.Fprint(w, `{"choices":[{"message":{"content":"by trivial"}}]}`)
		case "/check":
			fmt.Fprint(w, `{"ok":true}`)
		case "/certify":
			if calls.Add(1) == 1 {
				w.WriteHeader(422)
				fmt.Fprint(w, `{"ok":false,"axioms":[]}`)
				return
			}
			fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
		}
	}))
	defer server.Close()
	wantExit(t, 0, "run", "-manifest", path, "-endpoint", server.URL, "-lean-url", server.URL, "-model", "m", "-shots", "2", "-out-attempts", out)
	b, err := os.ReadFile(out)
	lines := strings.Split(strings.TrimSpace(string(b)), "\n")
	if err != nil || len(lines) != 4 {
		t.Fatal(lines, err)
	}
	for i, line := range lines {
		a, err := parseAttempt([]byte(line))
		if err != nil || a.Cert != (i != 0) || i == 0 && a.Error != "certify" {
			t.Fatal(a, err)
		}
	}
}

func TestRunWorkerErrors(t *testing.T) {
	const failed = `{"ok":false,"axioms":[]}`
	for _, tc := range []struct {
		status int
		body   string
	}{
		{400, failed}, {500, failed}, {503, failed}, {504, failed},
		{422, "{"}, {422, `{"ok":true,"axioms":[]}`}, {422, `{"ok":false}`}, {422, failed},
	} {
		s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.WriteHeader(tc.status)
			fmt.Fprint(w, tc.body)
		}))
		var v verdict
		r := runner{lean: s.URL}
		path := "/certify"
		if tc.status == 422 && tc.body == failed {
			path = "/check"
		}
		if err := r.post(s.URL+path, "", nil, &v); err == nil {
			t.Error(tc)
		}
		s.Close()
	}
}

func TestRunHeadersAndConstants(t *testing.T) {
	const base = "theorem foo : True"
	for _, tc := range []struct {
		suffix, body, code, constant, flag string
		clean                              bool
	}{
		{"", "by trivial", " := by trivial", "Badger", "true", true},
		{" :=", "by trivial", " := by trivial", "Bad", "", false},
		{" := by", "trivial", " := by\n  trivial", "Bad.x.y", "true", false},
		{" := \n\tby ", "trivial", " := by\n  trivial", "Good", "false", false},
		{" :=by", "trivial", " := by\n  trivial", "Good", "true", true},
	} {
		t.Run(tc.suffix+tc.constant, func(t *testing.T) {
			a, err := (row{Problem: "x", Goal: base + tc.suffix}).canonical()
			if err != nil || a.Hash != digest(base) {
				t.Error(a, err)
			}
			a.Toolchain = ""
			a.Forbidden = []string{"Bad"}
			s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				switch r.URL.Path {
				case "/chat":
					fmt.Fprintf(w, `{"choices":[{"message":{"content":%q}}]}`, tc.body)
				case "/check":
					var req map[string]any
					if err := json.NewDecoder(r.Body).Decode(&req); err != nil || req["lean_code"] != base+tc.code || req["toolchain"] != nil {
						t.Error(req, err)
					}
					check := map[string]any{"ok": true, "constants_used": []string{tc.constant}, "diagnostics": []string{}}
					if tc.flag != "" {
						check["forbidden_constants_ok"] = tc.flag == "true"
					}
					if err := json.NewEncoder(w).Encode(check); err != nil {
						t.Error(err)
					}
				case "/certify":
					fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
				}
			}))
			defer s.Close()
			r := runner{chat: s.URL + "/chat", lean: s.URL}
			got, err := r.try(a, 1, 0)
			if err != nil || got.Toolchain != "unspecified" || got.Clean != tc.clean || got.Cert != tc.clean {
				t.Error(got, err)
			}
		})
	}
}

func TestSealImportPrefixes(t *testing.T) {
	dir := t.TempDir()
	cases := []struct {
		header string
		keep   bool
	}{
		{"import FormalConjectures.ErdosProblems.P1\nimport FormalConjectures.ErdosProblems.«697»", false},
		{"public import FormalConjectures.X", false},
		{"private import Definitions.Y", false},
		{"meta import OMAStatements.Z", false},
		{"import all Theorems.W", false},
		{"import MathlibExtra.Foo", false},
		{"import Mathlib\npublic meta import all FormalConjectures.«697»\nprivate meta import Definitions.X", false},
		{"public import Mathlib", true},
		{"import Mathlib.Data.Nat.Basic", true},
		{"import Sublemma.Algebra.SturmSign", true},
		{"private meta import all Init.Core", true},
		{"-- import FormalConjectures.X\n/- /- nested -/\nimport FormalConjectures.X\n-/", true},
		{"def s := \"first\nimport FormalConjectures.X\nlast\"", true},
	}
	var pool []task
	var want []string
	for i, c := range cases {
		id := fmt.Sprintf("t%02d", i)
		pool = append(pool, task{ID: id, Statement: c.header + "\ntheorem " + id + " : True", Family: id, Prefix: id})
		if c.keep {
			want = append(want, id)
		}
	}
	b, _ := json.Marshal(pool)
	path := dir + "/suite"
	args := []string{"seal", "-allow-small", "-candidates", put(t, dir+"/pool", string(b)), "-exclude-jsonl", put(t, dir+"/ex", negative), "-out-manifest", path}
	for _, extra := range [][]string{nil, {"-allow-import-prefixes="}} {
		wantExit(t, 0, append(args, extra...)...)
		m, err := loadManifest(path)
		raw, _ := os.ReadFile(path)
		if err != nil || len(m.Tasks) != len(pool) || strings.Contains(string(raw), "seal_metadata") {
			t.Fatal(err, string(raw))
		}
	}
	for _, value := range []string{"Mathlib,,Init", " ", ",Init", "Mathlib, "} {
		wantExit(t, 2, append(args, "-allow-import-prefixes", value)...)
	}
	// Overlap with a rejected candidate must not block sealing.
	b, _ = json.Marshal(pool[0])
	put(t, dir+"/ex", string(b))
	wantExit(t, 0, append(args, "-allow-import-prefixes", " Mathlib,Init, Mathlib,Sublemma ")...)
	m, err := loadManifest(path)
	if err != nil || m.SealMetadata == nil {
		t.Fatal(err, m)
	}
	var got []string
	for _, task := range m.Tasks {
		got = append(got, task.ID)
	}
	s := m.SealMetadata
	if !slices.Equal(got, want) || !slices.Equal(s.Allow, []string{"Mathlib", "Init", "Sublemma"}) || s.Excluded != 7 ||
		!slices.Equal(s.Top, []prefixCount{{"FormalConjectures", 3}, {"Definitions", 2}, {"MathlibExtra", 1}, {"OMAStatements", 1}, {"Theorems", 1}}) {
		t.Fatal(got, s)
	}
	s.Allow = append(s.Allow, "Other")
	b, _ = json.Marshal(m)
	if _, err := pinned(b); err == nil {
		t.Fatal("metadata outside pin")
	}
	for i, mutate := range []func(*sealMetadata){
		func(s *sealMetadata) { s.Excluded = -1 },
		func(s *sealMetadata) { s.Top[0].Prefix = " " },
		func(s *sealMetadata) { s.Top[0].Count = 0 },
		func(s *sealMetadata) { s.Allow[0] = "" },
		func(s *sealMetadata) { s.Allow = []string{"Init"} },
	} {
		m, err := loadManifest(path)
		if err != nil {
			t.Fatal(err)
		}
		mutate(m.SealMetadata)
		m.Pin = m.hash()
		b, _ := json.Marshal(m)
		if _, err := pinned(b); err == nil {
			t.Errorf("accepted repinned invalid metadata %d", i)
		}
	}
}

const missingObject = "object file '/.../697.olean' of module FormalConjectures.ErdosProblems.«697» does not exist"

func TestScoreMissingOlean(t *testing.T) {
	for _, tc := range []struct{ class, message string }{
		{missingOlean, ""}, {missingObject, ""}, {"check", strings.ToUpper(missingObject)}, {"", "Unknown Module Prefix 'Foo'"},
	} {
		bad := good()
		bad.Check, bad.Cert = false, false
		bad.Error, bad.ErrorMessage = tc.class, tc.message
		bad.ID = "bad"
		raw, _ := json.Marshal(bad)
		bad, err := parseAttempt(raw)
		if err != nil {
			t.Fatal(err)
		}
		r, err := summarize([]attempt{bad}, nil)
		if err != nil || r.ValidEvaluatedTasks != 0 || r.InfraMissingOlean != 1 || r.Total != 0 || r.Wh != nil || r.Efficiency != nil || r.Observed != nil || r.Apply != 0 || r.Pass1 != 0 || r.Pass4 != 0 || r.Pass != 0 {
			t.Fatal(tc, r, err)
		}
		model := bad
		model.ID, model.Error, model.ErrorMessage, model.Apply = "model", "check", "unknown identifier", false
		other := model
		other.ID, other.Shot, other.Clean, other.Axioms = "bad", 2, false, []string{"sorryAx"}
		r, err = summarize([]attempt{other, good(), model, bad}, nil)
		if err != nil || r.Tasks != 3 || r.Attempts != 4 || r.InfraMissingOlean != 1 || r.InfraMissingOleanAttempts != 1 || r.ValidEvaluatedTasks != 2 ||
			r.Apply != .5 || r.Pass1 != .5 || r.Pass4 != .5 || r.Pass != .5 || r.Total != 6 || *r.Wh != 5 || *r.Observed != 6 || *r.Efficiency != 1.0/6 || r.Dup != 0 || r.Forbidden != 0 || r.Axioms != 0 {
			t.Fatal(tc, r, err)
		}
		retry := good()
		retry.ID, retry.Shot = "bad", 2
		r, err = summarize([]attempt{bad, retry}, nil)
		if err != nil || r.InfraMissingOlean != 0 || r.InfraMissingOleanAttempts != 1 || r.Total != 6 || r.Pass1 != 0 || r.Pass4 != 1 {
			t.Fatal(r, err)
		}
		bad.Check = true
		if err := bad.validate(); err == nil || err.Error() != "inconsistent verdict" {
			t.Fatal(tc, err)
		}
		bad.Check = false
		bad.GPU, bad.CPU = 1e308, 1e308
		if _, err := summarize([]attempt{bad}, nil); err == nil {
			t.Fatal("ignored overflow")
		}
	}
}

func TestRunMissingOlean(t *testing.T) {
	for _, tc := range []struct{ phase, fields, want string }{
		{"/check", `"diagnostics":[{"severity":"error","text":"unknown module prefix MissingProject"}]`, missingOlean},
		{"/certify", `"diagnostics":[{"extra":[{"detail":"` + missingObject + `"}]}]`, missingOlean},
		{"/check", `"diagnostics":["` + missingObject + `"]`, missingOlean},
		{"/check", `"error":"Unknown module prefix F"`, missingOlean},
		{"/certify", `"diagnostics":[{"data":{"message":"` + missingObject + `"}}]`, missingOlean},
		{"/certify", `"stderr":"unknown module prefix F"`, missingOlean},
		{"/check", `"diagnostics":[{"message":"unknown identifier"}]`, "check"},
		{"/certify", `"diagnostics":[{"data":"type mismatch"}]`, "certify"},
	} {
		server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			switch r.URL.Path {
			case "/chat":
				fmt.Fprint(w, `{"choices":[{"message":{"content":"by trivial"}}]}`)
			case tc.phase:
				if tc.phase == "/certify" {
					w.WriteHeader(422)
				}
				fmt.Fprintf(w, `{"ok":false,"axioms":[],%s}`, tc.fields)
			default:
				fmt.Fprint(w, `{"ok":true}`)
			}
		}))
		r := runner{chat: server.URL + "/chat", lean: server.URL}
		a, err := r.try(task{ID: "id", Statement: "theorem foo : True"}, 1, 0)
		server.Close()
		if err != nil || a.Error != tc.want || a.Cert || a.Check != (tc.want == "certify") {
			t.Fatal(tc, a, err)
		}
	}
}

func TestBlankModulePrefix(t *testing.T) {
	for _, tc := range []struct{ name, prefix, axis string }{
		{"empty", "", ""}, {"whitespace", " \t\u2003", ""}, {"shared", "A", "module_prefix"},
		{"id", "", "task_id"}, {"hash", "", "statement_sha256"}, {"family", "", "family"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			a := task{ID: "a", Statement: "True", Hash: digest("True"), Family: "alpha", Prefix: tc.prefix}
			b := task{ID: "b", Statement: "False", Hash: digest("False"), Family: "beta", Prefix: tc.prefix}
			switch tc.axis {
			case "task_id":
				// The .lean suffix alone leaves no inferred module from the ID.
				a.ID, b.ID = ".lean", ".lean"
			case "statement_sha256":
				b.Hash, b.Statement = a.Hash, a.Statement
			case "family":
				b.Family = a.Family
			}
			var want []hit
			if tc.axis != "" {
				want = []hit{{tc.axis, b.ID, a.ID}}
			}
			for _, got := range [][]hit{compare([]task{a, b}, nil), compare([]task{b}, []task{a})} {
				if !slices.Equal(got, want) {
					t.Errorf("got %v want %v", got, want)
				}
			}
			if tc.axis == "module_prefix" {
				padded := b
				padded.Prefix = " A "
				if hits := compare([]task{a, padded}, nil); len(hits) != 0 {
					t.Errorf("distinct nonblank prefixes matched: %v", hits)
				}
			}
			dir := t.TempDir()
			targets, _ := json.Marshal([]task{a, b})
			excluded, _ := json.Marshal(task{ID: "c", Statement: "Prop", Family: "gamma", Prefix: tc.prefix})
			args := []string{"check-leak", "-targets", put(t, dir+"/targets", string(targets)), "-exclude-jsonl", put(t, dir+"/block", string(excluded))}
			if tc.axis == "module_prefix" {
				checkLeakJSON(t, args, 1, 2, 1)
			} else {
				checkLeakJSON(t, args, 0, 0, len(want))
			}
		})
	}
}

func TestStatementHashDiagnostics(t *testing.T) {
	const statement = "theorem /- note -/ foo  :   True := by"
	canonical := digest("theorem foo : True")
	check := func(t *testing.T, stmt, hash string, want ...string) {
		t.Helper()
		a := task{ID: "a", Family: "alpha", Prefix: "A", Statement: stmt, Hash: hash}
		data, _ := json.Marshal(a)
		_, sourceErr := source(data)
		m := manifest{Tasks: []task{a}, Canary: []string{a.ID}}
		m.Pin = m.hash()
		data, _ = json.Marshal(m)
		_, pinErr := pinned(data)
		for name, err := range map[string]error{"source": sourceErr, "pinned": pinErr} {
			if len(want) == 0 {
				if err != nil {
					t.Errorf("%s: %v", name, err)
				}
				continue
			}
			rule := []string{"statement_sha256", "SHA-256", "canonicalized Lean statement",
				"comments stripped", "trailing ':=' / ':= by' removed", "whitespace collapsed to single spaces"}
			for _, part := range append(rule, want...) {
				if err == nil || !strings.Contains(err.Error(), part) {
					t.Errorf("%s: expected %q in %v", name, part, err)
					break
				}
			}
		}
	}
	for name, hash := range map[string]string{
		"uppercase": strings.ToUpper(canonical),
		"short":     canonical[1:],
		"long":      canonical + "0",
		"prefix":    "sha256:" + canonical,
		"nonhex":    "g" + canonical[1:],
	} {
		t.Run(name, func(t *testing.T) {
			for _, stmt := range []string{statement, ""} {
				check(t, stmt, hash, "64 lowercase hex characters")
			}
		})
	}
	check(t, statement, digest(statement), "mismatch", "got "+digest(statement), "expected "+canonical)
	check(t, statement, canonical)
}

func TestForbiddenEvidence(t *testing.T) {
	forbidden := []string{"Bad"}
	if (verdict{}).clean(forbidden) || !(verdict{}).clean(nil) {
		t.Fatal("missing evidence must fail only for restricted tasks")
	}
	const good = `,"constants_used":[]`
	const yes = `,"forbidden_constants_ok":true`
	const no = `,"forbidden_constants_ok":false`
	for _, tc := range []struct {
		check, certify string
		want           bool
	}{
		{"", "", false}, {good, "", true}, {"", yes, true}, {yes, good, true},
		{no, good, false}, {good, no, false},
		{yes + `,"constants_used":["Bad"]`, good, false},
		{good, yes + `,"constants_used":["Bad.child"]`, false},
	} {
		s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			switch r.URL.Path {
			case "/chat":
				fmt.Fprint(w, `{"choices":[{"message":{"content":"by trivial"}}]}`)
			case "/check":
				fmt.Fprintf(w, `{"ok":true%s}`, tc.check)
			case "/certify":
				fmt.Fprintf(w, `{"ok":true,"axioms":[]%s}`, tc.certify)
			}
		}))
		r := runner{chat: s.URL + "/chat", lean: s.URL}
		a, err := r.try(task{ID: "x", Statement: "example : True", Forbidden: forbidden}, 1, 0)
		s.Close()
		if err != nil || a.Clean != tc.want || a.Cert != tc.want {
			t.Error(tc, a, err)
		}
	}
}

func TestCompletionSchema(t *testing.T) {
	for _, tc := range []struct {
		choice string
		valid  bool
	}{
		{`{}`, false}, {`{"message":null}`, false}, {`{"message":{}}`, false},
		{`{"message":{"content":null}}`, false}, {`{"message":{"content":""}}`, true},
		{`{"message":{"content":" \n "}}`, true},
	} {
		s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			fmt.Fprintf(w, `{"choices":[%s]}`, tc.choice)
		}))
		r := runner{chat: s.URL}
		a, err := r.try(task{ID: "x", Statement: "example : True"}, 1, 0)
		s.Close()
		if (err == nil) != tc.valid || tc.valid && (a.Apply || a.Error != "empty_completion") {
			t.Error(tc, a, err)
		}
	}
}
