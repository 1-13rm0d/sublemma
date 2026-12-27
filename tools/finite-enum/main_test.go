package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"sync"
	"testing"
)

const allSpec = `{"mode":"forall_check","max_decisions":100,"max_bits":64,
  "vars":[{"name":"x","kind":"fin","size":3}],"predicate":{"op":"<","args":[{"var":"x"},3]}}`

type report struct {
	Status, Error string
	Decisions     int
	OuterSize     int `json:"domain_size"`
	InnerSize     int `json:"witness_domain_size"`
	Count         *int
	ExpectedCount *int `json:"expected_count"`
	Truncated     bool
	Satisfying    [][]any
	Witnesses     []struct{ A, B []any }
	Counter       []any `json:"counterexample"`
	Blocks        [][]int
}

func call(spec string, args ...string) (int, string, string) {
	var out, errOut bytes.Buffer
	code := run(args, strings.NewReader(spec), &out, &errOut)
	return code, out.String(), errOut.String()
}

func runJSON(t *testing.T, spec string, wantCode int, wantStatus string, args ...string) report {
	t.Helper()
	code, out, errOut := call(spec, append([]string{"-spec", "-"}, args...)...)
	if code != wantCode {
		t.Fatalf("exit %d, want %d\nstdout %s\nstderr %s", code, wantCode, out, errOut)
	}
	var r report
	if err := json.Unmarshal([]byte(out), &r); err != nil {
		t.Fatalf("invalid report %v\n%s", err, out)
	}
	if r.Status != wantStatus {
		t.Fatalf("status %q, want %q", r.Status, wantStatus)
	}
	return r
}

func TestForallCheck(t *testing.T) {
	r := runJSON(t, allSpec, 0, "proved")
	if r.Decisions != 3 || r.OuterSize != 3 {
		t.Fatalf("wrong exhaustive coverage: %+v", r)
	}
	r = runJSON(t, strings.Replace(allSpec, "},3]", "},1]", 1), 0, "counterexample")
	if r.Decisions != 2 || !reflect.DeepEqual(r.Counter, []any{float64(1)}) {
		t.Fatalf("wrong first counterexample: %+v", r)
	}
}

func TestForallExists(t *testing.T) {
	const spec = `{"mode":"forall_exists","max_decisions":20,"max_bits":8,
		"vars":[{"name":"a","kind":"fin","size":3}],
		"witness_vars":[{"name":"b","kind":"set","values":[2,0,1,-1]}],
		"predicate":{"op":">=","args":[{"var":"b"},{"var":"a"}]}}`
	r := runJSON(t, spec, 0, "proved")
	if r.OuterSize != 3 || r.InnerSize != 4 || r.Decisions != 9 || len(r.Witnesses) != 3 {
		t.Fatalf("incomplete witness report: %+v", r)
	}
	for i, pair := range r.Witnesses {
		want := []any{float64(i)}
		if !reflect.DeepEqual(pair.A, want) || !reflect.DeepEqual(pair.B, want) {
			t.Fatalf("row %d is %+v, expected canonical witness %v", i, pair, want)
		}
	}
	r = runJSON(t, strings.Replace(spec, "[2,0,1,-1]", "[0,1,-1]", 1), 0, "counterexample")
	if r.Decisions != 8 || !reflect.DeepEqual(r.Counter, []any{float64(2)}) || r.Witnesses != nil {
		t.Fatalf("incorrect exhausted row: %+v", r)
	}
}

func TestCountMixedRadix(t *testing.T) {
	const mixed = `{"mode":"count","max_decisions":32,"max_bits":8,
		"expected_count":32,"max_witnesses":32,
		"vars":[{"name":"a","kind":"fin","size":2},{"name":"b","kind":"zmod","size":2},
		        {"name":"c","kind":"icc","lo":-1,"hi":0},{"name":"d","kind":"bool"},
		        {"name":"e","kind":"set","values":[7,-4]}],"predicate":true}`
	r := runJSON(t, mixed, 0, "proved")
	if *r.Count != 32 || r.Truncated || r.Decisions != 32 || len(r.Satisfying) != 32 {
		t.Fatalf("wrong coverage: %+v", r)
	}
	for i, row := range r.Satisfying {
		want := []any{float64(i >> 4), float64(i >> 3 & 1), float64((i >> 2 & 1) - 1),
			i&2 != 0, float64(-4 + 11*(i&1))}
		if !reflect.DeepEqual(row, want) {
			t.Fatalf("row %d = %v, want %v", i, row, want)
		}
	}
	mutated := strings.Replace(mixed, `"expected_count":32,"max_witnesses":32`, `"expected_count":31,"max_witnesses":2`, 1)
	r = runJSON(t, mutated, 1, "mismatch")
	if *r.Count != 32 || *r.ExpectedCount != 31 || !r.Truncated || len(r.Satisfying) != 2 {
		t.Fatalf("wrong mismatch/truncation: %+v", r)
	}
	r = runJSON(t, strings.Replace(mixed, `"expected_count":32,`, "", 1), 0, "counted")
	if *r.Count != 32 {
		t.Fatalf("wrong observed count: %+v", r)
	}
	r = runJSON(t, strings.ReplaceAll(strings.Replace(mixed, "true}", "false}", 1), `"expected_count":32`, `"expected_count":0`), 0, "proved")
	if *r.Count != 0 || r.Satisfying == nil || len(r.Satisfying) != 0 {
		t.Fatalf("wrong zero count: %+v", r)
	}
}

func TestSetSystem(t *testing.T) {
	const base = `{"mode":"set_system","max_decisions":10000,"max_bits":8,"set_system":{"v":7,"k":3,"t":2%s}}`
	const good = `[[6,4,1],[3,6,2],[2,4,5],[0,5,6],[1,3,5],[0,4,3],[2,0,1]]`
	r := runJSON(t, fmt.Sprintf(base, `,"block_count":7,"blocks":`+good), 0, "verified")
	want := [][]int{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}
	if len(r.Blocks) != 7 || !reflect.DeepEqual(r.Blocks, want) {
		t.Fatalf("incorrect canonical blocks: %v", r.Blocks)
	}
	for _, tc := range []struct{ name, fields, reason string }{
		{"duplicate point", `,"blocks":[[0,0,1]]`, "duplicate point"},
		{"out of range", `,"blocks":[[0,1,7]]`, "outside"},
		{"duplicate block", `,"blocks":[[0,1,2],[2,0,1]]`, "duplicate block"},
		{"wrong size", `,"blocks":[[0,1]]`, "must have"},
		{"missing incidence", `,"blocks":[[0,1,2]]`, "missing incidence"},
		{"duplicate incidence", `,"blocks":[[0,1,2],[0,1,3]]`, "duplicate incidence"},
		{"wrong cardinality", `,"block_count":6,"blocks":` + good, "requires 7 blocks"},
		{"no cover", `,"candidates":[[2,4,5],[0,5,6],[1,3,5],[0,4,3],[2,0,1]]`, "no exact cover"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := runJSON(t, fmt.Sprintf(base, tc.fields), 1, "mismatch")
			if !strings.Contains(r.Error, tc.reason) || r.Blocks != nil {
				t.Fatalf("wrong rejection: %+v", r)
			}
		})
	}
	r = runJSON(t, fmt.Sprintf(base, ""), 0, "found")
	if !reflect.DeepEqual(r.Blocks, want) {
		t.Fatalf("unexpected Algorithm X branching: %v", r.Blocks)
	}
	r = runJSON(t, fmt.Sprintf(base, `,"candidates":`+good), 0, "found")
	if !reflect.DeepEqual(r.Blocks, want) {
		t.Fatalf("candidate order changed exact cover: %v", r.Blocks)
	}
}

func TestExpressionOperators(t *testing.T) {
	for _, tc := range []struct{ expression, want string }{
		{`{"op":"+","args":[9007199254740993,1]}`, "9007199254740994"},
		{`{"op":"-","args":[3,4]}`, "-1"},
		{`{"op":"int_sub","args":[3,-4]}`, "7"},
		{`{"op":"nat_sub","args":[3,4]}`, "0"},
		{`{"op":"*","args":[-3,4]}`, "-12"},
		{`{"op":"div","args":[-7,-3]}`, "3"},
		{`{"op":"mod","args":[-7,-3]}`, "2"},
		{`{"op":"pow","args":[-2,5]}`, "-32"},
		{`{"op":"pow","args":[0,0]}`, "1"},
		{`{"op":"pow","args":[-1,12345678901234567891]}`, "-1"},
		{`{"op":"powmod","args":[-2,12345678901234567890,7]}`, "1"},
		{`{"op":"gcd","args":[-12,-18]}`, "6"},
		{`{"op":"abs","args":[-12]}`, "12"},
		{`{"op":"lookup","table":"t","args":[0]}`, "-9"},
		{`{"op":"if","args":[false,{"op":"div","args":[1,0]},5]}`, "5"},
		{`{"op":"=","args":[true,true]}`, "true"},
		{`{"op":"!=","args":[false,true]}`, "true"},
		{`{"op":"<","args":[-1,0]}`, "true"},
		{`{"op":"<=","args":[-1,-1]}`, "true"},
		{`{"op":">","args":[0,-1]}`, "true"},
		{`{"op":">=","args":[-1,-1]}`, "true"},
		{`{"op":"dvd","args":[0,0]}`, "true"},
		{`{"op":"dvd","args":[0,3]}`, "false"},
		{`{"op":"dvd","args":[-3,12]}`, "true"},
		{`{"op":"and","args":[true,false]}`, "false"},
		{`{"op":"or","args":[false,true]}`, "true"},
		{`{"op":"not","args":[true]}`, "false"},
		{`{"op":"implies","args":[false,false]}`, "true"},
	} {
		t.Run(tc.expression, func(t *testing.T) {
			tables := map[string][]integer{"t": {{Int: *big.NewInt(-9)}}}
			e, err := parseExpression([]byte(tc.expression), nil, tables)
			if err != nil {
				t.Fatal(err)
			}
			got, err := e.eval(nil, 128)
			if err != nil {
				t.Fatal(err)
			}
			raw, err := json.Marshal(got)
			if err != nil || string(raw) != tc.want {
				t.Fatalf("got %s (%v), want %s", raw, err, tc.want)
			}
		})
	}
}

func TestInvalidSpecsAndFlags(t *testing.T) {
	flags := [][]string{
		{}, {"-spec", "-", "extra"}, {"-spec", "-", "-force"}, {"-spec", "-", "-emit="}, {"-spec", "-", "-max-bytes", "-1"},
		{"-spec", "-", "-format", "other"}, {"-spec", "-", "-wrapper", "other"}, {"-spec", "-", "-other"},
	}
	for _, args := range flags {
		code, _, _ := call(allSpec, args...)
		if code != 2 {
			t.Errorf("%v returned %d", args, code)
		}
	}
	for _, spec := range []string{
		"", "null", "[]", allSpec + " true", strings.Replace(allSpec, "max_bits", "MAX_BITS", 1),
		strings.Replace(allSpec, "100", "null", 1), strings.Replace(allSpec, "100", "0", 1),
		strings.Replace(allSpec, "64", "0", 1), strings.Replace(allSpec, "100", "1000001", 1),
		strings.Replace(allSpec, `"max_bits":64,`, "", 1),
		strings.Replace(allSpec, `"mode":`, `"mode":"count","mode":`, 1),
		strings.Replace(allSpec, `"size":3`, `"size":3,"size":1`, 1),
		strings.Replace(allSpec, `"size":3`, `"size":0`, 1),
		strings.Replace(allSpec, `"kind":"fin","size":3`, `"kind":"bool","size":3`, 1),
		strings.Replace(allSpec, `"kind":"fin","size":3`, `"kind":"icc","lo":2,"hi":1`, 1),
		strings.Replace(allSpec, `"kind":"fin","size":3`, `"kind":"set","values":[]`, 1),
		strings.Replace(allSpec, `"kind":"fin","size":3`, `"kind":"set","values":[1,1]`, 1),
		strings.Replace(allSpec, `"kind":"fin","size":3`, `"kind":"set","values":[null]`, 1),
		strings.Replace(allSpec, `"kind":"fin","size":3`, `"kind":"set","values":[1.0]`, 1),
		strings.Replace(allSpec, `"var":"x"`, `"var":"no_such_variable"`, 1),
		strings.Replace(allSpec, `"var":"x"`, `"var":"x","args":[]`, 1),
		strings.Replace(allSpec, `},3]`, `},true]`, 1),
		strings.Replace(allSpec, `},3]`, `}]`, 1),
		strings.Replace(allSpec, `"op":"<"`, `"op":"+"`, 1),
		strings.Replace(allSpec, `"vars":`, `"witness_vars":[], "vars":`, 1),
	} {
		code, out, errOut := call(spec, "-spec", "-")
		if code != 2 || out != "" || errOut == "" {
			t.Errorf("invalid spec returned %d, stdout=%q stderr=%q: %s", code, out, errOut, spec)
		}
	}
	code, _, _ := call(allSpec, "-spec", "-", "-max-bytes", "10")
	if code != 1 {
		t.Fatalf("max-bytes returned %d", code)
	}
}

func TestBudgetsAndRuntimeErrors(t *testing.T) {
	r := runJSON(t, strings.Replace(allSpec, "100", "2", 1), 1, "budget_exceeded")
	if r.Decisions != 0 {
		t.Fatalf("expected preflight rejection: %+v", r)
	}
	hugeRange := strings.Replace(allSpec, `"kind":"fin","size":3`,
		`"kind":"icc","lo":-9223372036854775808,"hi":9223372036854775807`, 1)
	runJSON(t, hugeRange, 1, "budget_exceeded")
	runJSON(t, `{"mode":"forall_exists","vars":[{"name":"x","kind":"fin","size":9}],
		"witness_vars":[{"name":"y","kind":"fin","size":100}],"predicate":true,
		"max_bits":8,"max_decisions":800}`, 1, "budget_exceeded")
	runJSON(t, `{"mode":"set_system","set_system":{"v":10,"k":4,"t":2},"max_bits":8,"max_decisions":20}`,
		1, "budget_exceeded")
	const arithmetic = `{"mode":"forall_check","vars":[],"predicate":{"op":"=","args":[%s,0]},
		"max_bits":8,"max_decisions":3}`
	for _, expr := range []string{
		`{"op":"pow","args":[2,255]}`, `{"op":"*","args":[32,16]}`,
		strings.Repeat("9", 20_000),
	} {
		runJSON(t, fmt.Sprintf(arithmetic, expr), 1, "budget_exceeded")
	}
	for _, expr := range []string{
		`{"op":"div","args":[1,0]}`, `{"op":"mod","args":[1,0]}`, `{"op":"nat_sub","args":[1,-1]}`,
		`{"op":"pow","args":[2,-1]}`, `{"op":"powmod","args":[2,1,0]}`,
	} {
		runJSON(t, fmt.Sprintf(arithmetic, expr), 1, "error")
	}
}

func TestEmitAndDeterminism(t *testing.T) {
	dir := realTempDir(t)
	path := filepath.Join(dir, "certificate.lean")
	code, markdown, errOut := call(allSpec, "-spec", "-", "-format", "markdown", "-emit", path)
	if code != 0 || !strings.Contains(markdown, "**proved**") || strings.Contains(markdown, "namespace FiniteEnum") {
		t.Fatalf("broken format separation: %d %q %q", code, markdown, errOut)
	}
	cert := readFile(t, path)
	if !strings.Contains(cert, "theorem certificate") || !strings.Contains(cert, "decide +kernel") ||
		strings.Contains(cert, "sorry") || strings.Contains(cert, "native_decide") {
		t.Fatalf("unexpected certificate:\n%s", cert)
	}
	code, second, errOut := call(allSpec, "-spec", "-", "-format", "lean", "-emit", path, "-force")
	if code != 0 || second != cert || readFile(t, path) != cert {
		t.Fatalf("non-deterministic certificate: %d %s", code, errOut)
	}
	code, _, _ = call(allSpec, "-spec", "-", "-emit", path)
	if code != 1 {
		t.Fatalf("overwrote existing file without -force: %d", code)
	}
	r := runJSON(t, strings.Replace(allSpec, "100", "1", 1), 1, "budget_exceeded", "-emit", path, "-force")
	if r.Decisions != 0 || readFile(t, path) != cert {
		t.Fatal("budget failure changed existing certificate")
	}
	for _, format := range []string{"json", "markdown", "lean"} {
		code, first, _ := call(allSpec, "-spec", "-", "-format", format)
		code2, second, _ := call(allSpec, "-spec", "-", "-format", format)
		if code != 0 || code2 != 0 || first != second {
			t.Errorf("%s output is nondeterministic", format)
		}
	}
	code, disproof, errOut := call(strings.Replace(allSpec, "},3]", "},1]", 1),
		"-spec", "-", "-format", "lean")
	if code != 0 || !strings.Contains(disproof, "theorem certificate") ||
		!strings.Contains(disproof, "def counterexample : A := 1") {
		t.Fatalf("bad disproof: %d %s\n%s", code, errOut, disproof)
	}
}

func TestEmitRejectsAliasingAndNonregularPaths(t *testing.T) {
	dir := realTempDir(t)
	spec := filepath.Join(dir, "spec.json")
	old := filepath.Join(dir, "old.lean")
	link := filepath.Join(dir, "symlink.lean")
	hardlink := filepath.Join(dir, "hardlink.lean")
	dirlink := filepath.Join(dir, "dirlink")
	child := filepath.Join(dir, "child")
	if err := os.Mkdir(child, 0o700); err != nil {
		t.Fatal(err)
	}
	for _, file := range []string{spec, old} {
		if err := os.WriteFile(file, []byte(allSpec), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink(old, link); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(old, hardlink); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(child, dirlink); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{spec, link, hardlink, old, dir, filepath.Join(dirlink, "new.lean"),
		dirlink + "/../new.lean", filepath.Join(old, "new.lean"), filepath.Join(dir, "missing", "new.lean")} {
		code, out, errOut := call("", "-spec", spec, "-emit", path, "-force")
		if code != 1 || out != "" || errOut == "" {
			t.Errorf("unsafe output %s returned %d, stdout=%q stderr=%q", path, code, out, errOut)
		}
	}
	file, err := os.Open(spec)
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	code := run([]string{"-spec", "-", "-emit", spec, "-force"}, file, &bytes.Buffer{}, &bytes.Buffer{})
	if code != 1 || readFile(t, spec) != allSpec || readFile(t, old) != allSpec {
		t.Fatal("destination check changed input or aliased redirected stdin")
	}
}

func TestEmitDetectsChangedDestination(t *testing.T) {
	dir := realTempDir(t)
	path := filepath.Join(dir, "proof.lean")
	if err := os.WriteFile(path, []byte("original"), 0o600); err != nil {
		t.Fatal(err)
	}
	dest, err := newDestination(path, pathIdentity{}, true)
	if err != nil {
		t.Fatal(err)
	}
	// Keep the original inode live to avoid reuse masking the replacement.
	if err := os.Rename(path, filepath.Join(dir, "saved.lean")); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte("replacement"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := dest.write("certificate"); err == nil || readFile(t, path) != "replacement" {
		t.Fatalf("force write accepted a changed destination: %v", err)
	}
}

func TestEmitConcurrentNoClobber(t *testing.T) {
	dir := realTempDir(t)
	path := filepath.Join(dir, "proof.lean")
	args := []string{"-spec", "-", "-emit", path}
	var codes [12]int
	var group sync.WaitGroup
	for i := range codes {
		group.Add(1)
		go func() {
			defer group.Done()
			codes[i], _, _ = call(allSpec, args...)
		}()
	}
	group.Wait()
	winners := 0
	for _, code := range codes {
		switch code {
		case 0:
			winners++
		case 1:
		default:
			t.Errorf("unexpected concurrent exit %d", code)
		}
	}
	files, err := os.ReadDir(dir)
	if winners != 1 || err != nil || len(files) != 1 || !strings.HasSuffix(readFile(t, path), "end FiniteEnum\n") {
		t.Fatalf("incorrect publication or temporary-file cleanup: %d winners, %v, %v", winners, files, err)
	}
}

func realTempDir(t *testing.T) string {
	t.Helper()
	path, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	return path
}

func readFile(t *testing.T, path string) string {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return string(raw)
}
