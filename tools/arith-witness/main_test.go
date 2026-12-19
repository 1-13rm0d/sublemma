package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const existsSpec = `{
  "id":"example", "mode":"exists", "max_nodes":100000, "max_bits":128,
  "vars":[{"name":"x","domain":"nat","min":0,"max":12,"mod_eq":[2,1]},
          {"name":"y","domain":"int","min":-3,"max":3}],
  "guards":[["<","y",0]], "predicate":["=" , ["+","x","y"], 2]
}`

const compositeSpec = `{
  "id":"squares", "mode":"forall_refute", "max_nodes":100000, "max_bits":128,
  "vars":[{"name":"n","domain":"nat","min":10,"max":20}],
  "guards":[], "predicate":["not",["composite","n"]]
}`

func cli(t *testing.T, spec string, args ...string) (int, string, string) {
	t.Helper()
	var out, errOut bytes.Buffer
	code := run(append([]string{"-spec", "-"}, args...), strings.NewReader(spec), &out, &errOut)
	return code, out.String(), errOut.String()
}

func runJSON(t *testing.T, spec string, wantCode int, args ...string) result {
	t.Helper()
	code, out, errOut := cli(t, spec, args...)
	if code != wantCode {
		t.Fatalf("code=%d want=%d, stdout=%s stderr=%s", code, wantCode, out, errOut)
	}
	var result result
	if err := json.Unmarshal([]byte(out), &result); err != nil {
		t.Fatalf("result JSON: %v (%q)", err, out)
	}
	return result
}

func TestExistsAndLeanWrappers(t *testing.T) {
	r := runJSON(t, existsSpec, 0)
	if r.Status != "found" || r.Witness["x"] != "3" || r.Witness["y"] != "-1" ||
		r.Evaluated != 10 || r.PredicateEvaluated != 6 ||
		len(r.SearchedIntervals) != 2 || r.SearchedIntervals[1] != (interval{"y", "-3", "3"}) {
		t.Fatalf("unexpected search result: %+v", r)
	}
	for wrapper, name := range map[string]string{
		"standalone": "arith_witness", "oma": "OMA.solution",
	} {
		t.Run(wrapper, func(t *testing.T) {
			dst := filepath.Join(t.TempDir(), "certificate.lean")
			against := []string{"-format", "lean", "-wrapper", wrapper}
			code, out, stderr := cli(t, existsSpec, append(against, "-emit", dst)...)
			if code != 0 {
				t.Fatal(stderr)
			}
			for _, required := range []string{"theorem " + name, "(3 : Nat), (-1 : Int)", r.SpecSHA256, "x=3, y=-1", "decide +kernel"} {
				if !strings.Contains(out, required) {
					t.Errorf("missing %q in %s", required, out)
				}
			}
			for _, forbidden := range []string{"sorry", "admit", "native_decide", "axiom"} {
				if strings.Contains(out, forbidden) {
					t.Errorf("found forbidden %q in %s", forbidden, out)
				}
			}
			raw, err := os.ReadFile(dst)
			if err != nil || string(raw) != out {
				t.Fatalf("stdout/file differ: %v", err)
			}
			code, again, stderr := cli(t, existsSpec, against...)
			if code != 0 || again != out {
				t.Fatalf("emission changed: %s", stderr)
			}
		})
	}
}

func TestRefuteAndVerifyCompositeWitness(t *testing.T) {
	r := runJSON(t, compositeSpec, 0)
	if r.Status != "found" || r.Witness["n"] != "10" || r.Divisors["10"] != "2" || r.Evaluated != 1 {
		t.Fatalf("unexpected counterexample: %+v", r)
	}
	for _, witness := range []string{
		`{"n":10}`,
		`{"witness":{"n":10},"divisors":{"10":5}}`,
	} {
		if r := runJSON(t, compositeSpec, 0, "-verify-witness", witness); r.Status != "found" || r.Evaluated != 1 {
			t.Fatalf("verification: %+v", r)
		}
	}
	for _, witness := range []string{
		`{"n":11}`, `{"n":9}`, `{"n":10,"n":12}`, `{"n":10,"extra":1}`,
		`{"witness":{"n":10},"divisors":{"10":3}}`,
		`{"witness":{"n":10},"divisors":{"10":1}}`,
		`{"witness":{"n":10},"divisors":{"10":10}}`,
		`{"witness":{"n":10},"divisors":{"12":2}}`,
	} {
		if r := runJSON(t, compositeSpec, 1, "-verify-witness", witness); r.Status != "invalid_witness" {
			t.Errorf("%s: %+v", witness, r)
		}
	}
	code, out, stderr := cli(t, compositeSpec, "-wrapper", "oma", "-format", "lean")
	if code != 0 || !strings.Contains(out, "theorem OMA.disproof : ¬ (∀") ||
		!strings.Contains(out, "Nat.not_prime_of_mul_eq (a := 2) (b := 5)") {
		t.Fatalf("refutation: code=%d, out=%s, stderr=%s", code, out, stderr)
	}
}

func property(predicate string) string {
	return fmt.Sprintf(`{"id":"ops","mode":"exists","vars":[{"name":"v","domain":"int","min":0,"max":0}],
		"max_nodes":10000,"max_bits":256,"guards":[],"predicate":%s}`, predicate)
}

func TestExactArithmetic(t *testing.T) {
	for _, p := range []string{
		`["=",["nat_sub",2,3],0]`, `["=",["int_sub",2,3],-1]`, `["=",["-",2,3],-1]`,
		`["=",["div",-7,3],-3]`, `["=",["div_euclid",7,-3],-2]`,
		`["=",["div_trunc",-7,3],-2]`, `["=",["mod",-7,-3],2]`, `["=",["mod_trunc",-7,3],-1]`,
		`["=",["*",18446744073709551617,"18446744073709551617"],"340282366920938463500268095579187314689"]`,
		`["=",["pow",2,100],"1267650600228229401496703205376"]`,
		`["=",["powmod",3,3438721,487891],3]`, `["=",["powmod",-2,3,5],2]`, `["=",["powmod",12,0,1],0]`,
		`["=",["factorial",25],"15511210043330985984000000"]`, `["=",["factorial",0],1]`,
		`["=",["gcd",-60,36],12]`, `["=",["lcm",-60,36],180]`, `["=",["lcm",0,0],0]`,
		`["=",["isqrt","340282366920938463463374607431768211457"],"18446744073709551616"]`,
		`["is_square","340282366920938463463374607431768211456"]`,
		`["not",["is_square", -1]]`,
		`["and",["dvd",0,0],["not",["dvd",0,1]],["dvd",-7,21]]`,
		`["prime",18446744073709551557]`, `["not",["prime",-7]]`,
		`["composite","18446744073709551617"]`, `["not",["composite",1]]`,
		`["composite",341550071728321]`,
		`["implies",false,["=",["div",0,0],0]]`,
		`["or",true,["=",["div",0,0],0]]`,
	} {
		t.Run(p, func(t *testing.T) {
			spec := property(p)
			if p == `["composite","18446744073709551617"]` || p == `["composite",341550071728321]` {
				spec = strings.Replace(spec, "10000", "12000000", 1)
			}
			if r := runJSON(t, spec, 0); r.Status != "found" {
				t.Fatalf("expected true, got %+v", r)
			}
		})
	}
}

func TestRuntimeErrorsAndBudgets(t *testing.T) {
	for _, p := range []string{
		`["=",["div",7,0],0]`, `["=",["div_trunc",7,0],0]`,
		`["=",["mod",7,0],0]`, `["=",["mod_trunc",7,0],0]`,
		`["=",["pow",2,-1],0]`, `["=",["powmod",2,-1,7],0]`,
		`["=",["pow",1,4294967296],0]`, `["=",["powmod",1,4294967296,7],0]`,
		`["=",["powmod",2,1,0],0]`, `["=",["pow",2,1000000],0]`,
		`["=",["factorial",-1],0]`, `["=",["factorial",4294967296],0]`,
		`["=",["nat_sub",-1,0],0]`, `["=",["isqrt",-2],0]`,
	} {
		t.Run(p, func(t *testing.T) {
			if r := runJSON(t, property(p), 1); r.Status != "error" || r.Error == "" {
				t.Fatalf("runtime domain check: %+v", r)
			}
		})
	}
	for _, tc := range []struct {
		spec     string
		args     []string
		wantCode int
		status   string
	}{
		{existsSpec, []string{"-max-evals", "1"}, 1, "budget_exceeded"},
		{existsSpec, []string{"-max-evals", "1", "-require-found"}, 3, "budget_exceeded"},
		{existsSpec, []string{"-timeout", "1ns"}, 1, "budget_exceeded"},
		{strings.Replace(existsSpec, "100000", "9", 1), nil, 1, "budget_exceeded"},
		{property(`["prime",18446744073709551629]`), nil, 1, "budget_exceeded"},
		{property("false"), []string{"-max-evals", "1"}, 0, "exhausted"},
		{property("false"), []string{"-require-found"}, 3, "exhausted"},
		{property("true"), []string{"-max-evals", "1"}, 0, "found"},
	} {
		if r := runJSON(t, tc.spec, tc.wantCode, tc.args...); r.Status != tc.status {
			t.Fatalf("unexpected status for %v: %+v", tc.args, r)
		}
	}
}

func TestMalformedSpecsAndFlags(t *testing.T) {
	for _, s := range []string{
		`null`, `{}`, existsSpec + " true",
		strings.Replace(existsSpec, `"max_nodes":100000,`, "", 1),
		strings.Replace(existsSpec, `"max_bits":128`, `"max_bits":0`, 1),
		strings.Replace(existsSpec, `"max_bits":128`, `"max_bits":null`, 1),
		strings.Replace(existsSpec, `"max_bits":128`, `"max_bits":128,"max_bits":128`, 1),
		strings.Replace(existsSpec, `"max_bits":128`, `"MAX_BITS":128`, 1),
		strings.Replace(existsSpec, `"min":0`, `"min":-1`, 1),
		strings.Replace(existsSpec, `"min":0`, `"min":0.0`, 1),
		strings.Replace(existsSpec, `"mod_eq":[2,1]`, `"mod_eq":[2,2]`, 1),
		strings.Replace(existsSpec, `"guards":[["<","y",0]]`, `"guards":[["+","y",0]]`, 1),
		property(`["=",["pow",2],0]`), property(`["=",["lookup","missing",0],0]`),
		property(`["=",["inf",1],0]`), property(`["=","unbound",0]`),
		strings.Replace(existsSpec, `"id":"example"`, `"id":"bad\nheader"`, 1),
		strings.Replace(existsSpec, `"id":"example"`, `"id":"example","imports":["Mathlib\naxiom bad : False"]`, 1),
		strings.Replace(existsSpec, `"id":"example"`, `"id":"example","target_theorem":{"name":"x","type":"True := by sorry"}`, 1),
	} {
		if code, out, err := cli(t, s); code != 2 || out != "" || err == "" {
			t.Errorf("invalid spec accepted: %s, code=%d out=%s err=%s", s, code, out, err)
		}
	}
	for _, args := range [][]string{
		{"-timeout", "-1s"}, {"-timeout", "0s"}, {"-timeout", "3000000h"},
		{"-max-evals", "0"}, {"-max-bytes", "0"}, {"-format", "tsv"}, {"-wrapper", "other"}, {"-force"},
	} {
		if code, _, _ := cli(t, existsSpec, args...); code != 2 {
			t.Errorf("invalid flags accepted: %v", args)
		}
	}
}

func TestCanonicalSearchAndSparseDomains(t *testing.T) {
	// Independently enumerate and sort via small integer loops. The observable
	// rank of each hit checks every shell and lexicographic boundary.
	rank := 0
	for radius := 2; radius <= 6; radius++ {
		for a := -6; a <= 4; a++ {
			for b := 2; b <= 5; b++ {
				magnitude := max(a, -a, b)
				if magnitude != radius || (a+7)%3 != 0 {
					continue
				}
				rank++
				spec := fmt.Sprintf(`{"id":"rank","mode":"exists","max_nodes":10000,"max_bits":64,
					"vars":[{"name":"a","domain":"int","min":-6,"max":4,"mod_eq":[3,2]},
					        {"name":"b","domain":"nat","min":2,"max":5}],
					"guards":[],"predicate":["and",["=","a",%d],["=","b",%d]]}`, a, b)
				if r := runJSON(t, spec, 0); r.Evaluated != uint64(rank) || r.Status != "found" {
					t.Fatalf("(%d,%d) rank %d: %+v", a, b, rank, r)
				}
			}
		}
	}
	spec := `{"id":"sparse","mode":"exists","max_nodes":1000,"max_bits":128,
		"vars":[{"name":"a","domain":"int","min":"-10000000000000000000000","max":"-9999999999999999999998","mod_eq":[3,0]},
		        {"name":"b","domain":"nat","min":0,"max":3}],
		"symmetry":[["<=","b",1]],"guards":[],"predicate":["=","b",1]}`
	r := runJSON(t, spec, 0)
	if r.Status != "found" || r.Witness["a"] != "-9999999999999999999999" || r.Evaluated != 2 {
		t.Fatalf("sparse search: %+v", r)
	}
}

func TestEmitRefusesUnsafePaths(t *testing.T) {
	dir := t.TempDir()
	specPath := filepath.Join(dir, "spec.json")
	if err := os.WriteFile(specPath, []byte(existsSpec), 0o600); err != nil {
		t.Fatal(err)
	}
	symlink := filepath.Join(dir, "sym.lean")
	dangling := filepath.Join(dir, "dangling.lean")
	linked := filepath.Join(dir, "hard.lean")
	parent := filepath.Join(dir, "parent")
	other := filepath.Join(dir, "other.lean")
	otherLink := filepath.Join(dir, "other-link.lean")
	if err := os.WriteFile(other, []byte("keep"), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, pair := range [][2]string{{specPath, symlink}, {"missing", dangling}, {dir, parent}} {
		if err := os.Symlink(pair[0], pair[1]); err != nil {
			t.Fatal(err)
		}
	}
	for _, pair := range [][2]string{{specPath, linked}, {other, otherLink}} {
		if err := os.Link(pair[0], pair[1]); err != nil {
			t.Fatal(err)
		}
	}
	for _, dst := range []string{specPath, symlink, dangling, linked, otherLink, filepath.Join(parent, "new.lean"),
		filepath.Join(symlink, "new.lean"), filepath.Join(dir, "missing", "new.lean")} {
		var out, errOut bytes.Buffer
		code := run([]string{"-spec", specPath, "-emit", dst, "-force"}, nil, &out, &errOut)
		if code != 1 || out.Len() != 0 || errOut.Len() == 0 {
			t.Errorf("%s: code=%d out=%s err=%s", dst, code, &out, &errOut)
		}
	}
	for path, want := range map[string]string{specPath: existsSpec, other: "keep"} {
		if raw, err := os.ReadFile(path); err != nil || string(raw) != want {
			t.Fatalf("protected %s changed: %v", path, err)
		}
	}
	input, err := os.Open(specPath)
	if err != nil {
		t.Fatal(err)
	}
	defer input.Close()
	var out, errOut bytes.Buffer
	if code := run([]string{"-spec", "-", "-emit", specPath, "-force"}, input, &out, &errOut); code != 1 ||
		!strings.Contains(errOut.String(), "aliases the spec input") {
		t.Fatalf("redirected stdin alias: code=%d, out=%s, err=%s", code, &out, &errOut)
	}
	dst := filepath.Join(dir, "fresh.lean")
	runJSON(t, existsSpec, 0, "-emit", dst)
	if code, _, _ := cli(t, existsSpec, "-emit", dst); code != 1 {
		t.Fatal("output replaced without -force")
	}
	runJSON(t, compositeSpec, 0, "-emit", dst, "-force")
	if raw, err := os.ReadFile(dst); err != nil || !bytes.Contains(raw, []byte("Nat.not_prime_of_mul_eq")) {
		t.Fatalf("forced replacement failed: %v", err)
	}
}

func TestMarkdownAndInputBounds(t *testing.T) {
	code, out, stderr := cli(t, compositeSpec, "-format", "markdown")
	if code != 0 || !strings.Contains(out, "n = 10") || !strings.Contains(out, "Proper divisor of 10 is 2") {
		t.Fatalf("markdown result: %d %s %s", code, out, stderr)
	}
	if code, _, stderr := cli(t, existsSpec, "-max-bytes", "10"); code != 1 ||
		!strings.Contains(stderr, "spec exceeds max-bytes") {
		t.Fatalf("oversized spec: %d %s", code, stderr)
	}
	r := runJSON(t, existsSpec, 1, "-max-bytes", "600", "-verify-witness", strings.Repeat(" ", 601))
	if r.Status != "invalid_witness" || r.Visited != 0 || r.Evaluated != 0 {
		t.Fatalf("oversized witness: %+v", r)
	}
}

func TestTableAndTargetType(t *testing.T) {
	input := `{
		"id":"table","mode":"exists","max_nodes":1000,"max_bits":64,
		"target_theorem":{"name":"Table.example","type":"∃ n : Nat, n = 1"},
		"imports":["Mathlib.Data.Nat.Prime.Basic"],
		"vars":[{"name":"n","domain":"nat","min":0,"max":1}],
		"tables":{"terms":[-3,42]},"guards":[],"predicate":["=",["lookup","terms","n"],42]
	}`
	code, out, stderr := cli(t, input, "-format", "lean")
	if code != 0 || !strings.Contains(out, "theorem Table.example : ∃ n : Nat, n = 1") ||
		!strings.Contains(out, "List Int := [-3, 42]") ||
		!strings.Contains(out, "import Mathlib.Data.Nat.Prime.Basic") {
		t.Fatalf("unexpected table output: %s %s", out, stderr)
	}
	runJSON(t, input, 1, "-verify-witness", `{"n":0}`)
	if r := runJSON(t, strings.Replace(input, `"terms","n"`, `"terms",2`, 1), 1); r.Status != "error" {
		t.Fatalf("table index: %+v", r)
	}
}

func TestMarkdownFormatWithEmit(t *testing.T) {
	spec := `{"id":"md-emit","mode":"exists","max_nodes":1000,"max_bits":64,
		"vars":[{"name":"n","domain":"nat","min":2,"max":10}],
		"guards":[],"predicate":["and",["composite","n"],["=","n",10]]}`
	dest := filepath.Join(t.TempDir(), "Cert.lean")
	code, out, stderr := cli(t, spec, "-format", "markdown", "-emit", dest)
	if code != 0 {
		t.Fatalf("markdown with emit failed: %d %s", code, stderr)
	}
	if !strings.Contains(out, "md-emit — found") || !strings.Contains(out, "- n = 10") || strings.Contains(out, "theorem ") {
		t.Fatalf("expected markdown on stdout, got:\n%s", out)
	}
	raw, err := os.ReadFile(dest)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(raw), "theorem ") {
		t.Fatalf("expected Lean certificate in %s, got:\n%s", dest, string(raw))
	}
}
