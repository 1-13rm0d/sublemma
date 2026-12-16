package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

const collatz = `{
  "id":"collatz", "mode":"reach_target", "domain":"nat",
  "step":["if",["dvd",2,"x"],["div","x",2],["+",["*",3,"x"],1]],
  "target":["=","x",1], "seeds":[6,3,1,3], "max_steps":50, "max_bits":32, "max_states":50
}`

const forbidden = `{
  "id":"forbidden", "mode":"cycle_avoid", "domain":"nat",
  "step":["if",["=","x",0],1,["if",["=","x",1],2,1]],
  "target":["=","x",3], "seeds":{"min":0,"max":3},
  "max_steps":10, "max_bits":8, "max_states":20
}`

func invoke(t *testing.T, spec string, want int, args ...string) (string, string) {
	t.Helper()
	var out, err bytes.Buffer
	code := run(args, strings.NewReader(spec), &out, &err)
	if code != want {
		t.Fatalf("exit %d, want %d\nstdout: %s\nstderr: %s", code, want, out.String(), err.String())
	}
	return out.String(), err.String()
}

func runJSON(t *testing.T, spec string, code int) report {
	t.Helper()
	out, _ := invoke(t, spec, code, "-spec", "-")
	var r report
	if err := json.Unmarshal([]byte(out), &r); err != nil {
		t.Fatal(err)
	}
	return r
}

func assertTrace(t *testing.T, result outcome, want ...string) {
	t.Helper()
	got := make([]string, 0, len(result.Trace))
	for _, n := range result.Trace {
		got = append(got, n.(string))
	}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("trace %v, want %v", got, want)
	}
}

func TestCollatzFirstHitAndMemo(t *testing.T) {
	r := runJSON(t, collatz, 0)
	if r.Status != allHit || len(r.Results) != 3 || r.Transitions != 8 || r.MemoHits != 2 {
		t.Fatalf("unexpected report: %+v", r)
	}
	for i, want := range []struct {
		seed string
		step int
	}{{"1", 0}, {"3", 7}, {"6", 8}} {
		result := r.Results[i]
		if result.Seed != want.seed || result.Status != hit || *result.Step != want.step || result.Value != "1" {
			t.Fatalf("seed %d: %+v", i, result)
		}
	}
	assertTrace(t, r.Results[0], "1")
	assertTrace(t, r.Results[1], "3", "10", "5", "16", "8", "4", "2", "1")
	assertTrace(t, r.Results[2], "6", "3", "10", "5", "16", "8", "4", "2", "1")
}

func TestCycleAvoidAndTargetOnCycle(t *testing.T) {
	r := runJSON(t, forbidden, 0)
	if r.Status != cycle || len(r.Results) != 1 {
		t.Fatalf("unexpected report: %+v", r)
	}
	c := r.Results[0]
	if c.Seed != "0" || c.Status != cycle || *c.Step != 3 || *c.Prefix != 1 || c.Period != 2 || c.Value != "1" {
		t.Fatalf("unexpected cycle: %+v", c)
	}
	assertTrace(t, c, "0", "1", "2", "1")
	containing := strings.Replace(forbidden, `"target":["=","x",3]`, `"target":["=","x",2]`, 1)
	r = runJSON(t, containing, 0)
	if r.Status != allHit || r.MemoHits != 3 || len(r.Results) != 4 {
		t.Fatalf("unexpected report: %+v", r)
	}
	for i, want := range []int{2, 1, 0, 2} {
		got := r.Results[i]
		if got.Status != hit || *got.Step != want || got.Prefix != nil {
			t.Fatalf("seed %d: %+v", i, got)
		}
	}
}

func TestCycleMemoRotatesEntryForEachSeed(t *testing.T) {
	raw := strings.Replace(strings.Replace(forbidden, "cycle_avoid", "reach_target", 1), `["=","x",3]`, "false", 1)
	r := runJSON(t, raw, 0)
	if r.Status != cycle || len(r.Results) != 4 || r.MemoHits != 3 || r.Transitions != 4 {
		t.Fatalf("unexpected report: %+v", r)
	}
	for i, want := range [][]string{{"0", "1", "2", "1"}, {"1", "2", "1"}, {"2", "1", "2"}, {"3", "1", "2", "1"}} {
		got := r.Results[i]
		if *got.Step != len(want)-1 || *got.Prefix != len(want)-3 || got.Period != 2 || got.Value != want[len(want)-1] {
			t.Fatalf("seed %d: %+v", i, got)
		}
		assertTrace(t, got, want...)
	}
}

func TestEmitLeanProofs(t *testing.T) {
	cases := []struct {
		name, spec, wrapper string
		want                []string
	}{
		{"cycle", forbidden, "oma", []string{"theorem OMA.disproof", "Function.iterate_add_apply", "induction q with", "Nat.mod_add_div", "Nat.mod_lt", "orbit0_closed", "orbit0_never", "orbit0_avoid_3"}},
		{"hit", collatz, "standalone", []string{"theorem orbit_certificate", "orbit_certificate_3", "orbit0_hit", "orbit2_avoid_8", "orbitStep^[8]", "decide +kernel"}},
		{"hit OMA", collatz, "oma", []string{"theorem OMA.solution :", "theorem OMA.solution_3 :", "∃ k"}},
		{"fixed chunks", fixedSpec("nat", `"x"`, "1", 17), "standalone", []string{"orbitStep^[16]", "orbitStep^[17]", "Function.iterate_add_apply", "decide +kernel"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out, _ := invoke(t, tc.spec, 0, "-spec", "-", "-format", "lean", "-wrapper", tc.wrapper)
			again, _ := invoke(t, tc.spec, 0, "-spec", "-", "-format", "lean", "-wrapper", tc.wrapper)
			if out != again {
				t.Fatal("Lean output changed between identical invocations")
			}
			for _, fragment := range tc.want {
				if !strings.Contains(out, fragment) {
					t.Errorf("missing %q", fragment)
				}
			}
			for _, bad := range []string{"sorry", "admit", "native_decide", "axiom "} {
				if strings.Contains(out, bad) {
					t.Errorf("unexpected %q in certificate", bad)
				}
			}
		})
	}
}

func fixedSpec(domain, expr, seed string, steps int) string {
	return fmt.Sprintf(`{"id":"fixed","mode":"fixed_steps","domain":%q,"step":%s,"seeds":[%s],
		"steps":%d,"max_steps":100,"max_bits":256,"max_states":100}`, domain, expr, seed, steps)
}

func TestDigitProductElevenSteps(t *testing.T) {
	r := runJSON(t, fixedSpec("nat", `["digit_prod","x",10]`, "277777788888899", 11), 0)
	res := r.Results[0]
	if r.Status != fixed || *res.Step != 11 || res.Value != "0" {
		t.Fatalf("unexpected result: %+v", res)
	}
	assertTrace(t, res, "277777788888899", "4996238671872", "438939648", "4478976", "338688",
		"27648", "2688", "768", "336", "54", "20", "0")
}

func TestRecurrenceUsesCompleteWindow(t *testing.T) {
	raw := `{"id":"fib","mode":"reach_target","domain":"nat",
		"step":{"initial":[0],"next":["+","x","x1"]},"target":["=","x",3],
		"seeds":[1],"max_steps":5,"max_bits":5,"max_states":5}`
	r := runJSON(t, raw, 0)
	item := r.Results[0]
	want := []any{[]any{"1", "0"}, []any{"1", "1"}, []any{"2", "1"}, []any{"3", "2"}}
	if item.Status != hit || *item.Step != 3 || !reflect.DeepEqual(item.Trace, want) {
		t.Fatalf("unexpected recurrence: %+v", item)
	}
}

func TestExactOperators(t *testing.T) {
	for _, tc := range []struct {
		domain, operator, want string
	}{
		{"nat", `["nat_sub",2,5]`, "0"},
		{"int", `["nat_sub",2,-5]`, "7"},
		{"int", `["int_sub",-2,5]`, "-7"},
		{"int", `["-",-2,5]`, "-7"},
		{"int", `["div",-7,3]`, "-3"},
		{"int", `["div",-7,-3]`, "3"},
		{"int", `["mod",-7,-3]`, "2"},
		{"nat", `["div",12,0]`, "0"},
		{"int", `["mod",-12,0]`, "-12"},
		{"nat", `["+",18446744073709551616,"18446744073709551616"]`, "36893488147419103232"},
		{"int", `["*",18446744073709551616,-2]`, "-36893488147419103232"},
		{"int", `["pow",-3,3]`, "-27"},
		{"int", `["pow",123,-1]`, "1"},
		{"int", `["gcd",-18,24]`, "6"},
		{"int", `["isqrt",-81]`, "0"},
		{"nat", `["isqrt",18446744073709551616]`, "4294967296"},
		{"nat", `["digit_sum",12345,10]`, "15"},
		{"int", `["digit_sum",-12345,10]`, "15"},
		{"nat", `["digit_prod",0,10]`, "1"},
		{"nat", `["digit_prod",245,10]`, "40"},
		{"nat", `["digit_len",12,2]`, "4"},
		{"nat", `["digit_len",0,10]`, "0"},
		{"nat", `["reverse_digits",1200,10]`, "21"},
		{"nat", `["reverse_digits",57,1]`, "57"},
		{"int", `["digit_sum",57,-2]`, "57"},
		{"nat", `["smallest_prime_factor",91]`, "7"},
		{"nat", `["largest_prime_factor",98]`, "7"},
		{"int", `["omega_distinct",-360]`, "3"},
		{"nat", `["big_omega",360]`, "6"},
		{"nat", `["smallest_prime_factor",1]`, "0"},
		{"nat", `["largest_prime_factor",0]`, "0"},
		{"nat", `["phi",36]`, "12"},
		{"nat", `["phi",0]`, "0"},
		{"nat", `["phi",1]`, "1"},
		{"nat", `["sigma1",12]`, "28"},
		{"nat", `["sigma1",0]`, "0"},
		{"nat", `["sigma1",1]`, "1"},
		{"nat", `["sigma1",13835058055282163712]`, "36893488147419103228"},
		{"nat", `["if",["prime",97],7,9]`, "7"},
		{"nat", `["if",["prime",341],7,9]`, "9"},
		{"int", `["if",["composite",-4],7,9]`, "9"},
		{"nat", `["if",["composite",1],7,9]`, "9"},
		{"nat", `["if",["composite",49],7,9]`, "7"},
		{"int", `["if",["is_square",-9],7,9]`, "9"},
		{"nat", `["if",["is_square",81],7,9]`, "7"},
		{"nat", `["if",["dvd",0,0],7,9]`, "7"},
		{"nat", `["if",["dvd",0,1],7,9]`, "9"},
		{"int", `["if",["dvd",-3,-9],7,9]`, "7"},
		{"nat", `["if",["and",["!=",5,4],["or",["not",["<=",5,4]],[">=",4,5]]],7,9]`, "7"},
		{"nat", `["if",[">",4,5],7,9]`, "9"},
		{"nat", `["if",["or",true,["prime",18446744073709551617]],7,9]`, "7"},
		{"nat", `["if",["and",false,["prime",18446744073709551617]],7,9]`, "9"},
		{"nat", `["if",true,7,["pow",5,1000001]]`, "7"},
	} {
		t.Run(tc.operator, func(t *testing.T) {
			r := runJSON(t, fixedSpec(tc.domain, tc.operator, "0", 1), 0)
			if r.Results[0].Value != tc.want {
				t.Fatalf("got %v, want %s", r.Results[0].Value, tc.want)
			}
		})
	}
}

func TestBudgetsAndEndpointBoundaries(t *testing.T) {
	for _, tc := range []struct {
		expr, seed, target  string
		steps, bits, states int
		status, budget      string
		code                int
	}{
		{`["+","x",1]`, "0", `["=","x",3]`, 2, 8, 10, unresolved, "max_steps", 1},
		{`["+","x",1]`, "0", `["=","x",3]`, 3, 8, 4, hit, "", 0},
		{`["+","x",1]`, "3", `["=","x",4]`, 2, 2, 10, unresolved, "max_bits", 1},
		{`"x"`, "4", `true`, 2, 2, 10, unresolved, "max_bits", 1},
		{`"x"`, "0", `["=","x",4]`, 2, 2, 10, unresolved, "max_bits", 1},
		{`["mod",["*","x",2],2]`, "2", `["=","x",0]`, 2, 2, 10, unresolved, "max_bits", 1},
		{`["+","x",1]`, "0", `["=","x",3]`, 3, 8, 3, unresolved, "max_states", 1},
		{`"x"`, "0", `false`, 1, 1, 1, cycle, "", 0},
		{`"x"`, "0", `true`, 1, 1, 1, hit, "", 0},
		{`["pow",2,1000001]`, "0", `false`, 2, 32, 10, unresolved, "pow exponent limit", 1},
		{`"x"`, "18446744073709551617", `["prime","x"]`, 2, 128, 10, unresolved, "factorization work limit", 1},
	} {
		raw := fmt.Sprintf(`{"id":"bounds","mode":"reach_target","domain":"nat","step":%s,"target":%s,
		  "seeds":[%s],"max_steps":%d,"max_bits":%d,"max_states":%d}`,
			tc.expr, tc.target, tc.seed, tc.steps, tc.bits, tc.states)
		t.Run(raw, func(t *testing.T) {
			r := runJSON(t, raw, tc.code)
			if r.Status != tc.status || r.Results[0].Budget != tc.budget {
				t.Fatalf("unexpected report: %+v", r)
			}
			if tc.code == 1 && (r.Results[0].Step != nil || r.Results[0].Prefix != nil || r.Results[0].Trace != nil) {
				t.Fatalf("unresolved result made a claim: %+v", r.Results[0])
			}
		})
	}
	for _, target := range []string{`["=","x",2]`, "false"} {
		raw := fmt.Sprintf(`{"id":"memo-budget","mode":"reach_target","domain":"nat",
		  "step":["if",["<","x",2],["+","x",1],["if",["=","x",2],1,0]],
		  "target":%s,"seeds":[0,3],"max_steps":3,"max_bits":8,"max_states":10}`, target)
		want, code := hit, 0
		if target == "false" {
			want, code = cycle, 1
		}
		r := runJSON(t, raw, code)
		if r.Results[0].Status != want || (code == 1 && r.Results[1].Budget != "max_steps") {
			t.Fatalf("unexpected memo result: %+v", r)
		}
		r = runJSON(t, strings.Replace(raw, `"max_steps":3`, `"max_steps":2`, 1), 1)
		if r.Results[1].Budget != "max_steps" {
			t.Fatalf("memo or replay crossed max_steps: %+v", r)
		}
	}
}

func TestTraceCapAndFixedZero(t *testing.T) {
	r := runJSON(t, strings.Replace(collatz, `"max_states":50`, `"max_states":50,"max_trace_len":7`, 1), 0)
	if r.Results[2].Trace != nil || r.Results[2].Value != "1" || len(r.Results[1].Trace) != 8 {
		t.Fatalf("unexpected trace cap: %+v", r.Results)
	}
	r = runJSON(t, fixedSpec("int", `["pow",9,1000001]`, "-1", 0), 0)
	assertTrace(t, r.Results[0], "-1")
	if *r.Results[0].Step != 0 || r.Transitions != 0 {
		t.Fatalf("unexpected zero-step result: %+v", r)
	}
}

func TestCycleSearchCanFindWitnessAfterUnresolvedSeed(t *testing.T) {
	raw := `{"id":"later","mode":"cycle_avoid","domain":"nat",
	  "step":["if",["=","x",1],1,["+",256,"x"]],"target":false,
	  "seeds":{"min":0,"max":2},"max_steps":2,"max_bits":8,"max_states":5}`
	r := runJSON(t, raw, 0)
	if r.Status != cycle || len(r.Results) != 2 || r.Results[0].Status != unresolved || r.Results[1].Status != cycle {
		t.Fatalf("unexpected report: %+v", r)
	}
}

func TestSchemaRefusals(t *testing.T) {
	for _, tc := range []struct{ old, replacement string }{
		{`, "max_steps":50`, ""},
		{`, "max_bits":32`, ""},
		{`, "max_states":50`, ""},
		{`"max_steps":50`, `"max_steps":null`},
		{`"max_steps":50`, `"max_steps":0`},
		{`"max_bits":32`, `"max_bits":-1`},
		{`"max_states":50`, `"max_states":1e1`},
		{`"max_states":50`, `"max_states":"50"`},
		{`"max_states":50`, `"max_states":50,"max_states":1`},
		{`"max_bits":32`, `"max_Bits":32`},
		{`[6,3,1,3]`, `{"min":0,"min":1,"max":3}`},
		{`[6,3,1,3]`, `{"min":4,"max":3}`},
		{`[6,3,1,3]`, `{"min":0,"max":1000000}`},
		{`[6,3,1,3]`, `[]`},
		{`[6,3,1,3]`, `[-1]`},
		{`[6,3,1,3]`, `[1.0]`},
		{`[6,3,1,3]`, `null`},
		{`["div","x",2]`, `["div","x"]`},
		{`["div","x",2]`, `["div","x1",2]`},
		{`["div","x",2]`, `["int_sub","x",2]`},
		{`["div","x",2]`, `["pow",9,true]`},
		{`["=","x",1]`, `["+",1,1]`},
		{`"id":"collatz"`, `"id":"a\nimport Leak"`},
	} {
		t.Run(tc.replacement, func(t *testing.T) {
			raw := strings.Replace(collatz, tc.old, tc.replacement, 1)
			if raw == collatz {
				t.Fatalf("missing schema test mutation %s", tc.old)
			}
			invoke(t, raw, 2, "-spec", "-")
		})
	}
	for _, bad := range []string{collatz + "{}", collatz + "\xff", "null", "[]", "{", `{"bad":` + strings.Repeat("[", 140) + "0" + strings.Repeat("]", 140) + "}"} {
		invoke(t, bad, 2, "-spec", "-")
	}
	invoke(t, collatz, 2, "-spec", "-", "-emit", "")
	invoke(t, collatz, 2, "-spec", "-", "-force")
	invoke(t, collatz, 2, "-spec", "-", "-wrapper", "other")
	invoke(t, collatz, 2, "-spec", "-", "-format", "other")
	invoke(t, collatz, 1, "-spec", "-", "-max-bytes", "1")
}

func TestEmitSafetyAndFormatSeparation(t *testing.T) {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	write := func(path, data string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	read := func(path string) string {
		t.Helper()
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(raw)
	}
	specPath, cert := filepath.Join(dir, "orbit.json"), filepath.Join(dir, "orbit.lean")
	write(specPath, forbidden)
	markdown, _ := invoke(t, "", 0, "-spec", specPath, "-format", "markdown", "-emit", cert)
	if !strings.Contains(markdown, "| 0 | cycle_avoiding_target | 3 | 1 | 1 | 2 |") || strings.Contains(markdown, "import Mathlib") {
		t.Fatalf("unexpected Markdown: %s", markdown)
	}
	first := read(cert)
	if !strings.HasPrefix(first, "import Mathlib.Logic.Function.Iterate") {
		t.Fatalf("unexpected certificate: %s", first)
	}
	invoke(t, "", 1, "-spec", specPath, "-emit", cert)
	out, _ := invoke(t, "", 0, "-spec", specPath, "-format", "lean", "-emit", cert, "-force")
	if first != out || out != read(cert) {
		t.Fatal("certificate changed between output routes")
	}
	info, err := os.Stat(cert)
	if err != nil || info.Mode().Perm() != 0o600 {
		t.Fatalf("certificate permissions: %v, %v", info, err)
	}

	original := filepath.Join(dir, "original")
	write(original, "unchanged")
	symlink, hardlink, symlinkDir := filepath.Join(dir, "symlink"), filepath.Join(dir, "hardlink"), filepath.Join(dir, "parent")
	if err := os.Symlink(original, symlink); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(original, hardlink); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(dir, symlinkDir); err != nil {
		t.Fatal(err)
	}
	inputAlias := filepath.Join(dir, "alias.json")
	if err := os.Link(specPath, inputAlias); err != nil {
		t.Fatal(err)
	}
	for _, dest := range []string{specPath, inputAlias, symlink, hardlink, filepath.Join(symlinkDir, "new.lean"), dir, dir + "/../new.lean"} {
		invoke(t, "", 1, "-spec", specPath, "-emit", dest, "-force")
	}
	input, err := os.Open(specPath)
	if err != nil {
		t.Fatal(err)
	}
	defer input.Close()
	if code := run([]string{"-spec", "-", "-emit", specPath, "-force"}, input, &bytes.Buffer{}, &bytes.Buffer{}); code != 1 {
		t.Fatalf("stdin input alias exit %d", code)
	}
	if read(original) != "unchanged" || read(specPath) != forbidden {
		t.Fatal("rejected emits changed an existing file")
	}
	missing := filepath.Join(dir, "unresolved.lean")
	invoke(t, strings.Replace(forbidden, `"max_steps":10`, `"max_steps":1`, 1), 1, "-spec", "-", "-emit", missing)
	if _, err := os.Lstat(missing); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("destination exists after unresolved replay: %v", err)
	}
	staged, err := filepath.Glob(filepath.Join(dir, ".orbit-cert-*"))
	if err != nil || len(staged) != 0 {
		t.Fatalf("staged files left behind: %v, %v", staged, err)
	}
}

func TestFixedStepsRespectsMaxSteps(t *testing.T) {
	spec := `{"id":"fixed_budget","mode":"fixed_steps","domain":"nat","step":["+","x",1],"seeds":[0],"steps":10,"max_steps":3,"max_bits":64,"max_states":100}`
	r := runJSON(t, spec, 1)
	if r.Status != unresolved || len(r.Results) != 1 || r.Results[0].Budget != "max_steps" || r.Transitions != 3 {
		t.Fatalf("fixed_steps budget result = %+v, want unresolved max_steps with 3 transitions", r)
	}
}
