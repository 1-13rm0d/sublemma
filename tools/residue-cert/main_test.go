package main

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

const erdosClasses = `[{"residue":0,"modulus":2},{"residue":0,"modulus":3},{"residue":1,"modulus":4},{"residue":5,"modulus":6},{"residue":7,"modulus":12}]`

func coverSpec(classes, bound, options string) string {
	return fmt.Sprintf(`{"mode":"covering","classes":%s,"max_lcm":%s%s}`, classes, bound, options)
}

func invoke(raw string, args ...string) (int, string, string) {
	var out, errOut bytes.Buffer
	args = append([]string{"-spec", "-"}, args...)
	code := run(args, strings.NewReader(raw), &out, &errOut)
	return code, out.String(), errOut.String()
}

func result(t *testing.T, raw string) report {
	t.Helper()
	code, out, errOut := invoke(raw)
	if code != 0 || errOut != "" {
		t.Fatalf("exit %d, stderr %q", code, errOut)
	}
	var got report
	if err := json.Unmarshal([]byte(out), &got); err != nil {
		t.Fatal(err)
	}
	return got
}

func TestCovering(t *testing.T) {
	t.Parallel()
	got := result(t, coverSpec(erdosClasses, "12", `,"distinct_moduli":true`))
	wantIndices := []int{0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 3}
	wantQuotients := []int{6, 4, 3, 2, 1}
	if got.Status != "covered" || got.Covering.LCM != 12 || !slices.Equal(got.Covering.Cover, wantIndices) {
		t.Fatalf("unexpected cover: %+v", got.Covering)
	}
	for i, class := range got.Covering.Classes {
		if class.Quotient != wantQuotients[i] || class.Modulus*class.Quotient != 12 {
			t.Fatalf("class %d divisibility: %+v", i, class)
		}
	}
	for x, i := range got.Covering.Cover {
		class := got.Covering.Classes[i]
		if x%class.Modulus != class.Residue {
			t.Fatalf("residue %d assigned invalid class %d", x, i)
		}
	}
}

func TestCoverMutation(t *testing.T) {
	t.Parallel()
	spec := coverSpec(strings.Replace(erdosClasses, `,{"residue":7,"modulus":12}`, "", 1), "12", "")
	got := result(t, spec)
	want := []coverFailure{{0, 1, 0}, {1, 1, 0}, {2, 3, 1}, {3, 1, 5}}
	if got.Status != "uncovered" || got.Covering.Uncovered == nil || *got.Covering.Uncovered != 7 ||
		got.Covering.Failures == nil || !slices.Equal(*got.Covering.Failures, want) {
		t.Fatalf("unexpected gap: %+v", got.Covering)
	}
}

func TestCoverCanonicalAndEmpty(t *testing.T) {
	t.Parallel()
	cases := []struct {
		classes, opts string
		period, gap   int
		want          []coverFailure
	}{
		{`[{"residue":-1,"modulus":5}]`, `,"odd_moduli":true,"min_modulus":5`, 5, 0, []coverFailure{{0, 0, 4}}},
		{`[]`, "", 1, 0, []coverFailure{}},
	}
	for _, tc := range cases {
		got := result(t, coverSpec(tc.classes, "5", tc.opts)).Covering
		if got.LCM != tc.period || got.Uncovered == nil || *got.Uncovered != tc.gap ||
			got.Failures == nil || !reflect.DeepEqual(*got.Failures, tc.want) {
			t.Fatalf("unexpected gap: %+v", got)
		}
	}
}

func TestInputErrors(t *testing.T) {
	t.Parallel()
	var cases = []struct {
		name, raw string
		code      int
		message   string
	}{
		{"zero modulus", coverSpec(`[{"residue":0,"modulus":0}]`, "9", ""), 2, "positive modulus"},
		{"negative modulus", coverSpec(`[{"residue":0,"modulus":-2}]`, "9", ""), 2, "positive modulus"},
		{"missing residue", coverSpec(`[{"modulus":2}]`, "9", ""), 2, "needs a residue"},
		{"null residue", coverSpec(`[{"residue":null,"modulus":2}]`, "9", ""), 2, "null"},
		{"duplicate", coverSpec(`[{"residue":0,"modulus":2,"modulus":3}]`, "9", ""), 2, "duplicate field"},
		{"escaped duplicate", coverSpec(`[{"residue":0,"modulus":2,"modul\u0075s":3}]`, "9", ""), 2, "duplicate field"},
		{"unknown nested", coverSpec(`[{"residue":0,"modulus":2,"extra":0}]`, "9", ""), 2, "unknown field"},
		{"case folded", coverSpec(`[{"Residue":0,"modulus":2}]`, "9", ""), 2, "invalid field name"},
		{"wrong mode field", coverSpec(erdosClasses, "12", `,"target":1`), 2, "unknown field"},
		{"noninteger", coverSpec(erdosClasses, "12.0", ""), 2, "spec"},
		{"extra value", coverSpec(erdosClasses, "12", "") + " {}", 2, "single object"},
		{"malformed", `{"mode":`, 2, "spec"},
		{"distinct", coverSpec(`[{"residue":1,"modulus":3},{"residue":0,"modulus":3}]`, "9", `,"distinct_moduli":true`), 2, "repeats"},
		{"odd", coverSpec(erdosClasses, "12", `,"odd_moduli":true`), 2, "even modulus"},
		{"minimum", coverSpec(erdosClasses, "12", `,"min_modulus":3`), 2, "below min_modulus"},
		{"nonpositive minimum", coverSpec(erdosClasses, "12", `,"min_modulus":0`), 2, "min_modulus"},
		{"lcm budget", coverSpec(erdosClasses, "11", ""), 1, "budget_exceeded"},
		{"wide modulus", coverSpec(`[{"residue":0,"modulus":18446744073709551617}]`, "12", ""), 1, "18446744073709551617"},
		{"budget no wrap", coverSpec(`[{"residue":0,"modulus":100000},{"residue":0,"modulus":99999}]`, "99999999999", ""), 1, "9999900000"},
		{"obstruction zero", obstructionInput(0, 9, x, []int{2}), 2, "positive modulus"},
		{"modulus budget", obstructionInput(9, 8, x, []int{2}), 1, "budget_exceeded"},
		{"unknown variable", obstructionInput(9, 9, obj{"op": "var", "name": "y"}, []int{2}), 2, "declared name"},
		{"extra operand field", obstructionInput(9, 9, obj{"op": "const", "value": 2, "name": ""}, []int{2}), 2, "only value"},
		{"mod zero", obstructionInput(9, 9, op("mod", x, integer(0)), []int{2}), 2, "positive"},
		{"dynamic mod zero", obstructionInput(9, 9, op("mod", integer(6), x), []int{2}), 2, "tuple [0]"},
		{"negative exponent", obstructionInput(9, 9, op("pow", x, integer(-1)), []int{2}), 2, "nonnegative"},
		{"exact power size", obstructionInput(9, 9, op("pow", integer(3), integer(100000)), []int{2}), 1, "budget_exceeded"},
		{"tuple work", obstructionInput(9, 9, x, []int{2}, obj{"max_assignments": 8}), 1, "budget_exceeded"},
		{"empty targets", obstructionInput(9, 9, x, []int{}), 2, "at least one"},
		{"bad predicate", obstructionInput(9, 9, x, obj{"op": "=", "residues": []int{0, 1}}), 2, "exactly one residue"},
		{"power range", `{"mode":"power_lift","base":3,"range":{"min":7,"max":2}}`, 2, "2 <= min <= max"},
		{"power selectors", `{"mode":"power_lift","base":3,"candidates":[7],"range":{"min":2,"max":3}}`, 2, "exactly one"},
		{"power duplicate", `{"mode":"power_lift","base":3,"candidates":[7,7]}`, 2, "duplicate candidate"},
		{"power offset", `{"mode":"power_lift","base":3,"candidates":[7],"exponent_offset":-8}`, 2, "negative exponent"},
		{"power lift", `{"mode":"power_lift","base":3,"candidates":[7],"lift":-1}`, 2, "positive"},
		{"power large lift", `{"mode":"power_lift","base":3,"candidates":[7],"lift":4096}`, 1, "budget_exceeded"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			code, out, errOut := invoke(tc.raw)
			if code != tc.code || out != "" || !strings.Contains(errOut, tc.message) {
				t.Fatalf("exit=%d, stdout=%q, stderr=%q", code, out, errOut)
			}
		})
	}
}

type obj = map[string]any

var x = obj{"op": "var", "name": "x"}

func integer(v int) obj { return obj{"op": "const", "value": v} }

func op(name string, args ...obj) obj { return obj{"op": name, "args": args} }

func obstructionInput(modulus, maxModulus int, expression obj, target any, extra ...obj) string {
	spec := obj{"mode": "obstruction", "modulus": modulus, "max_modulus": maxModulus, "variables": []obj{{"name": "x"}}, "expression": expression}
	switch target := target.(type) {
	case obj:
		spec["predicate"] = target
	case []int:
		spec["targets"] = target
	}
	for _, overrides := range extra {
		for key, value := range overrides {
			spec[key] = value
		}
	}
	raw, err := json.Marshal(spec)
	if err != nil {
		panic(err)
	}
	return string(raw)
}

func TestSquareObstructionAndWitness(t *testing.T) {
	t.Parallel()
	expression := op("pow", x, integer(2))
	got := result(t, obstructionInput(9, 9, expression, []int{2}))
	if got.Status != "obstructed" || got.Obstruction.Witness != nil {
		t.Fatalf("unexpected status %q", got.Status)
	}
	want := []int{0, 1, 4, 0, 7, 7, 0, 4, 1}
	if len(got.Obstruction.Table) != len(want) {
		t.Fatalf("table size %d", len(got.Obstruction.Table))
	}
	for i, row := range got.Obstruction.Table {
		if !slices.Equal(row.Tuple, []int{i}) || row.Residue != want[i] {
			t.Fatalf("row %d: %+v", i, row)
		}
	}
	parents := []assignment{{[]int{0}, 0}, {[]int{1}, 1}, {[]int{2}, 4}, {[]int{4}, 7}}
	if !reflect.DeepEqual(got.Obstruction.Reached, parents) {
		t.Fatalf("parents: %+v", got.Obstruction.Reached)
	}

	reachable := result(t, obstructionInput(9, 9, expression, []int{-5}))
	if reachable.Status != "reachable" || !reflect.DeepEqual(reachable.Obstruction.Witness, &parents[2]) ||
		!reflect.DeepEqual(reachable.Obstruction.Table, got.Obstruction.Table) {
		t.Fatalf("unexpected witness: %+v", reachable.Obstruction)
	}
}

func TestFiveResidueIdentity(t *testing.T) {
	t.Parallel()
	lhs, rhs := integer(1), op("+", op("+", integer(1), op("*", integer(2), x)), op("*", integer(2), op("pow", x, integer(4))))
	for k := 1; k < 5; k++ {
		lhs = op("+", lhs, op("pow", x, integer(k*k)))
	}
	diff := op("-", lhs, rhs)
	p := obj{"op": "!=", "residues": []int{0}}
	got := result(t, obstructionInput(5, 5, diff, p))
	if got.Status != "obstructed" || len(got.Obstruction.Table) != 5 {
		t.Fatalf("identity: %+v", got.Obstruction)
	}
	for _, row := range got.Obstruction.Table {
		if row.Residue != 0 {
			t.Fatalf("identity failed at %v", row.Tuple)
		}
	}
	mutated := result(t, obstructionInput(5, 5, op("+", diff, integer(1)), p))
	if mutated.Status != "reachable" || !reflect.DeepEqual(mutated.Obstruction.Witness, &assignment{[]int{0}, 1}) {
		t.Fatalf("mutated identity should fail: %+v", mutated.Obstruction)
	}
}

func TestRestrictedCartesianProduct(t *testing.T) {
	t.Parallel()
	y := obj{"op": "var", "name": "y"}
	// (-3)^x mod 5, followed by exact subtraction and an inner mod.
	expr := op("mod", op("-", op("powmod", integer(-3), x, integer(5)), y), integer(7))
	domains := obj{"variables": []obj{{"name": "x", "residues": []int{-2, 0, 6}}, {"name": "y", "residues": []int{1, 3}}}}
	got := result(t, obstructionInput(8, 8, expr, obj{"op": "=", "residues": []int{2}}, domains))
	want := []assignment{{[]int{0, 1}, 0}, {[]int{0, 3}, 5}, {[]int{6, 1}, 3}, {[]int{6, 3}, 1}}
	if got.Status != "obstructed" || !reflect.DeepEqual(got.Obstruction.Table, want) {
		t.Fatalf("table: %+v", got.Obstruction.Table)
	}
	empty := obj{"variables": []obj{{"name": "x"}, {"name": "y", "residues": []int{}}}, "max_assignments": 1}
	got = result(t, obstructionInput(8, 8, expr, []int{0}, empty))
	if got.Status != "obstructed" || got.Obstruction.Table == nil || len(got.Obstruction.Table) != 0 || got.Obstruction.Reached == nil {
		t.Fatalf("expected explicit empty table: %+v", got.Obstruction)
	}
}

func TestPowerLiftCorpus(t *testing.T) {
	t.Parallel()
	got := result(t, `{"mode":"power_lift","base":3,"filter":"primes","lift":3,"range":{"min":2,"max":10000}}`)
	res := got.PowerLift
	if got.Status != "exhausted" || len(res.Checked) != 1229 || len(res.Hits) != 0 {
		t.Fatalf("status=%s, count=%d, hits=%v", got.Status, len(res.Checked), res.Hits)
	}
	i := 0
	for n := int64(2); n <= 10000; n++ {
		prime := true
		for d := int64(2); d*d <= n; d++ {
			if n%d == 0 {
				prime = false
				break
			}
		}
		if !prime {
			continue
		}
		row := res.Checked[i]
		if row.Candidate.Int64() != n || row.Modulus.Int64() != n*n*n || row.Exponent.Int64() != n-1 ||
			row.Residue.Cmp(new(big.Int).Exp(big.NewInt(3), row.Exponent, row.Modulus)) != 0 {
			t.Fatalf("row %d: %+v", i, row)
		}
		i++
	}
	if i != len(res.Checked) {
		t.Fatalf("checked %d prime rows", i)
	}
}

func TestPseudoprimeAndSquaringTranscript(t *testing.T) {
	t.Parallel()
	got := result(t, `{"mode":"power_lift","base":3,"filter":"composites","candidates":[7,9,91]}`)
	if got.Status != "found" || !slices.Equal(got.PowerLift.Hits, []int{1}) || len(got.PowerLift.Checked) != 2 {
		t.Fatalf("power result: %+v", got.PowerLift)
	}
	row := got.PowerLift.Checked[1]
	if row.Candidate.Int64() != 91 || row.Factor != 7 || row.Exponent.Int64() != 90 || row.Residue.Int64() != 1 {
		t.Fatalf("pseudoprime witness: %+v", row)
	}
	factor, acc := int64(3), int64(1)
	for i, step := range row.Steps {
		bit := (90>>i)&1 != 0
		if bit {
			acc = (acc * factor) % 91
		}
		if step.Multiply != bit || step.Factor.Int64() != factor || step.Accumulator.Int64() != acc {
			t.Fatalf("step %d: %+v", i, step)
		}
		factor = (factor * factor) % 91
	}
	if len(row.Steps) != 7 || acc != 1 {
		t.Fatalf("unexpected transcript length/residue: %d/%d", len(row.Steps), acc)
	}
	zero := result(t, `{"mode":"power_lift","base":-5,"candidates":[8],"exponent":0,"target":-7}`)
	if zero.Status != "found" || len(zero.PowerLift.Checked[0].Steps) != 0 {
		t.Fatalf("zero exponent control: %+v", zero.PowerLift)
	}
}

func TestPseudoprimeShapeAndWideModulus(t *testing.T) {
	t.Parallel()
	var candidates []string
	for k := 1; k <= 31; k++ {
		candidates = append(candidates, strconv.Itoa(k*k*k*k+1))
	}
	raw := fmt.Sprintf(`{"mode":"power_lift","base":3,"filter":"composites","candidates":[%s]}`, strings.Join(candidates, ","))
	got := result(t, raw)
	if got.Status != "exhausted" || len(got.PowerLift.Checked) != 23 || len(got.PowerLift.Hits) != 0 {
		t.Fatalf("unexpected result for bounded k^4+1 candidates: %s, rows=%d", got.Status, len(got.PowerLift.Checked))
	}
	wide := result(t, `{"mode":"power_lift","base":-2,"candidates":[18446744073709551617],"lift":2,"exponent":3,"target":-8}`)
	row := wide.PowerLift.Checked[0]
	if wide.Status != "found" || row.Modulus.String() != "340282366920938463500268095579187314689" ||
		row.Residue.String() != "340282366920938463500268095579187314681" {
		t.Fatalf("incorrect wide modular power: %+v", row)
	}
}

func TestLeanAndMarkdown(t *testing.T) {
	t.Parallel()
	specs := []struct{ raw, token, theorem string }{
		{coverSpec(erdosClasses, "12", ""), "Int.emod_emod_of_dvd", "ResidueCert.covered"},
		{coverSpec(`[]`, "1", ""), "∃ n : Int, ∀ i : Class, ¬ n ≡ residue i [ZMOD modulus i]", "ResidueCert.uncovered"},
		{obstructionInput(9, 9, op("pow", x, integer(2)), []int{2}), "∀ (x1 : ZMod 9)", "ResidueCert.obstructed"},
		{obstructionInput(9, 9, op("powmod", integer(3), x, integer(7)), []int{2}), "modPower_eq", "ResidueCert.reachable"},
		{`{"mode":"power_lift","base":3,"filter":"composites","candidates":[91]}`, "candidateFactors", "ResidueCert.found"},
	}
	for _, tc := range specs {
		tc := tc
		t.Run(tc.theorem+"/"+tc.token, func(t *testing.T) {
			t.Parallel()
			args := []string{"-format", "lean"}
			var formatted bytes.Buffer
			if err := json.Indent(&formatted, []byte(tc.raw), "", "  "); err != nil {
				t.Fatal(err)
			}
			code, lean, stderr := invoke(formatted.String(), args...)
			again, duplicate, _ := invoke(tc.raw, args...)
			if code != 0 || again != 0 || stderr != "" || lean != duplicate ||
				!strings.Contains(lean, tc.token) || !strings.Contains(lean, "theorem "+tc.theorem+" ") ||
				!strings.Contains(lean, "decide +kernel") {
				t.Fatalf("exit %d, stderr %q, Lean %q", code, stderr, lean)
			}
			for _, bad := range []string{"sorry", "admit", "native_decide", "axiom", "unsafe", "implemented_by"} {
				if strings.Contains(lean, bad) {
					t.Fatalf("forbidden token %s", bad)
				}
			}
		})
	}
	code, out, _ := invoke(specs[0].raw, "-format", "markdown")
	if code != 0 || !strings.Contains(out, "**covered**") {
		t.Fatalf("markdown exit %d output %q", code, out)
	}
}

// Concrete ZMod witnesses must reduce to the same representatives used by
// witnessChecked, including when powmod occurs in different expression slots.
func TestMathlibWitnessRepresentatives(t *testing.T) {
	cases := []struct {
		name   string
		expr   obj
		target int
	}{
		{"plain", op("pow", x, integer(2)), 4},
		{"exponent", op("powmod", integer(3), x, integer(7)), 2},
		{"base", op("powmod", x, integer(2), integer(7)), 4},
		{"nested", op("+", op("powmod", x, integer(2), integer(7)), x), 6},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			spec := obstructionInput(9, 9, tc.expr, []int{tc.target})
			if got := result(t, spec); got.Status != "reachable" {
				t.Fatalf("expected witness, got %s", got.Status)
			}
			code, lean, stderr := invoke(spec, "-format", "lean")
			if code != 0 || stderr != "" {
				t.Fatalf("emit: %d %s", code, stderr)
			}
			if !strings.Contains(lean, "  change ") {
				t.Fatal("witness representative conversion missing")
			}
		})
	}
}

func TestAtomicOutput(t *testing.T) {
	t.Parallel()
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	spec, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	spec = filepath.Join(spec, "input.json")
	content := coverSpec(erdosClasses, "12", "")
	write := func(path, data string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	read := func(path string) string {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	runFile := func(path string, force bool) int {
		t.Helper()
		args := []string{"-spec", spec, "-emit", path}
		if force {
			args = append(args, "-force")
		}
		return run(args, strings.NewReader(""), io.Discard, io.Discard)
	}
	write(spec, content)
	out := filepath.Join(dir, "result.lean")
	if code := runFile(out, false); code != 0 {
		t.Fatalf("create exit %d", code)
	}
	_, lean, _ := invoke(content, "-format", "lean")
	if read(out) != lean {
		t.Fatal("emitted bytes differ")
	}
	write(out, "old")
	if runFile(out, false) != 1 || read(out) != "old" || runFile(out, true) != 0 || read(out) != lean {
		t.Fatal("overwrite policy violated")
	}
	if runFile(spec, true) != 1 || read(spec) != content {
		t.Fatal("spec overwritten")
	}
	hard := filepath.Join(dir, "input-hard")
	if err := os.Link(spec, hard); err != nil {
		t.Fatal(err)
	}
	if runFile(hard, true) != 1 || read(hard) != content {
		t.Fatal("input hard link accepted")
	}
	otherHard := filepath.Join(dir, "output-hard")
	if err := os.Link(out, otherHard); err != nil {
		t.Fatal(err)
	}
	if runFile(otherHard, true) != 1 || runFile(out, true) != 1 {
		t.Fatal("unrelated hard link accepted")
	}
	link := filepath.Join(dir, "link")
	if err := os.Symlink(spec, link); err != nil {
		t.Fatal(err)
	}
	if runFile(link, true) != 1 || read(link) != content {
		t.Fatal("symlink target changed")
	}
	alias := filepath.Join(dir, "alias")
	if err := os.Symlink(filepath.Dir(spec), alias); err != nil {
		t.Fatal(err)
	}
	if runFile(filepath.Join(alias, "new.lean"), true) != 1 || runFile(dir, true) != 1 ||
		runFile(filepath.Join(dir, "missing", "new.lean"), false) != 1 {
		t.Fatal("unsafe output ancestor accepted")
	}
	if code := run([]string{"-spec", filepath.Join(alias, "input.json"), "-emit", spec, "-force"}, nil, io.Discard, io.Discard); code != 1 {
		t.Fatal("input directory alias accepted")
	}
	f, err := os.Open(spec)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	if code := run([]string{"-spec", "-", "-emit", spec, "-force"}, f, io.Discard, io.Discard); code != 1 {
		t.Fatal("redirected stdin alias accepted")
	}
	files, err := filepath.Glob(filepath.Join(dir, ".residue-cert-*"))
	if err != nil || len(files) != 0 {
		t.Fatalf("temporary files: %v, %v", files, err)
	}
}

func TestConcurrentCreate(t *testing.T) {
	t.Parallel()
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	output := filepath.Join(dir, "race.lean")
	done := make(chan int, 8)
	var wg sync.WaitGroup
	for i := 0; i < cap(done); i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			code, _, _ := invoke(coverSpec(erdosClasses, "12", ""), "-emit", output)
			done <- code
		}()
	}
	wg.Wait()
	close(done)
	winners := 0
	for code := range done {
		if code == 0 {
			winners++
		} else if code != 1 {
			t.Fatalf("exit %d", code)
		}
	}
	if winners != 1 {
		t.Fatalf("got %d successful creators", winners)
	}
}

func TestCLIFlags(t *testing.T) {
	t.Parallel()
	for _, args := range [][]string{{"-format", "csv"}, {"-force"}, {"-max-bytes", "0"}, {"unexpected"}, {"-missing"}} {
		if code, _, _ := invoke("", args...); code != 2 {
			t.Errorf("%q exit %d", args, code)
		}
	}
	spec := coverSpec(erdosClasses, "12", "")
	for _, limit := range []int{len(spec) - 1, len(spec)} {
		code, _, _ := invoke(spec, "-max-bytes", strconv.Itoa(limit))
		if (limit == len(spec) && code != 0) || (limit < len(spec) && code != 1) {
			t.Errorf("limit %d exit %d", limit, code)
		}
	}
}

const bareIntModEqShim = `def Int.ModEq (n a b : Int) : Prop := a % n = b % n
notation:50 a " ≡ " b " [ZMOD " n "]" => Int.ModEq n a b
instance (n a b : Int) : Decidable (a ≡ b [ZMOD n]) := inferInstanceAs (Decidable (a % n = b % n))
`

func marshalCoveringSpec(t *testing.T, classes [][2]int, maxLCM int) string {
	t.Helper()
	classObjs := make([]obj, len(classes))
	for i, c := range classes {
		classObjs[i] = obj{"residue": c[0], "modulus": c[1]}
	}
	raw, err := json.Marshal(obj{
		"mode":    "covering",
		"classes": classObjs,
		"max_lcm": maxLCM,
	})
	if err != nil {
		t.Fatal(err)
	}
	return string(raw)
}

func toBareLeanCovering(t *testing.T, src, theoremName string) string {
	t.Helper()
	const header = "import Mathlib.Data.Int.ModEq\nimport Mathlib.Data.Fintype.Basic\n"
	if !strings.HasPrefix(src, header) {
		t.Fatalf("expected Mathlib header in covering Lean output:\n%s", src)
	}
	return bareIntModEqShim + strings.TrimPrefix(src, header) + "\n#print axioms " + theoremName + "\n"
}

func assertLeanKernelRejects(t *testing.T, filename, bareSrc string) {
	t.Helper()
	ran, err := leancore.Check(context.Background(), "", filename, bareSrc)
	if !ran {
		if os.Getenv(leancore.RequireEnvVar) != "" {
			t.Fatalf("%s is set but leancore.Check(%s) did not run: %v", leancore.RequireEnvVar, filename, err)
		}
		t.Logf("leancore.Check(%s): lean not on PATH; skipping tampered-proof rejection check", filename)
		return
	}
	if err == nil {
		t.Fatalf("expected Lean kernel to reject tampered proof %s, but it succeeded", filename)
	}
}

func TestCoveringReducedWitnessPeriod(t *testing.T) {
	t.Parallel()
	for _, redundantMod := range []int{1002, 10000} {
		redundantMod := redundantMod
		t.Run(fmt.Sprintf("redundant_%d", redundantMod), func(t *testing.T) {
			t.Parallel()
			rawSpec := marshalCoveringSpec(t, [][2]int{{0, 2}, {1, 2}, {0, redundantMod}}, redundantMod)
			got := result(t, rawSpec)
			if got.Status != "covered" || got.Covering == nil || got.Covering.LCM != redundantMod {
				t.Fatalf("unexpected report: %+v", got)
			}
			if len(got.Covering.Cover) != redundantMod {
				t.Fatalf("expected full JSON cover length %d, got %d", redundantMod, len(got.Covering.Cover))
			}
			wantClasses := []coverClass{
				{Residue: 0, Modulus: 2, Quotient: redundantMod / 2},
				{Residue: 1, Modulus: 2, Quotient: redundantMod / 2},
				{Residue: 0, Modulus: redundantMod, Quotient: 1},
			}
			if !reflect.DeepEqual(got.Covering.Classes, wantClasses) {
				t.Fatalf("JSON classes changed: got %+v, want %+v", got.Covering.Classes, wantClasses)
			}
			for i, idx := range got.Covering.Cover {
				if idx != got.Covering.Cover[i%2] {
					t.Fatalf("cover[%d]=%d violates period-2 periodicity (cover[%d]=%d)", i, idx, i%2, got.Covering.Cover[i%2])
				}
			}

			code, leanSrc, stderr := invoke(rawSpec, "-format", "lean")
			if code != 0 || stderr != "" {
				t.Fatalf("lean emit exit %d, stderr %q", code, stderr)
			}
			if len(leanSrc) > 1300 {
				t.Fatalf("emitted Lean too large: %d bytes (want <= 1300)", len(leanSrc))
			}
			for _, want := range []string{
				"private abbrev Class := Fin 3",
				"private abbrev Period := Fin 2",
				"private def quotient (i : Class) : Int := (#[1, 1, 0] : Array Int)[i.val]!",
				"private def pick (j : Period) : Class := (#[0, 1] : Array Class)[j.val]!",
				"private theorem quotient_checked : ∀ j : Period, (2 : Int) = modulus (pick j) * quotient (pick j) := by",
				"private theorem divides (j : Period) : modulus (pick j) ∣ (2 : Int) :=",
				"theorem ResidueCert.covered : ∀ n : Int, ∃ i : Class, n ≡ residue i [ZMOD modulus i] := by",
			} {
				if !strings.Contains(leanSrc, want) {
					t.Fatalf("missing %q in emitted Lean:\n%s", want, leanSrc)
				}
			}
			bare := toBareLeanCovering(t, leanSrc, "ResidueCert.covered")
			t.Run("verify", func(t *testing.T) {
				t.Parallel()
				leancore.Verify(t, fmt.Sprintf("covering_redundant_%d.lean", redundantMod), bare)
			})

			if redundantMod == 1002 {
				tamperedPick := strings.Replace(bare, "(#[0, 1] : Array Class)", "(#[0, 0] : Array Class)", 1)
				if tamperedPick == bare {
					t.Fatal("failed to construct tampered pick witness")
				}
				t.Run("tampered_pick", func(t *testing.T) {
					t.Parallel()
					assertLeanKernelRejects(t, "covering_redundant_1002_tampered_pick.lean", tamperedPick)
				})

				tamperedQuotient := strings.Replace(bare, "(#[1, 1, 0] : Array Int)", "(#[1, 2, 0] : Array Int)", 1)
				if tamperedQuotient == bare {
					t.Fatal("failed to construct tampered quotient")
				}
				t.Run("tampered_quotient", func(t *testing.T) {
					t.Parallel()
					assertLeanKernelRejects(t, "covering_redundant_1002_tampered_quotient.lean", tamperedQuotient)
				})
			}
		})
	}
}

func TestCoveringReducedPeriodBoundariesAndControls(t *testing.T) {
	t.Parallel()
	t.Run("unused_middle_class_preserves_indices", func(t *testing.T) {
		t.Parallel()
		rawSpec := marshalCoveringSpec(t, [][2]int{{0, 2}, {0, 1002}, {1, 2}}, 1002)
		got := result(t, rawSpec)
		if got.Status != "covered" || got.Covering.LCM != 1002 {
			t.Fatalf("unexpected report: %+v", got)
		}
		for i, idx := range got.Covering.Cover {
			if idx != got.Covering.Cover[i%2] {
				t.Fatalf("cover[%d]=%d violates period-2 periodicity", i, idx)
			}
		}
		code, leanSrc, stderr := invoke(rawSpec, "-format", "lean")
		if code != 0 || stderr != "" {
			t.Fatalf("lean emit exit %d, stderr %q", code, stderr)
		}
		for _, want := range []string{
			"private abbrev Period := Fin 2",
			"private def quotient (i : Class) : Int := (#[1, 0, 1] : Array Int)[i.val]!",
			"private def pick (j : Period) : Class := (#[0, 2] : Array Class)[j.val]!",
			"theorem ResidueCert.covered : ∀ n : Int, ∃ i : Class, n ≡ residue i [ZMOD modulus i] := by",
		} {
			if !strings.Contains(leanSrc, want) {
				t.Fatalf("missing %q in emitted Lean:\n%s", want, leanSrc)
			}
		}
		leancore.Verify(t, "covering_unused_middle.lean", toBareLeanCovering(t, leanSrc, "ResidueCert.covered"))
	})

	t.Run("modulus_one_period_one", func(t *testing.T) {
		t.Parallel()
		rawSpec := marshalCoveringSpec(t, [][2]int{{0, 1}, {0, 1002}}, 1002)
		got := result(t, rawSpec)
		if got.Status != "covered" || got.Covering.LCM != 1002 {
			t.Fatalf("unexpected report: %+v", got)
		}
		code, leanSrc, stderr := invoke(rawSpec, "-format", "lean")
		if code != 0 || stderr != "" {
			t.Fatalf("lean emit exit %d, stderr %q", code, stderr)
		}
		for _, want := range []string{
			"private abbrev Period := Fin 1",
			"private def quotient (i : Class) : Int := (#[1, 0] : Array Int)[i.val]!",
			"private def pick (j : Period) : Class := (#[0] : Array Class)[j.val]!",
		} {
			if !strings.Contains(leanSrc, want) {
				t.Fatalf("missing %q in emitted Lean:\n%s", want, leanSrc)
			}
		}
		leancore.Verify(t, "covering_period_one.lean", toBareLeanCovering(t, leanSrc, "ResidueCert.covered"))
	})

	t.Run("full_period_erdos_cover", func(t *testing.T) {
		t.Parallel()
		rawSpec := marshalCoveringSpec(t, [][2]int{{0, 2}, {0, 3}, {1, 4}, {5, 6}, {7, 12}}, 12)
		got := result(t, rawSpec)
		if got.Status != "covered" || got.Covering.LCM != 12 {
			t.Fatalf("unexpected report: %+v", got)
		}
		code, leanSrc, stderr := invoke(rawSpec, "-format", "lean")
		if code != 0 || stderr != "" {
			t.Fatalf("lean emit exit %d, stderr %q", code, stderr)
		}
		for _, want := range []string{
			"private abbrev Period := Fin 12",
			"private def quotient (i : Class) : Int := (#[6, 4, 3, 2, 1] : Array Int)[i.val]!",
			"private def pick (j : Period) : Class := (#[0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 3] : Array Class)[j.val]!",
		} {
			if !strings.Contains(leanSrc, want) {
				t.Fatalf("missing %q in emitted Lean:\n%s", want, leanSrc)
			}
		}
		bare := toBareLeanCovering(t, leanSrc, "ResidueCert.covered")
		t.Run("verify", func(t *testing.T) {
			t.Parallel()
			leancore.Verify(t, "covering_full_period_erdos.lean", bare)
		})

		tampered := strings.Replace(bare, "0, 4, 0, 1, 0, 3", "0, 3, 0, 1, 0, 3", 1)
		if tampered == bare {
			t.Fatal("failed to construct tampered full-period witness")
		}
		t.Run("tampered", func(t *testing.T) {
			t.Parallel()
			assertLeanKernelRejects(t, "covering_full_period_erdos_tampered.lean", tampered)
		})
	})

	t.Run("uncovered_system", func(t *testing.T) {
		t.Parallel()
		rawSpec := marshalCoveringSpec(t, [][2]int{{0, 2}, {0, 1002}}, 1002)
		got := result(t, rawSpec)
		if got.Status != "uncovered" || got.Covering.Uncovered == nil || *got.Covering.Uncovered != 1 {
			t.Fatalf("unexpected report: %+v", got)
		}
		code, leanSrc, stderr := invoke(rawSpec, "-format", "lean")
		if code != 0 || stderr != "" {
			t.Fatalf("lean emit exit %d, stderr %q", code, stderr)
		}
		bare := toBareLeanCovering(t, leanSrc, "ResidueCert.uncovered")
		t.Run("verify", func(t *testing.T) {
			t.Parallel()
			leancore.Verify(t, "covering_uncovered.lean", bare)
		})

		tampered := strings.Replace(bare, "¬ Covers 1", "¬ Covers 0", 1)
		if tampered == bare {
			t.Fatal("failed to construct tampered uncovered witness")
		}
		t.Run("tampered", func(t *testing.T) {
			t.Parallel()
			assertLeanKernelRejects(t, "covering_uncovered_tampered.lean", tampered)
		})
	})

	t.Run("malformed_cover_length_fails_closed", func(t *testing.T) {
		t.Parallel()
		cases := []struct {
			name string
			res  *coveringResult
		}{
			{
				name: "truncated_cover",
				res: &coveringResult{
					LCM: 4,
					Classes: []coverClass{
						{Residue: 0, Modulus: 2, Quotient: 2},
						{Residue: 1, Modulus: 2, Quotient: 2},
					},
					Cover: []int{0, 1},
				},
			},
			{
				name: "oversized_cover",
				res: &coveringResult{
					LCM: 2,
					Classes: []coverClass{
						{Residue: 0, Modulus: 2, Quotient: 1},
						{Residue: 1, Modulus: 2, Quotient: 1},
					},
					Cover: []int{0, 1, 0},
				},
			},
			{
				name: "nonpositive_lcm",
				res: &coveringResult{
					LCM: 0,
					Classes: []coverClass{
						{Residue: 0, Modulus: 2, Quotient: 0},
					},
					Cover: []int{},
				},
			},
		}
		for _, tc := range cases {
			tc := tc
			t.Run(tc.name, func(t *testing.T) {
				t.Parallel()
				_, err := renderLean(report{Mode: "covering", Status: "covered", Covering: tc.res})
				if err == nil {
					t.Fatalf("expected error for %s, got nil", tc.name)
				}
			})
		}
	})

	t.Run("non_periodic_cover_falls_back_to_full_lcm", func(t *testing.T) {
		t.Parallel()
		res := &coveringResult{
			LCM: 4,
			Classes: []coverClass{
				{Residue: 0, Modulus: 2, Quotient: 2},
				{Residue: 1, Modulus: 2, Quotient: 2},
				{Residue: 0, Modulus: 4, Quotient: 1},
			},
			Cover: []int{0, 1, 1, 0},
		}
		leanSrc, err := renderLean(report{Mode: "covering", Status: "covered", Covering: res})
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		for _, want := range []string{
			"private abbrev Period := Fin 4",
			"private def quotient (i : Class) : Int := (#[2, 2, 1] : Array Int)[i.val]!",
			"private def pick (j : Period) : Class := (#[0, 1, 1, 0] : Array Class)[j.val]!",
		} {
			if !strings.Contains(leanSrc, want) {
				t.Fatalf("missing %q in fallback Lean:\n%s", want, leanSrc)
			}
		}
	})
}

func TestSearchObstruction(t *testing.T) {
	t.Parallel()

	t.Run("discovers_gap6_square_mod4", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"max_modulus": 12,
			"variables": [{"name": "x"}, {"name": "y"}],
			"expression": {"op": "-", "args": [
				{"op": "pow", "args": [{"op": "var", "name": "x"}, {"op": "const", "value": 2}]},
				{"op": "pow", "args": [{"op": "var", "name": "y"}, {"op": "const", "value": 2}]}
			]},
			"predicate": {"op": "=", "residues": [6]}
		}`
		got := result(t, spec)
		if got.Status != "obstructed" || got.Obstruction == nil || got.Obstruction.Modulus != 4 ||
			got.Obstruction.CheckedModuli == nil || *got.Obstruction.CheckedModuli != 3 ||
			got.Obstruction.SkippedModuli == nil || *got.Obstruction.SkippedModuli != 0 {
			t.Fatalf("unexpected search result: %+v", got)
		}
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" {
			t.Fatalf("lean emit failed: code=%d stderr=%q", code, errOut)
		}
		for _, want := range []string{
			"theorem ResidueCert.obstructed :",
			"theorem ResidueCert.intObstructed :",
		} {
			if !strings.Contains(leanSrc, want) {
				t.Fatalf("missing %q in Lean output:\n%s", want, leanSrc)
			}
		}
	})

	t.Run("divisible_by_gcd_at_multiple_modulus", func(t *testing.T) {
		t.Parallel()
		// a^3 + b^3 + c^3 + d^3 = 4 (mod 9) with 3 | a -> domain(a) = {0, 3, 6} at m = 9.
		spec := `{
			"mode": "search_obstruction",
			"min_modulus": 9,
			"max_modulus": 9,
			"variables": [
				{"name": "a", "divisible_by": [3]},
				{"name": "b"},
				{"name": "c"},
				{"name": "d"}
			],
			"expression": {"op": "+", "args": [
				{"op": "+", "args": [
					{"op": "pow", "args": [{"op": "var", "name": "a"}, {"op": "const", "value": 3}]},
					{"op": "pow", "args": [{"op": "var", "name": "b"}, {"op": "const", "value": 3}]}
				]},
				{"op": "+", "args": [
					{"op": "pow", "args": [{"op": "var", "name": "c"}, {"op": "const", "value": 3}]},
					{"op": "pow", "args": [{"op": "var", "name": "d"}, {"op": "const", "value": 3}]}
				]}
			]},
			"targets": [4]
		}`
		got := result(t, spec)
		if got.Status != "obstructed" || got.Obstruction == nil || got.Obstruction.Modulus != 9 {
			t.Fatalf("unexpected result: %+v", got)
		}
		if len(got.Obstruction.Table) != 3*9*9*9 {
			t.Fatalf("expected 3*9^3=%d tuples with 3|a domain {0,3,6}, got %d", 3*9*9*9, len(got.Obstruction.Table))
		}
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" {
			t.Fatalf("lean emit failed: code=%d stderr=%q", code, errOut)
		}
		for _, want := range []string{
			"dvd_zmod_val",
			"([0, 3, 6] : List Nat)",
			"theorem ResidueCert.intObstructed :",
		} {
			if !strings.Contains(leanSrc, want) {
				t.Fatalf("missing %q in Lean output:\n%s", want, leanSrc)
			}
		}
	})

	t.Run("not_divisible_by_at_multiple_modulus", func(t *testing.T) {
		t.Parallel()
		// x^2 = 0 (mod 6) with ¬(3 | x) -> domain(x) = {1, 2, 4, 5} at m = 6.
		spec := `{
			"mode": "search_obstruction",
			"min_modulus": 6,
			"max_modulus": 6,
			"variables": [{"name": "x", "not_divisible_by": [3]}],
			"expression": {"op": "pow", "args": [{"op": "var", "name": "x"}, {"op": "const", "value": 2}]},
			"predicate": {"op": "=", "residues": [0]}
		}`
		got := result(t, spec)
		if got.Status != "obstructed" || got.Obstruction == nil || got.Obstruction.Modulus != 6 || len(got.Obstruction.Table) != 4 {
			t.Fatalf("unexpected result: %+v", got)
		}
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" {
			t.Fatalf("lean emit failed: code=%d stderr=%q", code, errOut)
		}
		for _, want := range []string{
			"not_dvd_zmod_val",
			"([1, 2, 4, 5] : List Nat)",
			"theorem ResidueCert.intObstructed :",
		} {
			if !strings.Contains(leanSrc, want) {
				t.Fatalf("missing %q in Lean output:\n%s", want, leanSrc)
			}
		}
	})

	t.Run("inert_variable_projection", func(t *testing.T) {
		t.Parallel()
		// (3*a)^3 + b^3 + c^3 + d^3 - 9*t = 4 (mod 9) -> a and t are structurally inert mod 9.
		spec := `{
			"mode": "search_obstruction",
			"min_modulus": 9,
			"max_modulus": 9,
			"variables": [{"name": "a"}, {"name": "b"}, {"name": "c"}, {"name": "d"}, {"name": "t"}],
			"expression": {"op": "-", "args": [
				{"op": "+", "args": [
					{"op": "+", "args": [
						{"op": "pow", "args": [
							{"op": "*", "args": [{"op": "const", "value": 3}, {"op": "var", "name": "a"}]},
							{"op": "const", "value": 3}
						]},
						{"op": "pow", "args": [{"op": "var", "name": "b"}, {"op": "const", "value": 3}]}
					]},
					{"op": "+", "args": [
						{"op": "pow", "args": [{"op": "var", "name": "c"}, {"op": "const", "value": 3}]},
						{"op": "pow", "args": [{"op": "var", "name": "d"}, {"op": "const", "value": 3}]}
					]}
				]},
				{"op": "*", "args": [{"op": "const", "value": 9}, {"op": "var", "name": "t"}]}
			]},
			"targets": [4]
		}`
		got := result(t, spec)
		if got.Status != "obstructed" || got.Obstruction == nil || !slices.Equal(got.Obstruction.InertVariables, []string{"a", "t"}) {
			t.Fatalf("expected inert variables [a t], got %+v", got.Obstruction)
		}
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" {
			t.Fatalf("lean emit failed: code=%d stderr=%q", code, errOut)
		}
		if !strings.Contains(leanSrc, "private theorem zmodReduce") {
			t.Fatalf("expected zmodReduce in Lean output:\n%s", leanSrc)
		}
		// finiteObstruction should quantify only over x2, x3, x4 (not x1 or x5).
		if strings.Contains(leanSrc, "finiteObstruction : ∀ (x1 : Fin 9)") || strings.Contains(leanSrc, "(x5 : Fin 9)") {
			t.Fatalf("inert variables leaked into finiteObstruction:\n%s", leanSrc)
		}
	})

	t.Run("all_variables_inert", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"min_modulus": 9,
			"max_modulus": 9,
			"variables": [{"name": "x"}],
			"expression": {"op": "*", "args": [{"op": "const", "value": -9}, {"op": "var", "name": "x"}]},
			"targets": [4]
		}`
		got := result(t, spec)
		if got.Status != "obstructed" || !slices.Equal(got.Obstruction.InertVariables, []string{"x"}) {
			t.Fatalf("unexpected all-inert result: %+v", got)
		}
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" {
			t.Fatalf("lean emit failed: code=%d stderr=%q", code, errOut)
		}
		if !strings.Contains(leanSrc, "private theorem finiteObstruction : ¬") {
			t.Fatalf("expected binderless finiteObstruction:\n%s", leanSrc)
		}
	})

	t.Run("pure_constant_expression_unused_var", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"max_modulus": 5,
			"variables": [{"name": "x"}],
			"expression": {"op": "const", "value": 5},
			"targets": [0]
		}`
		got := result(t, spec)
		if got.Status != "obstructed" || got.Obstruction.Modulus != 2 || !slices.Equal(got.Obstruction.InertVariables, []string{"x"}) {
			t.Fatalf("unexpected constant result: %+v", got)
		}
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" || strings.Contains(leanSrc, "zmodReduce") || strings.Contains(leanSrc, "simp only []") {
			t.Fatalf("bad constant Lean emit: code=%d stderr=%q\n%s", code, errOut, leanSrc)
		}
	})

	t.Run("repeated_vanishing_subexpression_and_guarded_inert_large_modulus", func(t *testing.T) {
		t.Parallel()
		repSpec := `{
			"mode": "search_obstruction",
			"min_modulus": 2,
			"max_modulus": 2,
			"variables": [{"name": "x"}],
			"expression": {"op": "+", "args": [
				{"op": "*", "args": [{"op": "const", "value": 2}, {"op": "var", "name": "x"}]},
				{"op": "*", "args": [{"op": "const", "value": 2}, {"op": "var", "name": "x"}]}
			]},
			"targets": [1]
		}`
		code, leanSrc, errOut := invoke(repSpec, "-format", "lean")
		if code != 0 || errOut != "" || !strings.Contains(leanSrc, "congrArg₂ (· + ·)") || strings.Contains(leanSrc, "add_zero])") {
			t.Fatalf("unexpected repeated-vanish Lean emit: code=%d stderr=%q\n%s", code, errOut, leanSrc)
		}

		largeInertSpec := `{
			"mode": "search_obstruction",
			"min_modulus": 2000,
			"max_modulus": 2000,
			"variables": [{"name": "x", "divisible_by": [2]}],
			"expression": {"op": "*", "args": [{"op": "const", "value": 2000}, {"op": "var", "name": "x"}]},
			"targets": [1]
		}`
		code, leanSrc, errOut = invoke(largeInertSpec, "-format", "lean")
		if code != 0 || errOut != "" || !strings.Contains(leanSrc, "theorem ResidueCert.intObstructed :") || strings.Contains(leanSrc, "domainCheck_1") {
			t.Fatalf("guarded inert large modulus should omit domainCheck_1: code=%d stderr=%q\n%s", code, errOut, leanSrc)
		}

		largeActiveSpec := `{
			"mode": "search_obstruction",
			"min_modulus": 2000,
			"max_modulus": 2000,
			"variables": [{"name": "x", "divisible_by": [2]}],
			"expression": {"op": "var", "name": "x"},
			"targets": [1]
		}`
		code, leanSrc, errOut = invoke(largeActiveSpec, "-format", "lean")
		if code != 0 || errOut != "" || strings.Contains(leanSrc, "ResidueCert.intObstructed") ||
			!strings.Contains(leanSrc, "set_option maxRecDepth 5024") {
			t.Fatalf("large active guarded domain must omit intObstructed and bound recursion: code=%d stderr=%q", code, errOut)
		}
	})

	t.Run("bounded_domain_preparation_across_large_range", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"max_modulus": 100000,
			"max_assignments": 1,
			"variables": [{"name": "x", "divisible_by": [2]}],
			"expression": {"op": "var", "name": "x"},
			"targets": [0]
		}`
		got := result(t, spec)
		if got.Status != "exhausted" || got.Search == nil || got.Search.CheckedModuli != 1 || got.Search.SkippedModuli != 99998 {
			t.Fatalf("unexpected bounded range result: %+v", got)
		}
	})

	t.Run("dynamic_mod_zero_not_hidden_by_early_exit_and_huge_negative_divisor", func(t *testing.T) {
		t.Parallel()
		modZeroSpec := `{
			"mode": "search_obstruction",
			"min_modulus": 2,
			"max_modulus": 2,
			"variables": [{"name": "x"}],
			"expression": {"op": "mod", "args": [
				{"op": "const", "value": 0},
				{"op": "-", "args": [{"op": "const", "value": 1}, {"op": "var", "name": "x"}]}
			]},
			"targets": [0]
		}`
		code, _, errOut := invoke(modZeroSpec)
		if code != 2 || !strings.Contains(errOut, "modulus operand must be positive") {
			t.Fatalf("expected exit 2 on hidden mod-zero, got code=%d stderr=%q", code, errOut)
		}

		hugeNeg := "-" + strings.Repeat("9", 1500)
		negSpec := fmt.Sprintf(`{"mode":"search_obstruction","max_modulus":5,"variables":[{"name":"x","divisible_by":[%s]}],"expression":{"op":"var","name":"x"},"targets":[0]}`, hugeNeg)
		code, _, errOut = invoke(negSpec)
		if code != 2 || !strings.Contains(errOut, "must be positive") {
			t.Fatalf("expected exit 2 on huge negative divisor, got code=%d stderr=%q", code, errOut)
		}
	})

	t.Run("zmod_only_fallback_with_inert_projection_declares_helper", func(t *testing.T) {
		t.Parallel()
		// m=202, 2|x (len=101 -> 202*101=20402 > 20000), 202|y, x + 202*y = 1 -> ZMod-only fallback + zmodReduce.
		spec := `{
			"mode": "search_obstruction",
			"min_modulus": 202,
			"max_modulus": 202,
			"variables": [{"name": "x", "divisible_by": [2]}, {"name": "y", "divisible_by": [202]}],
			"expression": {"op": "+", "args": [
				{"op": "var", "name": "x"},
				{"op": "*", "args": [{"op": "const", "value": 202}, {"op": "var", "name": "y"}]}
			]},
			"targets": [1]
		}`
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" || strings.Contains(leanSrc, "ResidueCert.intObstructed") ||
			!strings.Contains(leanSrc, "private theorem emod_eq_of_zmod_eq") ||
			!strings.Contains(leanSrc, "private theorem zmodReduce") {
			t.Fatalf("zmod-only fallback with inert projection broken: code=%d stderr=%q\n%s", code, errOut, leanSrc)
		}
	})

	t.Run("empty_domain_order_independent_of_overflow", func(t *testing.T) {
		t.Parallel()
		specXY := `{
			"mode": "search_obstruction",
			"min_modulus": 4,
			"max_modulus": 4,
			"max_assignments": 1,
			"variables": [{"name": "x", "not_divisible_by": [1]}, {"name": "y", "divisible_by": [2]}],
			"expression": {"op": "var", "name": "x"},
			"targets": [0]
		}`
		specYX := `{
			"mode": "search_obstruction",
			"min_modulus": 4,
			"max_modulus": 4,
			"max_assignments": 1,
			"variables": [{"name": "y", "divisible_by": [2]}, {"name": "x", "not_divisible_by": [1]}],
			"expression": {"op": "var", "name": "x"},
			"targets": [0]
		}`
		for name, spec := range map[string]string{"xy": specXY, "yx": specYX} {
			got := result(t, spec)
			if got.Status != "obstructed" || got.Obstruction == nil || got.Obstruction.Modulus != 4 || len(got.Obstruction.Table) != 0 {
				t.Fatalf("%s: expected empty-domain obstruction at m=4, got %+v", name, got)
			}
		}
	})

	t.Run("guard_list_work_budget_and_lean_guard_cap", func(t *testing.T) {
		t.Parallel()
		ones := strings.TrimSuffix(strings.Repeat("1,", 1000), ",")
		budgetSpec := fmt.Sprintf(`{"mode":"search_obstruction","max_modulus":100000,"variables":[{"name":"x","divisible_by":[%s]}],"expression":{"op":"var","name":"x"},"targets":[0]}`, ones)
		code, _, errOut := invoke(budgetSpec)
		if code != 1 || !strings.Contains(errOut, "budget_exceeded") {
			t.Fatalf("expected budget_exceeded on 1000-guard scan over 100k moduli, got code=%d stderr=%q", code, errOut)
		}

		threes := strings.TrimSuffix(strings.Repeat("3,", 65), ",")
		guardCapSpec := fmt.Sprintf(`{"mode":"search_obstruction","min_modulus":6,"max_modulus":6,"variables":[{"name":"x","not_divisible_by":[%s]}],"expression":{"op":"pow","args":[{"op":"var","name":"x"},{"op":"const","value":2}]},"predicate":{"op":"=","residues":[0]}}`, threes)
		code, leanSrc, errOut := invoke(guardCapSpec, "-format", "lean")
		if code != 0 || errOut != "" || strings.Contains(leanSrc, "ResidueCert.intObstructed") {
			t.Fatalf("65 guards must fall back to ZMod-only theorem: code=%d stderr=%q", code, errOut)
		}

		zeros := strings.TrimSuffix(strings.Repeat("0,", 1000), ",")
		targetBudgetSpec := fmt.Sprintf(`{"mode":"search_obstruction","max_modulus":100000,"variables":[{"name":"x","residues":[0]}],"expression":{"op":"var","name":"x"},"targets":[%s]}`, zeros)
		code, _, errOut = invoke(targetBudgetSpec)
		if code != 1 || !strings.Contains(errOut, "budget_exceeded") {
			t.Fatalf("expected budget_exceeded on 1000-target scan over 100k moduli, got code=%d stderr=%q", code, errOut)
		}
	})

	t.Run("non_polynomial_or_explicit_residues_omit_int_bridge", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"min_modulus": 4,
			"max_modulus": 4,
			"variables": [{"name": "x", "residues": [1, 3]}],
			"expression": {"op": "pow", "args": [{"op": "var", "name": "x"}, {"op": "const", "value": 2}]},
			"targets": [0]
		}`
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" {
			t.Fatalf("lean emit failed: code=%d stderr=%q", code, errOut)
		}
		if strings.Contains(leanSrc, "ResidueCert.intObstructed") {
			t.Fatalf("explicit residues must not emit intObstructed:\n%s", leanSrc)
		}
	})

	t.Run("exhausted_and_lean_refusal", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"max_modulus": 12,
			"variables": [{"name": "x"}],
			"expression": {"op": "pow", "args": [{"op": "var", "name": "x"}, {"op": "const", "value": 2}]},
			"targets": [4]
		}`
		got := result(t, spec)
		if got.Status != "exhausted" || got.Obstruction != nil || got.Search == nil ||
			got.Search.CheckedModuli != 11 || got.Search.SkippedModuli != 0 {
			t.Fatalf("unexpected exhausted result: %+v", got)
		}
		code, _, errOut := invoke(spec, "-format", "lean")
		if code != 1 || !strings.Contains(errOut, "no completed result to certify") {
			t.Fatalf("expected exit 1 on exhausted lean emit, got code=%d stderr=%q", code, errOut)
		}
	})

	t.Run("all_moduli_skipped_is_budget_exceeded", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"min_modulus": 3,
			"max_modulus": 4,
			"max_assignments": 2,
			"variables": [{"name": "x"}],
			"expression": {"op": "var", "name": "x"},
			"targets": [0]
		}`
		code, _, errOut := invoke(spec)
		if code != 1 || !strings.Contains(errOut, "budget_exceeded") {
			t.Fatalf("expected exit 1 budget_exceeded, got code=%d stderr=%q", code, errOut)
		}
	})

	t.Run("contradictory_divisibility_guards_empty_domain", func(t *testing.T) {
		t.Parallel()
		spec := `{
			"mode": "search_obstruction",
			"max_modulus": 6,
			"variables": [{"name": "x", "divisible_by": [2], "not_divisible_by": [2]}],
			"expression": {"op": "var", "name": "x"},
			"targets": [0]
		}`
		got := result(t, spec)
		if got.Status != "obstructed" || got.Obstruction == nil || got.Obstruction.Modulus != 2 || len(got.Obstruction.Table) != 0 {
			t.Fatalf("unexpected empty-domain result: %+v", got)
		}
		code, leanSrc, errOut := invoke(spec, "-format", "lean")
		if code != 0 || errOut != "" || !strings.Contains(leanSrc, "theorem ResidueCert.intObstructed :") {
			t.Fatalf("expected intObstructed on empty domain, code=%d stderr=%q", code, errOut)
		}
	})

	t.Run("validation_errors", func(t *testing.T) {
		t.Parallel()
		cases := []struct {
			name, spec, wantErr string
			wantCode            int
		}{
			{
				"min_modulus_lt_2",
				`{"mode":"search_obstruction","min_modulus":1,"max_modulus":5,"variables":[{"name":"x"}],"expression":{"op":"var","name":"x"},"targets":[0]}`,
				"min_modulus >= 2", 2,
			},
			{
				"max_lt_min",
				`{"mode":"search_obstruction","min_modulus":6,"max_modulus":5,"variables":[{"name":"x"}],"expression":{"op":"var","name":"x"},"targets":[0]}`,
				"max_modulus >= min_modulus", 2,
			},
			{
				"combine_residues_and_divisible_by",
				`{"mode":"search_obstruction","max_modulus":5,"variables":[{"name":"x","residues":[0],"divisible_by":[2]}],"expression":{"op":"var","name":"x"},"targets":[0]}`,
				"cannot combine residues", 2,
			},
			{
				"empty_divisible_by",
				`{"mode":"search_obstruction","max_modulus":5,"variables":[{"name":"x","divisible_by":[]}],"expression":{"op":"var","name":"x"},"targets":[0]}`,
				"divisible_by must be nonempty", 2,
			},
			{
				"nonpositive_not_divisible_by",
				`{"mode":"search_obstruction","max_modulus":5,"variables":[{"name":"x","not_divisible_by":[0]}],"expression":{"op":"var","name":"x"},"targets":[0]}`,
				"not_divisible_by must be positive", 2,
			},
			{
				"divisible_by_rejected_in_obstruction_mode",
				`{"mode":"obstruction","modulus":4,"max_modulus":4,"variables":[{"name":"x","divisible_by":[2]}],"expression":{"op":"var","name":"x"},"targets":[0]}`,
				"only supported in search_obstruction", 2,
			},
			{
				"max_modulus_exceeds_table_cap",
				`{"mode":"search_obstruction","max_modulus":100001,"variables":[{"name":"x"}],"expression":{"op":"var","name":"x"},"targets":[0]}`,
				"budget_exceeded", 1,
			},
		}
		for _, tc := range cases {
			tc := tc
			t.Run(tc.name, func(t *testing.T) {
				t.Parallel()
				code, _, errOut := invoke(tc.spec)
				if code != tc.wantCode || !strings.Contains(errOut, tc.wantErr) {
					t.Fatalf("%s: got code=%d stderr=%q, want code=%d substr=%q", tc.name, code, errOut, tc.wantCode, tc.wantErr)
				}
			})
		}
	})
}
