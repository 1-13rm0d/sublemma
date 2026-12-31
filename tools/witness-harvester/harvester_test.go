package main

import (
	"bytes"
	"encoding/json"
	"os"
	"strings"
	"testing"
)

func TestHelp(t *testing.T) {
	for _, cmd := range []string{"", "disprove", "cegar-strengthen"} {
		for _, flag := range []string{"-h", "--help"} {
			var out bytes.Buffer
			if err := run(strings.Fields(cmd+" "+flag), strings.NewReader(""), &out); err != nil || !strings.Contains(strings.ToLower(out.String()), "usage") {
				t.Fatal(cmd, flag, err, out.String())
			}
		}
	}
}
func TestStrict(t *testing.T) {
	for _, bad := range []string{"", "null", "{}", `{"goal":null}`, `{"goal":"False","x":1}`, `{"goal":"True","goal":"False"}`, `{"goal":"True","Goal":"False"}`, `{"goal":"False"} {}`, `{"goal":"False"}!`, `{"goal":"False"`, `{"goal":"False"}` + strings.Repeat(" ", 65536), "{\"goal\":\"\xff\"}", strings.Repeat("[", 10) + strings.Repeat("]", 10), `{"init":[0,null]}`, `{"candidates":[null]}`} {
		for _, cmd := range []string{"disprove", "cegar-strengthen"} {
			var out bytes.Buffer
			if err := run([]string{cmd}, strings.NewReader(bad), &out); err == nil || out.Len() > 0 {
				t.Fatalf("accepted %.60q", bad)
			}
		}
	}
}
func TestDisprove(t *testing.T) {
	for goal, want := range map[string]string{
		"1 + 2 * 3 = 9":                    "example : ¬ (1 + 2 * 3 = 9) := by decide",
		"∀ n : Nat, n + 1 = n":             "example : ¬ (∀ n : Nat, n + 1 = n) := by\n  intro h\n  exact absurd (h (0)) (by decide)",
		"∀ (x y : Int), 0 ≤ y → 0 ≤ y + x": "example : ¬ (∀ (x y : Int), 0 ≤ y → 0 ≤ y + x) := by\n  intro h\n  exact absurd (h (-6) (0)) (by decide)",
	} {
		raw, _ := json.Marshal(map[string]string{"goal": goal})
		file := t.TempDir() + "/input"
		if err := os.WriteFile(file, raw, 0600); err != nil {
			t.Fatal(err)
		}
		var first string
		for _, path := range []string{"-", file} {
			var out bytes.Buffer
			if err := run([]string{"disprove", "-in", path}, bytes.NewReader(raw), &out); err != nil {
				t.Fatal(err)
			}
			var got struct {
				Status, Lean string
				Assignment   map[string]int64
			}
			if json.Unmarshal(out.Bytes(), &got) != nil || got.Status != "refuted" || got.Lean != want || got.Assignment == nil || first != "" && first != out.String() {
				t.Fatal(out.String())
			}
			first = out.String()
		}
	}
}
func TestNoFalseRefutations(t *testing.T) {
	for _, goal := range []string{"1 - 2 = 0", "∀ n : ℕ, n - (n + 1) = 0", "∀ x : ℤ, x * x ≥ 0", "∀ n : Nat, n % 2 = 0 → 2 ^ n % 3 ≠ 2", "∀ x : Nat, x < 0 → False", "True ∨ False ∧ False", "¬ (False ∨ False)", "∀ n : Nat, n ≤ 2 ^ n"} {
		got, err := disprove(goal)
		if err != nil || got.(map[string]string)["status"] != "no_counterexample" {
			t.Fatal(goal, got, err)
		}
	}
	for _, goal := range []string{"∀ x : Nat, unknown x → False", "∀ x x : Nat, False", "∀ x : Real, False", "∀ n : Nat, z = 1", "∃ x : Nat, False", "theorem t (h : mystery) : False", "0 < 1 < 2", "2 ^ 63 = 0", "1000000000 * 1000000000 = 0", "9223372036854775808 = 1", "1 % 0 = 1", "False -- comment", "1 = 2 := by sorry", "∀ n : Int, 0 - 1 = 0", strings.Repeat("¬ ", 40) + "True", strings.Repeat("1+", 150) + "1=2"} {
		if result, err := disprove(goal); err == nil || result != nil {
			t.Fatal(goal, result)
		}
	}
}

func check(t *testing.T, c spec, status string) map[string]any {
	t.Helper()
	data, _ := json.Marshal(c)
	var out bytes.Buffer
	err := run([]string{"cegar-strengthen"}, bytes.NewReader(data), &out)
	if status == "" {
		if err == nil || out.Len() != 0 {
			t.Fatal(c, out.String())
		}
		return nil
	}
	var got map[string]any
	if err != nil || json.Unmarshal(out.Bytes(), &got) != nil || got["status"] != status {
		t.Fatal(c, err, out.String())
	}
	if status != "strengthened" && got["lean"] != nil {
		t.Fatal(got)
	}
	return got
}
func TestFamilies(t *testing.T) {
	for _, c := range []spec{
		{"transition_sys", []int64{0, 0}, "x + 1", "y + x", "0 ≤ y", []string{"y ≥ 0 ∧ x ≤ 100", "x ≥ 0", "y ≥ 0 ∧ x ≥ 0"}},
		// Scaled gap 2^(n+1) * (1 - sum_{i<n} 1/2^(i+1)).
		{"tail_sum", []int64{2, 0}, "2 * x - 2", "y + 1", "x > 0", []string{"x ≥ 2"}},
		// Two accumulator offsets for an alternating update.
		{"accumulator", []int64{0, 1}, "y - 1", "x + 1", "x = 0", []string{"x = 0 ∧ y = 1"}},
		{"paired_rec", []int64{0, 1}, "y", "x + y", "0 ≤ x", []string{"0 ≤ x ∧ 0 ≤ y"}},
		{"prod_bound", []int64{2, 1}, "x + y", "y + 1", "2 ≤ x", []string{"2 ≤ x ∧ 1 ≤ y"}},
	} {
		got := check(t, c, "strengthened")
		automatic := c
		automatic.Candidates = nil
		check(t, automatic, "strengthened")
		if got["invariant"] != c.Candidates[len(c.Candidates)-1] || got["lean"] == nil || got["replay"] == nil || got["checks"] == nil || len(got["reachable"].([]any)) != 4 {
			t.Fatal(got)
		}
		for _, key := range []string{"witness", "next"} {
			pair := got[key].([]any)
			env := map[string]int64{"x": int64(pair[0].(float64)), "y": int64(pair[1].(float64))}
			v, ok := parseState(c.Safe, true).eval(env, true)
			if !ok || v != bit(key == "witness") {
				t.Fatal(got)
			}
		}
	}
}
func TestReject(t *testing.T) {
	c := spec{"transition_sys", []int64{0, 0}, "x + 1", "y + x", "0 ≤ y", []string{"0 ≤ y ∧ 0 ≤ x"}}
	for _, s := range []string{"", "x * y", "x / 0", "x + z", "10001 * x", "x; panic()", "__import__('os')", "x < 1"} {
		bad := c
		bad.StepX = s
		check(t, bad, "")
	}
	bad := c
	bad.Candidates = append(c.Candidates, "sorry")
	check(t, bad, "")
	bad = c
	bad.Family = "other"
	check(t, bad, "")
	bad = c
	bad.Init = []int64{-2, 0}
	check(t, bad, "unsafe")
	bad = c
	bad.Safe = c.Candidates[0]
	if got := check(t, bad, "no_counterexample"); got["witness"] != nil {
		t.Fatal(got)
	}
	// Passes the three samples, fails at step four.
	bad = c
	bad.Init = []int64{3, 0}
	bad.StepX = "x - 1"
	bad.StepY = "x"
	check(t, bad, "not_strengthened")
	bad = c
	bad.Candidates = []string{"x ≥ 0", "x ≥ 1 ∧ y ≥ 0", "x ≤ 2 ∧ x ≥ 0 ∧ y ≥ 0"}
	check(t, bad, "not_strengthened")
}
