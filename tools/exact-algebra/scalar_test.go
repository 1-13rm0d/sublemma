package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const (
	fourRootTwo   = `{"coeff":4,"radicand":2}`
	eight         = `{"coeff":8,"radicand":1}`
	halfRootThree = `{"coeff":"1/2","radicand":3}`
	one           = `{"coeff":1,"radicand":1}`
	zero          = `{"coeff":0,"radicand":1}`
	negRootTwo    = `{"coeff":-1,"radicand":2}`
	negOne        = `{"coeff":-1,"radicand":1}`
)

func scalarInput(lhs, relation, rhs string) string {
	return fmt.Sprintf(`{"mode":"scalar_compare","lhs":%s,"relation":%q,"rhs":%s}`, lhs, relation, rhs)
}

func TestScalarCompare(t *testing.T) {
	// List the true relations for each independently known order.
	trueRelations := map[string][]string{
		"<": {"<", "<=", "!="},
		"=": {"=", "<=", ">="},
		">": {">", ">=", "!="},
	}
	type evidence struct {
		Sign   json.Number `json:"sign"`
		Square string      `json:"squared_magnitude"`
	}
	for _, tc := range []struct {
		lhs, order, rhs string
		left, right     evidence
	}{
		{fourRootTwo, "<", eight, evidence{"1", "32"}, evidence{"1", "64"}},
		{eight, ">", fourRootTwo, evidence{"1", "64"}, evidence{"1", "32"}},
		{halfRootThree, "<", one, evidence{"1", "3/4"}, evidence{"1", "1"}},
		{one, ">", halfRootThree, evidence{"1", "1"}, evidence{"1", "3/4"}},
		{`{"coeff":2,"radicand":8}`, "=", fourRootTwo, evidence{"1", "32"}, evidence{"1", "32"}},
		{`{"coeff":0,"radicand":5}`, "=", zero, evidence{"0", "0"}, evidence{"0", "0"}},
		{negRootTwo, "<", negOne, evidence{"-1", "2"}, evidence{"-1", "1"}},
		{negOne, ">", negRootTwo, evidence{"-1", "1"}, evidence{"-1", "2"}},
		{negOne, "=", `{"coeff":"2/-1","radicand":"-1/-4"}`, evidence{"-1", "1"}, evidence{"-1", "1"}},
		{negOne, "<", one, evidence{"-1", "1"}, evidence{"1", "1"}},
		{one, ">", negRootTwo, evidence{"1", "1"}, evidence{"-1", "2"}},
		{negOne, "<", zero, evidence{"-1", "1"}, evidence{"0", "0"}},
		{zero, ">", negOne, evidence{"0", "0"}, evidence{"-1", "1"}},
		{`{"coeff":-7,"radicand":0}`, "<", one, evidence{"0", "0"}, evidence{"1", "1"}},
		{one, ">", zero, evidence{"1", "1"}, evidence{"0", "0"}},
		{`{"coeff":9007199254740993,"radicand":1}`, ">", `{"coeff":9007199254740992,"radicand":1}`,
			evidence{"1", "81129638414606699710187514626049"}, evidence{"1", "81129638414606681695789005144064"}},
		{`{"coeff":"9007199254740993/9007199254740992","radicand":1}`, ">", one,
			evidence{"1", "81129638414606699710187514626049/81129638414606681695789005144064"}, evidence{"1", "1"}},
	} {
		for _, rel := range []string{"<", "<=", ">", ">=", "=", "!="} {
			input := scalarInput(tc.lhs, rel, tc.rhs)
			var got struct {
				Mode, Status, Relation, Order string
				LHS, RHS                      evidence
			}
			code, out, stderr := invoke(input)
			if err := json.Unmarshal([]byte(out), &got); err != nil || code != 0 || stderr != "" {
				t.Fatalf("%s: exit %d, stderr %q, json error %v", input, code, stderr, err)
			}
			want := "refuted"
			if slices.Contains(trueRelations[tc.order], rel) {
				want = "proved"
			}
			if got.Mode != "scalar_compare" || got.Status != want || got.Relation != rel || got.Order != tc.order ||
				got.LHS != tc.left || got.RHS != tc.right {
				t.Errorf("%s: got %+v, want %s with %+v", input, got, want, tc)
			}
		}
	}
}

func TestScalarRejected(t *testing.T) {
	valid := scalarInput(one, "<", eight)
	for _, tc := range []struct{ from, to, reason string }{
		{`"radicand":1`, `"radicand":-1`, "negative radicand"},
		{eight, `{"coeff":0,"radicand":"1/-2"}`, "negative radicand"},
		{`"coeff":1`, `"coeff":"1/0"`, "zero denominator"},
		{`"radicand":1`, `"radicand":"2/-00"`, "zero denominator"},
		{one, `"4√2"`, "expected an object"},
		{one, `{"coeff":1}`, "radicand"},
		{eight, `{"radicand":1}`, "coeff"},
		{`"coeff":1`, `"coeff":"1/2/3"`, "p/q"},
		{`"coeff":1`, `"coeff":true`, "integer"},
		{`"coeff":1`, `"coeff":1.0`, "integers"},
		{`"radicand":1`, `"radicand":1e2`, "integers"},
		{`"coeff":1`, `"coeff":null`, "null"},
		{eight, "null", "null"},
		{`"<"`, "null", "null"},
		{`"<"`, "1", "expected a string"},
		{`"<"`, `"=="`, "unknown relation"},
		{`"<"`, `"\ud800"`, "surrogate"},
		{`"lhs"`, `"extra":1,"lhs"`, "unknown field"},
		{`"coeff"`, `"Coeff"`, "unknown field"},
		{`"coeff"`, `"op":"sqrt","coeff"`, "unknown field"},
		{`"coeff"`, `"coeff":0,"\u0063oeff"`, "duplicate JSON key"},
		{valid, valid + " {}", "single JSON value"},
	} {
		input := strings.Replace(valid, tc.from, tc.to, 1)
		if code, out, err := invoke(input); code != 2 || out != "" || !strings.Contains(err, tc.reason) {
			t.Errorf("%s: exit %d, stdout %q, stderr %q, want %q", input, code, out, err, tc.reason)
		}
	}
}

func TestScalarBudgets(t *testing.T) {
	valid := `{"max_bits":4,` + scalarInput(`{"coeff":3,"radicand":1}`, ">", one)[1:]
	if code, _, err := invoke(valid, "-max-bytes", fmt.Sprint(len(valid))); code != 0 || err != "" {
		t.Fatalf("exact bit and byte limits: exit %d, stderr %q", code, err)
	}
	check(t, `{"max_bits":4,`+scalarInput(`{"coeff":15,"radicand":0}`, "=", zero)[1:])
	check(t, `{"max_bits":4,`+scalarInput(`{"coeff":3,"radicand":"2/3"}`, ">", one)[1:])
	for _, lhs := range []string{
		`{"coeff":16,"radicand":1}`, `{"coeff":"1/16","radicand":1}`,
		`{"coeff":16,"radicand":0}`, `{"coeff":1,"radicand":"1/16"}`,
		`{"coeff":0,"radicand":16}`, `{"coeff":4,"radicand":1}`,
		`{"coeff":"1/4","radicand":1}`, `{"coeff":3,"radicand":2}`,
	} {
		input := `{"max_bits":4,` + scalarInput(lhs, ">", one)[1:]
		if code, out, err := invoke(input); code != 1 || out != "" || !strings.Contains(err, "budget_exceeded: max_bits") {
			t.Errorf("%s: exit %d, stdout %q, stderr %q", input, code, out, err)
		}
	}
	if code, out, err := invoke(valid, "-max-bytes", fmt.Sprint(len(valid)-1)); code != 1 || out != "" || !strings.Contains(err, "budget_exceeded: max-bytes") {
		t.Fatalf("exit %d, stdout %q, stderr %q", code, out, err)
	}
}

func TestScalarReportsOnly(t *testing.T) {
	input := scalarInput(eight, "<", fourRootTwo)
	code, out, err := invoke(input, "-format", "markdown")
	if code != 0 || err != "" || !strings.Contains(out, "**refuted**") ||
		!strings.Contains(out, `"order": ">"`) || !strings.Contains(out, `"squared_magnitude": "32"`) {
		t.Fatalf("exit %d, stdout %q, stderr %q", code, out, err)
	}
	path := filepath.Join(t.TempDir(), "existing.lean")
	if err := os.WriteFile(path, []byte("keep"), 0600); err != nil {
		t.Fatal(err)
	}
	for _, args := range [][]string{{"-format", "lean"}, {"-emit", path, "-force"}} {
		code, out, err := invoke(input, args...)
		if code != 2 || out != "" || !strings.Contains(err, "scalar_compare") {
			t.Errorf("%v: exit %d, stdout %q, stderr %q", args, code, out, err)
		}
		if data, err := os.ReadFile(path); err != nil || string(data) != "keep" {
			t.Fatalf("%v changed output: %q %v", args, data, err)
		}
	}
}
