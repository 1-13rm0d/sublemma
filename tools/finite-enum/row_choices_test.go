package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func rowChoicesInput(body string, decisions, bits int) string {
	return fmt.Sprintf(`{"mode":"row_choices","max_decisions":%d,"max_bits":%d,"row_choices":%s}`,
		decisions, bits, body)
}

func runRowChoicesCLI(input string, args ...string) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := run(append([]string{"-spec", "-"}, args...), strings.NewReader(input), &stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

func parseRowChoicesTestSpec(t *testing.T, input string) *spec {
	t.Helper()
	s, err := parseSpec([]byte(input))
	if err != nil {
		t.Fatalf("parseSpec: %v\n%s", err, input)
	}
	return s
}

func rowChoices723Fixture(matching string, requested []int) rowChoicesSpec {
	// heavyPairFast in the Erdős 723 fixed example.
	heavyPairFast := []rowHeavyPair{
		{0, 4}, {0, 5}, {0, 6}, {0, 7},
		{1, 2}, {1, 3}, {1, 4}, {1, 5},
		{2, 3}, {2, 5}, {2, 6}, {3, 4},
		{3, 7}, {4, 6}, {5, 7}, {6, 7},
	}
	rows := [][]int{{0, 8}, {3, 5}, {4, 11}, {6, 12}}
	if matching == "M4" {
		rows = [][]int{{0, 12}, {3, 5}, {4, 11}, {6, 8}}
	}
	return rowChoicesSpec{
		HeavyPairs: heavyPairFast,
		Target:     rowHeavyPair{3, 6},
		Requested:  slices.Clone(requested),
		Pins: []rowPin{
			// Fixed 3-5 rows in CaseAt56.
			{HeavyPair: rowHeavyPair{3, 5}, Rows: [][]int{{0, 10}, {2, 6}, {3, 13}, {4, 15}}},
			{HeavyPair: rowHeavyPair{5, 6}, Rows: rows},
		},
	}
}

func encodeRowChoicesFixture(t *testing.T, c rowChoicesSpec, decisions, bits int) string {
	t.Helper()
	raw, err := json.Marshal(c)
	if err != nil {
		t.Fatal(err)
	}
	return rowChoicesInput(string(raw), decisions, bits)
}

func checkRowChoices723(t *testing.T, r *result, first []int) {
	t.Helper()
	if r.Status != "computed" || r.Error != "" || len(r.RowChoices) != 2 {
		t.Fatalf("unexpected result: %+v", r)
	}
	for k, want := range []struct {
		index      int
		candidates []int
	}{
		{1, first},
		{7, []int{0, 3}},
	} {
		got := r.RowChoices[k]
		if got.Index != want.index || !slices.Equal(got.Candidates, want.candidates) {
			t.Fatalf("record %d = %+v, want index %d candidates %v", k, got, want.index, want.candidates)
		}
		if got.Exclusions == nil || len(got.Exclusions)+len(got.Candidates) != 16 {
			t.Fatalf("incomplete exclusions: %+v", got)
		}
		for j := 0; j < 16; j++ {
			_, excluded := got.Exclusions[j]
			if excluded == slices.Contains(got.Candidates, j) {
				t.Fatalf("coordinate %d not partitioned correctly: %+v", j, got)
			}
		}
	}
}

func TestRowChoicesErdos723(t *testing.T) {
	for _, matching := range []string{"M3", "M4"} {
		t.Run(matching, func(t *testing.T) {
			var baseline *result
			for _, requested := range [][]int{{1, 7}, {7, 1}} {
				c := rowChoices723Fixture(matching, requested)
				s := parseRowChoicesTestSpec(t, encodeRowChoicesFixture(t, c, 1000, 4))
				r := execute(s, false)
				checkRowChoices723(t, r, []int{4, 6})
				// 32 table tests and eight inspected pin rows for each of four partners.
				if r.Decisions != 64 {
					t.Fatalf("decisions = %d, want 64", r.Decisions)
				}
				if !slices.Equal(s.rowChoices.Requested, requested) {
					t.Fatalf("execution mutated requested: %v", s.rowChoices.Requested)
				}
				if again := execute(s, false); !reflect.DeepEqual(again, r) {
					t.Fatalf("repeated execution differs: %+v vs %+v", again, r)
				}
				if baseline == nil {
					baseline = r
				} else if !reflect.DeepEqual(baseline, r) {
					t.Fatalf("requested order changed result: %+v vs %+v", baseline, r)
				}
			}

			for _, extra := range []struct {
				name       string
				pair       rowHeavyPair
				candidates []int
				pinned     bool
			}{
				{"intersecting", rowHeavyPair{3, 7}, []int{6}, true},
				{"disjoint", rowHeavyPair{4, 7}, []int{4, 6}, false},
			} {
				t.Run(extra.name, func(t *testing.T) {
					c := rowChoices723Fixture(matching, []int{7, 1})
					c.Pins = append(c.Pins, rowPin{HeavyPair: extra.pair, Rows: [][]int{{1, 4}}})
					s := parseRowChoicesTestSpec(t, encodeRowChoicesFixture(t, c, 1000, 4))
					r := execute(s, false)
					checkRowChoices723(t, r, extra.candidates)
					if extra.pinned {
						e := r.RowChoices[0].Exclusions[4]
						if e.Reason != "pinned" || e.Pin == nil || *e.Pin != 2 {
							t.Fatalf("exclusion[4] = %+v, want pinned by pin 2", e)
						}
						if r.Decisions != 68 {
							t.Fatalf("decisions = %d, want 68", r.Decisions)
						}
					} else if !reflect.DeepEqual(baseline, r) {
						t.Fatalf("disjoint pin changed result: %+v vs %+v", baseline, r)
					}

					for i := range c.HeavyPairs {
						slices.Reverse(c.HeavyPairs[i][:])
					}
					slices.Reverse(c.Target[:])
					for p := range c.Pins {
						slices.Reverse(c.Pins[p].HeavyPair[:])
						for _, row := range c.Pins[p].Rows {
							slices.Reverse(row)
						}
					}
					reversed := parseRowChoicesTestSpec(t, encodeRowChoicesFixture(t, c, 1000, 4))
					if got := execute(reversed, false); !reflect.DeepEqual(got, r) {
						t.Fatalf("reversing endpoints changed result: %+v vs %+v", got, r)
					}
				})
			}
		})
	}
}

func TestRowChoicesPriorityAndFirstPin(t *testing.T) {
	// Coordinate 1 overlaps coordinate 0 and the target. Coordinate 3 is
	// incident to the target and also occurs with 0 in a relevant pin.
	body := `{
		"heavy_pairs":[[0,1],[0,2],[1,4],[3,5],[4,5],[6,7]],
		"target":[2,3],
		"requested":[0],
		"pins":[
			{"heavy_pair":[2,8],"rows":[[3,0],[4,5]]},
			{"heavy_pair":[2,9],"rows":[[4,0],[2,5]]},
			{"heavy_pair":[3,8],"rows":[[0,4]]}
		]
	}`
	s := parseRowChoicesTestSpec(t, rowChoicesInput(body, 100, 4))
	r := execute(s, false)
	pin := 1
	want := []rowChoice{{
		Index:      0,
		Candidates: []int{5},
		Exclusions: map[int]rowExclusion{
			0: {Reason: "self"},
			1: {Reason: "target"},
			2: {Reason: "overlap"},
			3: {Reason: "target"},
			4: {Reason: "pinned", Pin: &pin},
		},
	}}
	if r.Status != "computed" || !reflect.DeepEqual(r.RowChoices, want) {
		t.Fatalf("result = %+v, want %+v", r, want)
	}
	// Six tests, three rows through the first match, five rows for index 5.
	if r.Decisions != 14 {
		t.Fatalf("decisions = %d, want 14", r.Decisions)
	}
}

func TestRowChoicesEmptyCandidatesAndPinZero(t *testing.T) {
	body := `{
		"heavy_pairs":[[0,1],[2,3]],
		"target":[4,5],
		"requested":[1,0],
		"pins":[
			{"heavy_pair":[4,6],"rows":[[1,0]]},
			{"heavy_pair":[5,7],"rows":[[0,1]]}
		]
	}`
	code, stdout, stderr := runRowChoicesCLI(rowChoicesInput(body, 6, 3))
	if code != 0 || stderr != "" {
		t.Fatalf("exit %d, stdout %q, stderr %q", code, stdout, stderr)
	}
	var r result
	if err := json.Unmarshal([]byte(stdout), &r); err != nil {
		t.Fatal(err)
	}
	if r.Status != "computed" || r.Decisions != 6 || len(r.RowChoices) != 2 {
		t.Fatalf("unexpected result: %+v", r)
	}
	for i, record := range r.RowChoices {
		if record.Index != i || record.Candidates == nil || len(record.Candidates) != 0 {
			t.Fatalf("expected empty candidate array: %+v", record)
		}
		e := record.Exclusions[1-i]
		if e.Reason != "pinned" || e.Pin == nil || *e.Pin != 0 {
			t.Fatalf("expected first pin index zero: %+v", e)
		}
		if self := record.Exclusions[i]; self.Reason != "self" || self.Pin != nil {
			t.Fatalf("unexpected self exclusion: %+v", self)
		}
	}
}

func TestRowChoicesOptionalPins(t *testing.T) {
	const base = `{"heavy_pairs":[[0,1],[2,3]],"target":[4,5],"requested":[0]`
	for _, suffix := range []string{
		`}`,
		`,"pins":[]}`,
		`,"pins":[{"heavy_pair":[4,6],"rows":[]}]}`,
	} {
		s := parseRowChoicesTestSpec(t, rowChoicesInput(base+suffix, 2, 3))
		if s.rowChoices.Pins == nil {
			t.Fatal("omitted pins must be treated as an empty array")
		}
		r := execute(s, false)
		if r.Status != "computed" || r.Decisions != 2 || len(r.RowChoices) != 1 ||
			!slices.Equal(r.RowChoices[0].Candidates, []int{1}) {
			t.Fatalf("unexpected result: %+v", r)
		}
	}
}

func TestRowChoicesInvalidInput(t *testing.T) {
	const valid = `{"heavy_pairs":[[0,1],[2,3],[0,4],[5,6]],"target":[7,8],"requested":[0],"pins":[{"heavy_pair":[7,9],"rows":[[0,1]]}]}`
	tests := []struct {
		name string
		from string
		to   string
	}{
		{"missing heavy_pairs", `"heavy_pairs":[[0,1],[2,3],[0,4],[5,6]],`, ``},
		{"empty heavy_pairs", `[[0,1],[2,3],[0,4],[5,6]]`, `[]`},
		{"heavy_pairs not array", `[[0,1],[2,3],[0,4],[5,6]]`, `{}`},
		{"short heavy pair", `[0,1]`, `[0]`},
		{"long heavy pair", `[0,1]`, `[0,1,2]`},
		{"empty heavy pair", `[0,1]`, `[]`},
		{"repeated heavy endpoint", `[0,1]`, `[1,1]`},
		{"negative heavy label", `[0,1]`, `[-1,1]`},
		{"negative second heavy label", `[0,1]`, `[0,-1]`},
		{"overflow heavy label", `[0,1]`, `[0,9223372036854775808]`},
		{"fractional heavy label", `[0,1]`, `[0,1.5]`},
		{"exponent heavy label", `[0,1]`, `[0,1e0]`},
		{"string heavy label", `[0,1]`, `[0,"1"]`},
		{"missing target", `"target":[7,8],`, ``},
		{"short target", `"target":[7,8]`, `"target":[7]`},
		{"long target", `"target":[7,8]`, `"target":[7,8,9]`},
		{"repeated target endpoint", `"target":[7,8]`, `"target":[7,7]`},
		{"negative target label", `"target":[7,8]`, `"target":[7,-8]`},
		{"noninteger target", `"target":[7,8]`, `"target":[7,8.0]`},
		{"overflow target", `"target":[7,8]`, `"target":[7,9223372036854775808]`},
		{"missing requested", `"requested":[0],`, ``},
		{"empty requested", `"requested":[0]`, `"requested":[]`},
		{"duplicate requested", `"requested":[0]`, `"requested":[0,0]`},
		{"negative requested", `"requested":[0]`, `"requested":[-1]`},
		{"large requested", `"requested":[0]`, `"requested":[4]`},
		{"fractional requested", `"requested":[0]`, `"requested":[0.0]`},
		{"requested not array", `"requested":[0]`, `"requested":0`},
		{"requested incident to target", `"target":[7,8]`, `"target":[1,8]`},
		{"pins not array", `"pins":[{"heavy_pair":[7,9],"rows":[[0,1]]}]`, `"pins":{}`},
		{"pin not object", `{"heavy_pair":[7,9],"rows":[[0,1]]}`, `[]`},
		{"missing pin heavy_pair", `"heavy_pair":[7,9],`, ``},
		{"missing pin rows", `,"rows":[[0,1]]`, ``},
		{"short pin heavy pair", `[7,9]`, `[7]`},
		{"long pin heavy pair", `[7,9]`, `[7,9,10]`},
		{"repeated pin heavy endpoint", `[7,9]`, `[7,7]`},
		{"negative pin label", `[7,9]`, `[-7,9]`},
		{"fractional pin label", `[7,9]`, `[7,9.0]`},
		{"overflow pin label", `[7,9]`, `[7,9223372036854775808]`},
		{"pin rows not array", `"rows":[[0,1]]`, `"rows":{}`},
		{"empty pin row", `"rows":[[0,1]]`, `"rows":[[]]`},
		{"short pin row", `"rows":[[0,1]]`, `"rows":[[0]]`},
		{"long pin row", `"rows":[[0,1]]`, `"rows":[[0,1,2]]`},
		{"repeated pin row endpoint", `"rows":[[0,1]]`, `"rows":[[0,0]]`},
		{"negative first coordinate", `"rows":[[0,1]]`, `"rows":[[-1,1]]`},
		{"negative second coordinate", `"rows":[[0,1]]`, `"rows":[[0,-1]]`},
		{"large first coordinate", `"rows":[[0,1]]`, `"rows":[[4,1]]`},
		{"large second coordinate", `"rows":[[0,1]]`, `"rows":[[0,4]]`},
		{"fractional pin coordinate", `"rows":[[0,1]]`, `"rows":[[0,1.0]]`},
		{"pin reuses first coordinate", `"rows":[[0,1]]`, `"rows":[[0,1],[0,3]]`},
		{"pin reuses second coordinate", `"rows":[[0,1]]`, `"rows":[[0,1],[3,1]]`},
		{"pin reuses reversed row", `"rows":[[0,1]]`, `"rows":[[0,1],[1,0]]`},
		{"overlapping endpoint heavy pairs", `"rows":[[0,1]]`, `"rows":[[0,2]]`},
		{"first endpoint overlaps pin", `[7,9]`, `[7,1]`},
		{"second endpoint overlaps pin", `[7,9]`, `[3,9]`},
		{"unknown object field", `"target":[7,8]`, `"target":[7,8],"extra":0`},
		{"unknown pin field", `"heavy_pair":[7,9]`, `"heavy_pair":[7,9],"extra":0`},
		{"case sensitive object field", `"target"`, `"Target"`},
		{"case sensitive pin field", `"rows"`, `"Rows"`},
		{"duplicate object key", `"target":[7,8]`, `"target":[7,8],"target":[7,8]`},
		{"duplicate pin key", `"rows":[[0,1]]`, `"rows":[],"rows":[[0,1]]`},
		{"null heavy_pairs", `[[0,1],[2,3],[0,4],[5,6]]`, `null`},
		{"null heavy pair", `[0,1]`, `null`},
		{"null heavy label", `[0,1]`, `[null,1]`},
		{"null target", `"target":[7,8]`, `"target":null`},
		{"null requested", `"requested":[0]`, `"requested":null`},
		{"null requested coordinate", `"requested":[0]`, `"requested":[null]`},
		{"null pins", `"pins":[{"heavy_pair":[7,9],"rows":[[0,1]]}]`, `"pins":null`},
		{"null pin", `{"heavy_pair":[7,9],"rows":[[0,1]]}`, `null`},
		{"null pin heavy_pair", `[7,9]`, `null`},
		{"null pin rows", `"rows":[[0,1]]`, `"rows":null`},
		{"null pin row", `"rows":[[0,1]]`, `"rows":[null]`},
		{"null pin coordinate", `"rows":[[0,1]]`, `"rows":[[null,1]]`},
	}
	check := func(t *testing.T, raw string) {
		t.Helper()
		if _, err := parseSpec([]byte(raw)); err == nil {
			t.Fatalf("parseSpec accepted invalid input: %s", raw)
		}
		code, stdout, stderr := runRowChoicesCLI(raw)
		if code != 2 || stdout != "" || stderr == "" {
			t.Fatalf("exit %d, stdout %q, stderr %q", code, stdout, stderr)
		}
	}
	parseRowChoicesTestSpec(t, rowChoicesInput(valid, 100, 64))
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			body := strings.Replace(valid, tc.from, tc.to, 1)
			if body == valid {
				t.Fatal("test replacement did not modify input")
			}
			check(t, rowChoicesInput(body, 100, 64))
		})
	}
	for _, tc := range []struct {
		name string
		raw  string
	}{
		{"missing row_choices", `{"mode":"row_choices","max_decisions":100,"max_bits":64}`},
		{"null row_choices", rowChoicesInput(`null`, 100, 64)},
		{"array row_choices", rowChoicesInput(`[]`, 100, 64)},
		{"unknown top field", strings.Replace(rowChoicesInput(valid, 100, 64), `"mode":`, `"extra":0,"mode":`, 1)},
		{"inapplicable top field", strings.Replace(rowChoicesInput(valid, 100, 64), `"mode":`, `"vars":[],"mode":`, 1)},
		{"duplicate top field", strings.Replace(rowChoicesInput(valid, 100, 64), `"mode":`, `"row_choices":{},"mode":`, 1)},
		{"inapplicable mode", strings.Replace(rowChoicesInput(valid, 100, 64), `"mode":"row_choices"`, `"mode":"count","vars":[],"predicate":true`, 1)},
		{"zero decisions", rowChoicesInput(valid, 0, 64)},
		{"zero bits", rowChoicesInput(valid, 100, 0)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			check(t, tc.raw)
		})
	}
}

func checkRowChoicesBudgetExceeded(t *testing.T, input string, wantDecisions int) {
	t.Helper()
	s := parseRowChoicesTestSpec(t, input)
	r := execute(s, false)
	if r.Status != "budget_exceeded" || r.Decisions != wantDecisions || r.RowChoices != nil || r.Error == "" {
		t.Fatalf("unexpected budget result: %+v", r)
	}
	code, stdout, stderr := runRowChoicesCLI(input)
	if code != 1 || stderr == "" {
		t.Fatalf("exit %d, stdout %q, stderr %q", code, stdout, stderr)
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal([]byte(stdout), &fields); err != nil {
		t.Fatalf("invalid JSON report: %v: %s", err, stdout)
	}
	if string(fields["status"]) != `"budget_exceeded"` || string(fields["decisions"]) != fmt.Sprint(wantDecisions) {
		t.Fatalf("unexpected budget report: %s", stdout)
	}
	if _, ok := fields["row_choices"]; ok {
		t.Fatalf("partial result in budget report: %s", stdout)
	}
}

func TestRowChoicesBitBudget(t *testing.T) {
	for _, tc := range []struct {
		name string
		body string
		bits int
	}{
		{
			"heavy label",
			`{"heavy_pairs":[[0,1],[2,8]],"target":[4,5],"requested":[0]}`,
			3,
		},
		{
			"target label",
			`{"heavy_pairs":[[0,1]],"target":[8,2],"requested":[0]}`,
			3,
		},
		{
			"disjoint empty pin label",
			`{"heavy_pairs":[[0,1]],"target":[2,3],"requested":[0],"pins":[{"heavy_pair":[4,8],"rows":[]}]}`,
			3,
		},
		{
			"maximum coordinate",
			`{"heavy_pairs":[[0,1],[0,2],[0,3],[1,2],[1,3]],"target":[2,3],"requested":[0]}`,
			2,
		},
		{
			"maximum int64 label",
			`{"heavy_pairs":[[0,9223372036854775807]],"target":[1,2],"requested":[0]}`,
			62,
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			checkRowChoicesBudgetExceeded(t, rowChoicesInput(tc.body, 100, tc.bits), 0)
			s := parseRowChoicesTestSpec(t, rowChoicesInput(tc.body, 100, tc.bits+1))
			if r := execute(s, false); r.Status != "computed" {
				t.Fatalf("expected success with one more bit: %+v", r)
			}
		})
	}
}

func TestRowChoicesDecisionBudget(t *testing.T) {
	c := rowChoices723Fixture("M3", []int{7, 1})
	input := encodeRowChoicesFixture(t, c, 64, 4)
	code, stdout, stderr := runRowChoicesCLI(input)
	if code != 0 || stderr != "" {
		t.Fatalf("exit %d, stdout %q, stderr %q", code, stdout, stderr)
	}
	var r result
	if err := json.Unmarshal([]byte(stdout), &r); err != nil {
		t.Fatal(err)
	}
	checkRowChoices723(t, &r, []int{4, 6})
	if r.Decisions != 64 {
		t.Fatalf("decisions = %d, want 64", r.Decisions)
	}
	checkRowChoicesBudgetExceeded(t, encodeRowChoicesFixture(t, c, 63, 4), 63)

	// The final decision in this example inspects a pin row, not a table index.
	const body = `{"heavy_pairs":[[0,1],[2,3]],"target":[4,5],"requested":[0],"pins":[{"heavy_pair":[4,6],"rows":[[0,1]]}]}`
	s := parseRowChoicesTestSpec(t, rowChoicesInput(body, 3, 3))
	if got := execute(s, false); got.Status != "computed" || got.Decisions != 3 {
		t.Fatalf("unexpected exact-budget result: %+v", got)
	}
	checkRowChoicesBudgetExceeded(t, rowChoicesInput(body, 2, 3), 2)
}

func TestRowChoicesRejectLean(t *testing.T) {
	input := encodeRowChoicesFixture(t, rowChoices723Fixture("M4", []int{1, 7}), 100, 4)
	path := filepath.Join(t.TempDir(), "certificate.lean")
	for _, args := range [][]string{
		{"-emit", path},
		{"-format", "lean"},
		{"-format", "markdown", "-emit", path},
		{"-format", "lean", "-emit", path},
	} {
		code, stdout, stderr := runRowChoicesCLI(input, args...)
		if code != 2 || stdout != "" || !strings.Contains(stderr, "row_choices") {
			t.Fatalf("args %v: exit %d, stdout %q, stderr %q", args, code, stdout, stderr)
		}
		if _, err := os.Stat(path); !os.IsNotExist(err) {
			t.Fatalf("unexpected Lean output at %s: %v", path, err)
		}
	}
}

func TestRowChoicesMarkdown(t *testing.T) {
	c := rowChoices723Fixture("M3", []int{7, 1})
	input := encodeRowChoicesFixture(t, c, 64, 4)
	code, stdout, stderr := runRowChoicesCLI(input, "-format", "markdown")
	if code != 0 || stderr != "" {
		t.Fatalf("exit %d, stdout %q, stderr %q", code, stdout, stderr)
	}
	first := strings.Index(stdout, `{"index":1,"candidates":[4,6],"exclusions":`)
	second := strings.Index(stdout, `{"index":7,"candidates":[0,3],"exclusions":`)
	if !strings.Contains(stdout, "**computed** (64 decisions)") || first < 0 || second <= first {
		t.Fatalf("unexpected Markdown report: %s", stdout)
	}
	code, stdout, stderr = runRowChoicesCLI(encodeRowChoicesFixture(t, c, 63, 4), "-format", "markdown")
	if code != 1 || stderr == "" || !strings.Contains(stdout, "**budget_exceeded**") ||
		strings.Contains(stdout, `"candidates"`) || strings.Contains(stdout, `"exclusions"`) {
		t.Fatalf("unexpected Markdown budget report: exit %d, stdout %q, stderr %q", code, stdout, stderr)
	}
}
