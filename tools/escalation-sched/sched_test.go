package main

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"testing"
)

func cli(t *testing.T, args, input string) map[string]any {
	t.Helper()
	v, err := run(strings.Fields(args), strings.NewReader(input))
	if err != nil {
		t.Fatal(err)
	}
	if _, err = json.Marshal(v); err != nil {
		t.Fatal(err)
	}
	return v.(map[string]any)
}

// Exhaustively optimize over stopping now and opening each remaining arm.
func oracle(arms []arm, best rat) rat {
	ans := best
	for i, a := range arms {
		rest := slices.Delete(slices.Clone(arms), i, i+1)
		u := num(0).sub(a.Cost)
		for _, o := range a.Outcomes {
			next := best
			if o.Value.cmp(next) > 0 {
				next = o.Value
			}
			u = u.add(o.Prob.mul(oracle(rest, next)))
		}
		if u.cmp(ans) > 0 {
			ans = u
		}
	}
	return ans
}
func TestDP(t *testing.T) {
	for n := 3; n <= 4; n++ {
		for mask := 0; mask < 1<<n; mask++ {
			for _, v := range []int64{-3, 0, 2, 6} {
				p := problem{Outside: num(v)}
				for j := 0; j < n; j++ {
					cost := num(1 + int64((mask>>j)&1)*3)
					p.Arms = append(p.Arms, arm{ID: fmt.Sprint(j), Cost: cost, Outcomes: []outcome{
						{num(int64(j - 2)), num(1).div(num(3))}, {num(int64(2*j + 1)), num(2).div(num(3))},
					}})
				}
				want := oracle(p.Arms, p.Outside)
				r, err := solve(p, true)
				if err != nil || r["expected_utility"].(rat).cmp(want) != 0 || r["capped_value"].(rat).cmp(want) != 0 {
					t.Fatalf("n=%d mask=%d outside=%d want %s got %v %v", n, mask, v, want, r, err)
				}
			}
		}
	}
}

const sample = `{"arms":[{"id":"A","cost":1,"outcomes":[{"value":10,"prob":"1/2"},{"value":0,"prob":0.5}]},{"id":"B","cost":1,"outcomes":[{"value":5,"prob":1}]}]}`

func TestStopping(t *testing.T) {
	r := cli(t, "simulate", strings.Replace(sample, `{"arms"`, `{"order":["B","A"],"arms"`, 1))
	// A first earns (10+4)/2-1. Always opening pays both costs even on success.
	always := num(10 + 5).div(num(2)).sub(num(2))
	u := r["expected_utility"].(rat)
	if u.cmp(num(6)) != 0 || r["custom_utility"].(rat).cmp(always) != 0 || always.cmp(u) >= 0 {
		t.Fatal(r)
	}
	r = cli(t, "weitzman", `{"arms":[
 {"id":"z","cost":"0.25","outcomes":[{"value":"3/4","prob":"1"}]},
 {"id":"a","cost":"1e-3","outcomes":[{"value":0.501,"prob":0.75},{"value":"501/1000","prob":"1/4"}]},
 {"id":"b","cost":1,"outcomes":[{"value":1,"prob":1}]},
 {"id":"c","cost":1,"outcomes":[{"value":"-5","prob":1}]}]}`)
	if !slices.Equal(r["order"].([]string), []string{"a", "z"}) || !slices.Equal(r["skipped"].([]string), []string{"b", "c"}) || r["reservation_values"].(map[string]rat)["c"].RatString() != "-6" {
		t.Fatal(r)
	}
}

func TestLuby(t *testing.T) {
	var sum int64
	for i, w := range []int64{1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, 16} {
		sum += w
		if got, s := luby(int64(i + 1)); got != w || s.cmp(num(sum)) != 0 {
			t.Fatal(i+1, got, s)
		}
	}
	for _, tc := range [][3]int64{{1023, 512, 5120}, {1024, 1, 5121}, {2047, 1024, 11264}} {
		if got, s := luby(tc[0]); got != tc[1] || s.cmp(num(tc[2])) != 0 {
			t.Fatal(tc, got, s)
		}
	}
	ts := cli(t, "luby --steps 9 --unit 1/3 --budget 4/3", "")["terms"].([]term)
	if len(ts) != 3 || ts[2].Duration.RatString() != "2/3" || ts[2].Cumulative.RatString() != "4/3" {
		t.Fatal(ts)
	}
	ts = cli(t, "luby", `{"step":1024,"unit":0.5}`)["terms"].([]term)
	if len(ts) != 1 || ts[0].Cumulative.RatString() != "5121/2" {
		t.Fatal(ts)
	}
}
func TestRuntime(t *testing.T) {
	r := cli(t, "simulate", `{"runtime_dist":[{"steps":1,"prob":"1/2"},{"steps":1000,"prob":"1/2"}],"cutoff":1000}`)
	// Direct independent expansion to the first guaranteed success.
	want, survive := num(0), num(1)
	for i := int64(1); ; i++ {
		x, _ := luby(i)
		survive = survive.div(num(2))
		want = want.add(survive.mul(num(1 + min(x, 1000))))
		if x >= 1000 {
			break
		}
	}
	got := r["luby_expected"].(rat)
	if got.cmp(want) != 0 || got.cmp(num(3)) >= 0 || r["fixed_expected"] != "1001/2" || r["l_star"].(rat).cmp(num(2)) != 0 || r["bound_40"] != "640" || r["bound_192"] != "2304" {
		t.Fatal(r)
	}
	r = cli(t, "luby", `{"steps":5,"runtime_dist":[{"steps":3,"prob":1}]}`)["analysis"].(map[string]any)
	if r["bound_40"] != "120 * (log2(3) + 7)" || r["luby_expected"].(rat).cmp(num(11)) != 0 {
		t.Fatal(r)
	}
}
func TestReject(t *testing.T) {
	reject := func(args, input string) {
		t.Helper()
		if _, err := run(strings.Fields(args), strings.NewReader(input)); err == nil {
			t.Errorf("accepted %s %s", args, input)
		}
	}
	for _, s := range []string{"0", "-1", "null", "true", "NaN", "Inf", `"NaN"`, `"Inf"`, `"1/0"`, `"1/-2"`, `"1x"`, `"0x1"`, `"1_0"`, `"1e"`} {
		reject("weitzman", strings.Replace(sample, `"cost":1`, `"cost":`+s, 1))
	}
	for _, s := range []string{"-1", "0", "0.4", "1.1"} {
		reject("simulate", strings.Replace(sample, "0.5", s, 1))
	}
	for _, s := range []string{"", sample + "{}", sample + "!", `{"arms":[]}`, `{"arms":[null]}`, strings.Replace(sample, "arms", "Arms", 1), strings.Replace(sample, `"B"`, `"A"`, 1), strings.Replace(sample, `"id"`, `"extra":0,"id"`, 1), strings.Replace(sample, `"cost"`, `"cost":2,"cost"`, 1)} {
		reject("weitzman", s)
	}
	for _, args := range []string{"--step 0", "--steps -1", "--steps 100001", "--step 1 --steps 1", "--steps 1 --unit 0", "--steps 1 --unit -1", "--steps 2 --budget -1", "--in - --step 1"} {
		reject("luby "+args, "")
	}
	for _, d := range []string{`[]`, `[{"steps":0,"prob":1}]`, `[{"steps":1,"prob":0.9}]`, `[{"steps":1,"prob":-1}]`, `null`} {
		reject("luby", `{"step":1,"runtime_dist":`+d+"}")
	}
}

func TestBoundaries(t *testing.T) {
	for _, order := range []string{`["A","A"]`, `["A"]`, `["A","X"]`} {
		input := strings.Replace(sample, `{"arms"`, `{"order":`+order+`,"arms"`, 1)
		if _, err := run([]string{"simulate"}, strings.NewReader(input)); err == nil {
			t.Fatal(order)
		}
	}
	r := cli(t, "simulate", strings.Replace(sample, `{"arms"`, `{"outside_option":8,"arms"`, 1))
	if len(r["order"].([]string)) != 0 || r["expected_utility"].(rat).cmp(num(8)) != 0 {
		t.Fatal(r)
	}
	r = cli(t, "simulate", `{"runtime_dist":[{"steps":2,"prob":1}],"cutoff":1}`)
	if r["fixed_expected"] != "infinity" || r["luby_expected"].(rat).cmp(num(4)) != 0 {
		t.Fatal(r)
	}
	r = cli(t, "luby --step 9223372036854775807", "")
	if r["terms"].([]term)[0].Cumulative.RatString() != "290536219160925437952" {
		t.Fatal(r)
	}
	if _, err := run([]string{"luby", "--step", "0", "--step", "1"}, strings.NewReader("")); err == nil {
		t.Fatal("accepted repeated flag")
	}
}

const (
	ucbArms  = `[{"id":"z","execution_wh":"1","verification_wh":"0"},{"id":"a","execution_wh":"0","verification_wh":"1"}]`
	ucbInit  = `{"id":"z","reward":"0"},{"id":"a","reward":"0"}`
	ucbInput = `{"budget_wh":"3","arms":` + ucbArms + `,"history":[` + ucbInit + `]}`
)

func TestUCBReplay(t *testing.T) {
	for _, tc := range []struct{ input, action, id, cost, left string }{
		{ucbInput, "pull", "z", "1", "1"},
		{strings.Replace(ucbInput, `"a","reward":"0"`, `"a","reward":"1e-100"`, 1), "pull", "a", "1", "1"},
		{strings.Replace(ucbInput, ucbInit, ucbInit+`,{"id":"z","reward":"0"}`, 1), "stop", "a", "1", "0"},
	} {
		got := cli(t, "ucb --in -", tc.input)
		if len(got) != 4 || got["action"] != tc.action || got["id"] != tc.id || got["cost_wh"] != tc.cost || got["remaining_wh"] != tc.left {
			t.Fatal(got)
		}
	}
	// The later two arms tie above the first. Array order wins over lexical order.
	three := strings.NewReplacer(`"arms":[`, `"arms":[{"id":"b","execution_wh":"1","verification_wh":"0"},`,
		`"history":[`, `"history":[{"id":"b","reward":"0"},`, `"reward":"0"`, `"reward":"1"`).Replace(ucbInput)
	if got := cli(t, "ucb", three); got["id"] != "z" {
		t.Fatal(got)
	}
	// z wins at t=3 even though only a fits.
	partial := strings.NewReplacer(`"3"`, `"3.5"`, `"execution_wh":"1"`, `"execution_wh":"1.5"`, `"z","reward":"0"`, `"z","reward":"1"`).Replace(ucbInput)
	got := cli(t, "ucb -in -", partial)
	if got["action"] != "stop" || got["id"] != "z" || got["cost_wh"] != "3/2" || got["remaining_wh"] != "1" {
		t.Fatal(got)
	}
}

func TestUCBPrecision(t *testing.T) {
	input := strings.Replace(ucbInput, `"execution_wh":"1"`, `"execution_wh":"1.0000000000000000000000001"`, 1)
	var s ucbSpec
	if err := decode([]byte(input), &s); err != nil {
		t.Fatal(err)
	}
	if got, err := replayUCB(s, 64); got != nil || err == nil || !strings.Contains(err.Error(), "precision") {
		t.Fatal(got, err)
	}
	if got := cli(t, "ucb", input); got["id"] != "a" {
		t.Fatal(got)
	}
	for _, tc := range []struct{ x, lo, hi string }{
		{"0", "0", "0"}, {"1/4", "1/2", "1/2"}, {"1/3", "1/2", "3/4"}, {"1/2", "1/2", "3/4"}, {"17/64", "1/2", "3/4"},
	} {
		x, err := parse(tc.x)
		if err != nil || gridSqrt(x, 2, false).RatString() != tc.lo || gridSqrt(x, 2, true).RatString() != tc.hi {
			t.Fatal(tc)
		}
	}
}

func TestUCBReject(t *testing.T) {
	reject := func(args, input string) {
		t.Helper()
		if got, err := run(strings.Fields(args), strings.NewReader(input)); err == nil || got != nil {
			t.Errorf("accepted %s %s: %v", args, input, got)
		}
	}
	for _, args := range []string{"-in - --in -", "-in=", "-in", "extra", "--step 1"} {
		reject("ucb "+args, ucbInput)
	}
	for _, pair := range [][2]string{
		{`"budget_wh":"3",`, ""}, {`"arms":` + ucbArms + ",", ""}, {`,"history":[` + ucbInit + "]", ""},
		{`"3"`, "null"}, {ucbArms, "null"}, {"[" + ucbInit + "]", "null"},
		{`"3"`, `"1"`}, {`"3"`, "100"}, {`"3"`, "false"},
		{ucbArms, "[]"}, {ucbArms, `[{"id":"z","execution_wh":"1","verification_wh":"0"}]`},
		{`"execution_wh":"1",`, ""}, {`,"verification_wh":"0"`, ""},
		{`"execution_wh":"0"`, `"execution_wh":"-1/2"`},
		{`"execution_wh":"1"`, `"execution_wh":"0"`},
		{`"execution_wh":"1"`, `"execution_wh":1`},
		{`"verification_wh":"0"`, `"verification_wh":"-1/2"`},
		{`"verification_wh":"0"`, `"verification_wh":true`},
		{`"id":"z",`, ""}, {`"a"`, `"z"`},
		{"budget_wh", "Budget_wh"}, {"reward", "Reward"}, {"arms", `extra":0,"arms`}, {"reward", `reward":"1","reward`},
		{ucbInit, `{"id":"z"}`}, {ucbInit, `{"reward":"0"}`},
		{ucbInit, `{"id":"a","reward":"0"}`}, {ucbInit, `{"id":"unknown","reward":"0"}`},
		{ucbInit, ucbInit + `,{"id":"a","reward":"0"}`}, {ucbInit, ucbInit + "," + ucbInit},
	} {
		reject("ucb", strings.Replace(ucbInput, pair[0], pair[1], 1))
	}
	for _, id := range []string{"", "A", "1a", "a-b", "a b", "é"} {
		reject("ucb", strings.ReplaceAll(ucbInput, `"z"`, fmt.Sprintf("%q", id)))
	}
	for _, value := range []string{`"-1/10"`, `"11/10"`, `"-1"`, `"2"`, `"1/0"`, `"bad"`, "0.5", "true", "null", "{}", "[]"} {
		reject("ucb", strings.Replace(ucbInput, `"reward":"0"`, `"reward":`+value, 1))
	}
}

func TestUCBFrontier9(t *testing.T) {
	const spec = `{"budget_wh":"100","arms":[
 {"id":"expensive","execution_wh":"9","verification_wh":"1"},
 {"id":"cheap","execution_wh":"1/2","verification_wh":"1/2"}],"history":[%s]}`
	var history []string
	counts := map[string]int{}
	for step := 0; ; step++ {
		got := cli(t, "ucb", fmt.Sprintf(spec, strings.Join(history, ",")))
		id, reward := "cheap", "1/2"
		if step == 0 {
			id, reward = "expensive", "3/4"
		}
		if got["id"] != id {
			t.Fatal(step, got)
		}
		if got["action"] == "stop" {
			if got["remaining_wh"] != "0" {
				t.Fatal(got)
			}
			break
		}
		if step >= 91 || got["action"] != "pull" {
			t.Fatal(step, got)
		}
		counts[id]++
		history = append(history, fmt.Sprintf(`{"id":%q,"reward":%q}`, id, reward))
	}
	loss := func(expensive, cheap int) rat {
		return num(50).sub(num(int64(expensive)).mul(num(3)).div(num(4))).sub(num(int64(cheap)).div(num(2)))
	}
	e, c := counts["expensive"], counts["cheap"]
	// Cost-blind UCB1 uses unit costs for selection but pays real costs.
	states := []ucbState{{cost: num(1), sum: num(0)}, {cost: num(1), sum: num(0)}}
	costs := []int{10, 1}
	rewards := []rat{num(3).div(num(4)), num(1).div(num(2))}
	left := 100
	for step := 0; ; step++ {
		i := step
		if step >= len(states) {
			var err error
			i, err = selectUCB(states, step+1, 4096)
			if err != nil {
				t.Fatal(err)
			}
		}
		if costs[i] > left {
			break
		}
		left -= costs[i]
		states[i].sum = states[i].sum.add(rewards[i])
		states[i].count++
	}
	if states[0].count != 9 || states[1].count != 6 || left != 4 {
		t.Fatal(states, left)
	}
	blind := num(50).sub(states[0].sum).sub(states[1].sum)
	if e != 1 || c != 90 || loss(e, c).RatString() != "17/4" || blind.RatString() != "161/4" || loss(e, c).cmp(blind) >= 0 {
		t.Fatal(counts, loss(e, c), blind)
	}
}
