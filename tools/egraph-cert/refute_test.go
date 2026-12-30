package main

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"
)

func TestRefuteModel(t *testing.T) {
	const legacy = `{"nodes":[{"const":"f"},{"const":"x"},{"app":[0,1]},{"app":[0,2]},{"app":[0,3]}],`
	const extended = `{"comm_ops":1,"ac_ops":1,"nodes":[{"const":"a"},{"const":"b"},{"comm":[0,0,1]},{"comm":[0,1,0]},{"ac":[0,[0,1,1]]},{"ac":[0,[1,0,1]]}],"assumptions":[],`
	for _, tc := range []struct {
		src string
		k   int
	}{
		{legacy + `"assumptions":[],"goal":[1,2]}`, 2},
		// A nontrivial orbit with period dividing three has size three.
		{legacy + `"assumptions":[[4,1]],"goal":[1,2]}`, 3},
		{legacy + `"assumptions":[[1,2]],"goal":[2,3]}`, 0},
		{extended + `"goal":[2,4]}`, 2},
		{extended + `"goal":[2,3]}`, 0},
		{extended + `"goal":[4,5]}`, 0},
	} {
		var out bytes.Buffer
		if err := run([]string{"-mode", "refute", "-spec", "-"}, strings.NewReader(tc.src), &out); err != nil {
			t.Fatal(err)
		}
		var got modelResult
		if err := json.Unmarshal(out.Bytes(), &got); err != nil {
			t.Fatal(err)
		}
		if tc.k == 0 {
			if got.Status != "NO_WITNESS" {
				t.Fatal(got)
			}
			continue
		}
		if got.Status != "REFUTED" || got.Domain != tc.k || got.Left == nil || got.Right == nil || *got.Left == *got.Right {
			t.Fatal(tc.src, got)
		}
		if tc.k == 3 {
			f, x := got.Constants["f"], got.Constants["x"]
			apply := func(v int) int { return got.Tables["app"][3*f+v] }
			if apply(apply(apply(x))) != x || x != *got.Left || apply(x) != *got.Right {
				t.Fatal(got)
			}
		}
		if strings.HasPrefix(tc.src, extended) {
			for name, rule := range map[string]string{"comm:0": "Comm", "ac:0": "ACPerm"} {
				var op table
				if copy(op[:], got.Tables[name]) != 4 || !op.lawful(2, rule) {
					t.Fatal(got)
				}
			}
		}
	}
}
func TestRefuteInvalidModel(t *testing.T) {
	for _, src := range []string{`{`, `{"nodes":[{"const":"x"}],"assumptions":[],"goal":[0,0],"extra":1}`, `{"nodes":[{"const":"x"}],"assumptions":[],"goal":[0,0]}{}`, `{"comm_ops":0,"ac_ops":0,"nodes":[{"const":"x"},{"comm":[0,0,0]}],"assumptions":[],"goal":[0,1]}`} {
		if run([]string{"-mode", "refute"}, strings.NewReader(src), &bytes.Buffer{}) == nil {
			t.Fatal(src)
		}
	}
	p := problem{Nodes: []node{{Name: "a"}, {Name: "b"}}, Goal: pair{0, 1}}
	for rule, op := range map[string]table{"Cong": {0, 1, 1, 2}, "Comm": {0, 0, 1, 1}, "ACPerm": {1, 1, 1, 0}} {
		m := model{2, map[string]int{"a": 0, "b": 1}, map[head]table{{rule, 0}: op}}
		if _, err := m.verifyModel(p); err == nil {
			t.Fatal(rule)
		}
	}
}
