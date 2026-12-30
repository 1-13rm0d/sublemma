package main

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"
)

func TestRefuteIdeal(t *testing.T) {
	const x = `{"exp":[1],"num":"1","den":"1"}`
	const one = `{"exp":[0],"num":"1","den":"1"}`
	const half = `{"exp":[0],"num":"1","den":"2"}`
	for _, tc := range []struct {
		field, g, extra, value string
		point                  int
	}{
		{"F2", x + "," + one, "", "1", 1},
		{"Q", x + "," + one, "", "1", -1},
		{"F2", x + "," + one, `,"target":[` + x + "]", "1", 1},
		{"Q", x + "," + one, `,"target":[` + x + "," + half + "]", "-1/2", -1},
		{"F2", one, "", "", 0},
		{"Q", one, "", "", 0},
		{"Q", x, `,"target":[` + x + "]", "", 0},
		{"F2", x, `,"target":[` + x + "]", "", 0},
		{"Q", x + "," + one, `,"max_bound":0`, "", 0},
	} {
		src := `{"version":1,"field":"` + tc.field + `","n_vars":1,"generators":[[` + tc.g + "]]" + tc.extra + "}"
		var out bytes.Buffer
		if err := run([]string{"-mode", "refute", "-spec", "-"}, strings.NewReader(src), &out); err != nil {
			t.Fatal(err)
		}
		var got struct {
			Status  string
			Witness []int
			Value   string `json:"target_value"`
		}
		if err := json.Unmarshal(out.Bytes(), &got); err != nil {
			t.Fatal(err)
		}
		if tc.value == "" {
			if got.Status != "NO_WITNESS" || got.Witness != nil {
				t.Fatal(got)
			}
			continue
		}
		if got.Status != "REFUTED" || got.Value != tc.value || len(got.Witness) != 1 || got.Witness[0] != tc.point {
			t.Fatal(src, got)
		}
	}
}
func TestRefuteIdealInvalid(t *testing.T) {
	const src = `{"version":1,"field":"Q","n_vars":1,"generators":[]`
	for _, s := range []string{src, src + "}{}", src + `,"extra":0}`, src + `,"max_bound":-1}`, src + `,"max_bound":33}`, src + `,"target":null}`, strings.Replace(src, "1", "2", 1) + "}", strings.Replace(src, "Q", "R", 1) + "}", strings.Replace(src, "vars\":1", "vars\":13", 1) + "}"} {
		if run([]string{"-mode", "refute"}, strings.NewReader(s), &bytes.Buffer{}) == nil {
			t.Fatal(s)
		}
	}
}
