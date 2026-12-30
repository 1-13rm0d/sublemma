package main

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"
)

func TestRefuteGram(t *testing.T) {
	for _, tc := range []struct{ gram, q string }{
		{`[["-1/2"]]`, "-1/2"},
		{`[["0","-2"],["-2","0"]]`, "-4"},
		{`[["1","2"],["2","1"]]`, "-3"},
		// Pivot on the last coordinate leaves a zero-diagonal block.
		{`[["1","3","1"],["3","4","2"],["1","2","1"]]`, "-2"},
		{`[["1","0"],["0","2"]]`, ""},
		{`[["1","2"],["2","4"]]`, ""},
	} {
		var out bytes.Buffer
		src := `{"gram":` + tc.gram + "}"
		if run([]string{"refute", "-spec", "-"}, strings.NewReader(src), &out, &out) != 0 {
			t.Fatal(out.String())
		}
		var got gramResult
		if json.Unmarshal(out.Bytes(), &got) != nil || !got.OK || got.QuadForm != tc.q {
			t.Fatal(src, out.String())
		}
		if tc.q == "" {
			if got.Status != "PSD_CERTIFIED" || got.Witness != nil {
				t.Fatal(got)
			}
			continue
		}
		var g [][]string
		if err := json.Unmarshal([]byte(tc.gram), &g); err != nil {
			t.Fatal(err)
		}
		if got.Status != "REFUTED" || len(got.Witness) != len(g) {
			t.Fatal(got)
		}
		q := rat(0)
		for i, row := range g {
			for j, c := range row {
				a, _ := parseRat(c)
				x, _ := parseRat(got.Witness[i])
				y, _ := parseRat(got.Witness[j])
				q.Add(q, mul(a, mul(x, y)))
			}
		}
		if q.RatString() != tc.q {
			t.Fatal(got)
		}
	}
}
func TestRefuteGramInvalid(t *testing.T) {
	for _, src := range []string{`{`, `{"gram":[]}`, `{"gram":[["1","0"]]}`, `{"gram":[["0","1"],["2","0"]]}`, `{"gram":[["1/0"]]}`, `{"gram":[["0"]],"x":0}`, `{"gram":[["1"]]}{}`} {
		var out bytes.Buffer
		if run([]string{"refute", "-spec", "-"}, strings.NewReader(src), &out, &out) != 2 {
			t.Fatal(src)
		}
	}
}
