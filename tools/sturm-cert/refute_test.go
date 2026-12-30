package main

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"
)

func TestRefuteSturm(t *testing.T) {
	for _, tc := range []struct {
		fields   string
		negative bool
	}{
		{`"poly":["1","0","1"]`, false},
		{`"poly":["0"]`, false},
		{`"poly":["0","-1","1"],"interval":["0","0"]`, false},
		{`"poly":["100","1"]`, true},
		{`"poly":["100","0","-1"]`, true},
		{`"poly":["0","-1","1"],"interval":["1/2","1/2"]`, true},
		{`"poly":["102","-2030","10000"],"interval":["0","1"]`, true},
		{`"poly":["102","-2030","10000"]`, true},
	} {
		src := `{"version":1,` + tc.fields + "}"
		var out bytes.Buffer
		if err := run([]string{"-mode", "refute", "-spec", "-"}, strings.NewReader(src), &out); err != nil {
			t.Fatal(err)
		}
		var got map[string]string
		if err := json.Unmarshal(out.Bytes(), &got); err != nil {
			t.Fatal(err)
		}
		if !tc.negative {
			if got["status"] != "NO_WITNESS" || len(got) != 1 {
				t.Fatal(got)
			}
			continue
		}
		x, ok := new(rat).SetString(got["witness"])
		if !ok || got["status"] != "REFUTED" {
			t.Fatal(src, got)
		}
		in, _ := decode([]byte(src))
		p, _ := parse(in["poly"])
		sum, power := integer(0), integer(1)
		for _, c := range p {
			sum.Add(sum, new(rat).Mul(c, power))
			power.Mul(power, x)
		}
		if sum.Sign() >= 0 || got["value"] != sum.RatString() {
			t.Fatal(got)
		}
		if ab, err := parse(in["interval"]); err == nil && (x.Cmp(ab[0]) < 0 || x.Cmp(ab[1]) > 0) {
			t.Fatal(got)
		}
	}
}
func TestRefuteSturmInvalid(t *testing.T) {
	for _, src := range []string{`{`, `{"version":2,"poly":["1"]}`, `{"version":1,"poly":[]}`, `{"version":1,"poly":["1/0"]}`, `{"version":1,"poly":["0"],"interval":["2","1"]}`, `{"version":1,"poly":["1"],"x":0}`, `{"version":1,"poly":["1"]}{}`} {
		if run([]string{"-mode", "refute"}, strings.NewReader(src), &bytes.Buffer{}) == nil {
			t.Fatal(src)
		}
	}
}
