package main

import (
	"bytes"
	"strings"
	"testing"
)

const valid = `{"nodes":[{"const":"p"},{"app":[0,0]}],"roots":[1]}`

func TestInvalidWire(t *testing.T) {
	for _, s := range []string{
		"", valid + " ", valid + "x", valid + valid,
		`{"nodes":[{"app":[0,0]}],"roots":[0]}`,
		`{"nodes":[{"app":[1,1]},{"const":"p"}],"roots":[0]}`,
		`{"nodes":[{"const":"p"},{"const":"p"}],"roots":[0,1]}`,
		`{"nodes":[{"const":"p"},{"const":"a"}],"roots":[0,1]}`,
		`{"nodes":[{"const":"p"},{"app":[0,0]},{"app":[0,0]}],"roots":[1,2]}`,
		`{"nodes":[{"const":"p"},{"app":[0,0]},{"app":[1,0]},{"app":[0,1]}],"roots":[2,3]}`,
		`{"nodes":[{"const":"p"},{"app":[0,0]},{"const":"q"}],"roots":[1,2]}`,
		`{"nodes":[{"const":"p","const":"p"}],"roots":[0]}`,
		`{"nodes":[{"const":"p","app":[0,0]}],"roots":[0]}`,
		`{"nodes":[{"const":"p"}],"roots":[0],"roots":[0]}`,
		`{"roots":[1],"nodes":[{"const":"p"},{"app":[0,0]}]}`,
		strings.Replace(valid, "[1]", "[0]", 1),
		strings.Replace(valid, "[0,0]", "[0]", 1),
		strings.Replace(valid, "[0,0]", "[false,0]", 1),
		strings.Replace(valid, "[0,0]", "[0,0,0]", 1),
	} {
		if _, err := VerifyWireJSON([]byte(s)); err == nil {
			t.Fatal(s)
		}
	}
	for _, r := range []string{"false", "1.0", "-1", "-0", "01", "2", "4294967296", "null", `"1"`, ""} {
		if _, err := VerifyWireJSON([]byte(strings.Replace(valid, "[1]", "["+r+"]", 1))); err == nil {
			t.Fatal(r)
		}
	}
	for _, s := range []string{"", "β", "\xff", `\ud800`, `\udfff`, `\u0070`, `\u03B2`} {
		if _, err := VerifyWireJSON([]byte(strings.Replace(valid, `"p"`, `"`+s+`"`, 1))); err == nil {
			t.Fatal(s)
		}
	}
	b := frame([]byte(valid))
	for _, bad := range [][]byte{nil, b[:7], b[:len(b)-1], append(b, 0), frame(make([]byte, maxBytes+1)), frame([]byte(valid + " "))} {
		if _, err := VerifyWireBinary(bad); err == nil {
			t.Fatal("accepted bad frame")
		}
	}
}

func TestCLI(t *testing.T) {
	invoke := func(args, input string, ok bool) string {
		t.Helper()
		var out bytes.Buffer
		err := run(strings.Fields(args), strings.NewReader(input), &out)
		if (err == nil) != ok || !ok && out.Len() != 0 {
			t.Fatalf("%s: %v output %.100s", args, err, out.String())
		}
		return out.String()
	}
	forward := `{"nodes":[{"app":[1,2]},{"const":"p"},{"const":"p"}],"roots":[0]}`
	if invoke("canonicalize -format wire -mode hash -in -", forward, true) != valid {
		t.Fatal("wrong wire")
	}
	summary := invoke("canonicalize", forward, true)
	if !strings.Contains(summary, `"compression_ratio":1.5`) || !strings.Contains(summary, `"wire":`) {
		t.Fatal(summary)
	}
	binary := invoke("canonicalize -format binary", valid, true)
	if binary != string(frame([]byte(valid))) {
		t.Fatal("bad framing")
	}
	for _, s := range []string{invoke("verify", valid, true), invoke("verify -format binary", binary, true)} {
		if s != `{"valid":true,"nodes":2,"roots":1}`+"\n" {
			t.Fatal(s)
		}
	}
	x := `{"kind":"var","name":"x"}`
	y := `{"kind":"var","name":"y"}`
	if s := invoke("equiv", `{"left":{"kind":"lam","binder":"x","body":`+x+`},"right":{"kind":"lam","binder":"y","body":`+y+`}}`, true); !strings.Contains(s, `"equivalent":true`) {
		t.Fatal(s)
	}
	if s := invoke("equiv", `{"terms":[`+x+","+y+"]}", true); !strings.Contains(s, `"equivalent":false`) {
		t.Fatal(s)
	}
	invoke("canonicalize", `{"term":{"kind":"let","binder":"x","info":4294967295,"value":`+x+`,"body":`+x+"}}", true)
	invoke("canonicalize -format wire", `{"term":`+x+"}", false)
	invoke("verify", forward, false)
	invoke("verify -format binary", valid, false)
	invoke("equiv", `{"terms":[`+x+"]}", false)
	for _, args := range []string{"", "unknown", "canonicalize extra", "canonicalize -mode collide", "canonicalize -format bad", "verify -format wire", "verify -foo", "equiv -format json"} {
		invoke(args, valid, false)
	}
	for _, s := range []string{"", strings.Repeat(" ", maxBytes+1), strings.Repeat("[", 257) + "0" + strings.Repeat("]", 257),
		`{"nodes":[{"app":[0,0]}],"roots":[0]}`,
		`{"nodes":[{"app":[1,1]},{"app":[0,0]}],"roots":[0]}`,
		`{"nodes":[{"app":[2,2]}],"roots":[0]}`,
		`{"nodes":[{"const":"p"},{"const":"q"}],"roots":[0]}`,
		`{"nodes":[{"const":"x"}],"roots":[0` + strings.Repeat(",0", maxNodes) + "]}",
		`{"term":{"kind":"const","name":""}}`,
		`{"term":{"kind":"var","name":"\ud800"}}`,
		`{"term":{"kind":"var","Name":"x"}}`,
		`{"term":{"kind":"var","name":"x","extra":0}}`,
		`{"term":{"kind":"lam","binder":"","body":` + x + "}}",
		`{"term":{"kind":"pi","binder":"x","body":` + x + "}}",
		`{"term":{"kind":"lam","binder":"x","info":4294967296,"body":` + x + "}}",
		`{"term":{"kind":"let","binder":"x","body":` + x + "}}",
	} {
		invoke("canonicalize", s, false)
	}
}
