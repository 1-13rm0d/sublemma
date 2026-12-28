package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func encode(t *testing.T, v any) string {
	t.Helper()
	data, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func call(t *testing.T, v any, args ...string) object {
	t.Helper()
	var out bytes.Buffer
	if err := run(args, strings.NewReader(encode(t, v)), &out); err != nil {
		t.Fatal(err)
	}
	result, err := decode(out.Bytes())
	if err != nil {
		t.Fatal(err)
	}
	return result
}

func product(factors ...poly) poly {
	p := poly{integer(1)}
	for _, f := range factors {
		q := make(poly, len(p)+len(f)-1)
		for i := range q {
			q[i] = new(rat)
		}
		for i, a := range p {
			for j, b := range f {
				q[i+j].Add(q[i+j], new(rat).Mul(a, b))
			}
		}
		p = q
	}
	return p
}

func wilkinson() poly {
	p := poly{integer(1)}
	for i := 1; i <= 10; i++ {
		p = product(p, poly{integer(-i), integer(1)})
	}
	return p
}

func TestIsolation(t *testing.T) {
	u, v, w := poly{integer(-1), integer(1)}, poly{integer(2), integer(1)}, poly{integer(-2), integer(0), integer(1)}
	many := product(u, u, u, v, v, v, v, w, w)
	if !slices.Equal(stringsOf(squareFree(many)), stringsOf(product(u, v, w))) {
		t.Fatal("multiplicity reduction")
	}
	for _, tc := range []struct {
		name string
		p    []string
		n    int
	}{
		{"Wilkinson", stringsOf(wilkinson()), 10}, {"repeated", stringsOf(many), 4},
		{"cubic", []string{"-2", "0", "0", "1"}, 1}, {"quintic", []string{"-1", "-1", "0", "0", "0", "1"}, 1},
		{"midpoint", []string{"0", "-1", "0", "1"}, 3}, {"constant", []string{"-5", "0"}, 0},
		{"none", []string{"1", "0", "1"}, 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			result := call(t, object{"mode": "isolate", "poly": tc.p})
			roots := result["roots"].([]any)
			if len(roots) != tc.n {
				t.Fatal(roots)
			}
			f, err := parse(result["p_sf"])
			if err != nil {
				t.Fatal(err)
			}
			s := sturm(f)
			var prev *rat
			for i, r := range roots {
				row := r.(object)
				ab, err := parse(row["interval"])
				if err != nil || len(ab) != 2 {
					t.Fatal(row)
				}
				a, b := ab[0], ab[1]
				if a.Cmp(b) >= 0 || prev != nil && prev.Cmp(a) > 0 || f.sign(a)*f.sign(b) != -1 || s.variations(a)-s.variations(b) != 1 {
					t.Fatal(row)
				}
				prev = b
				if tc.name == "Wilkinson" && (a.Cmp(integer(i+1)) >= 0 || b.Cmp(integer(i+1)) <= 0) {
					t.Fatal(row)
				}
				if tc.name == "midpoint" && i == 1 && row["exact"] != "0" {
					t.Fatal(row)
				}
			}
		})
	}
}

func positive(p []string, a, b string) object {
	return object{"mode": "positivity", "poly": p, "interval": []string{a, b}}
}

var near = []string{"1001/1000", "0", "-2", "0", "1"}

func TestCertificates(t *testing.T) {
	for _, in := range []object{
		positive(stringsOf(wilkinson()), "21/2", "12"), positive(near, "-2", "2"),
		positive([]string{"2/3", "0"}, "0", "1"), positive([]string{"1", "1"}, "0", "2"),
		positive([]string{"1", "-2", "1"}, "2", "3"),
	} {
		cert := call(t, in)
		if cert["certified"] != true || call(t, cert, "--mode", "verify")["verified"] != true {
			t.Fatal(cert)
		}
		call(t, object{"mode": "verify", "certificate": cert})
	}
	cert := call(t, positive(near, "-2", "2"))
	if encode(t, cert["scales"]) != `["1000","250","1/1001"]` {
		t.Fatal(cert)
	}
	if encode(t, cert["scaled_sturm_seq"]) != `[["1001/1000","0","-2","0","1"],["0","-4","0","4"],["-1001","0","1000"],["0","-1"],["1"]]` {
		t.Fatal(cert)
	}
}

func TestFailures(t *testing.T) {
	for _, tc := range []struct{ c, a, b, x string }{
		{"1", "1", "2", "1"}, {"1", "0", "1", "1"}, {"999999/1000000", "0", "2", ""}, {"1", "0", "2", ""}, {"0", "1", "3", "1"},
	} {
		cert := call(t, positive([]string{tc.c, "-2", "1"}, tc.a, tc.b))
		if cert["certified"] != false {
			t.Fatal(cert)
		}
		w := cert["witness"].(object)
		if tc.x != "" {
			if w["x"] != tc.x {
				t.Fatal(w)
			}
		} else {
			ab, err := parse(w["interval"])
			if err != nil {
				t.Fatal(err)
			}
			f, err := parse(cert["p_sf"])
			if err != nil || f.sign(ab[0])*f.sign(ab[1]) != -1 {
				t.Fatal(w)
			}
		}
		delete(cert, "witness")
		cert["certified"] = true
		reject(t, encode(t, cert), "--mode", "verify")
	}
}

func reject(t *testing.T, input string, args ...string) {
	t.Helper()
	var out bytes.Buffer
	if run(args, strings.NewReader(input), &out) == nil || out.Len() != 0 {
		t.Fatalf("accepted %q", input)
	}
}

func TestTamper(t *testing.T) {
	for _, mutate := range []func(object){
		func(c object) { c["scales"].([]any)[0] = "0" },
		func(c object) { c["scales"].([]any)[0] = "-1000" },
		func(c object) { c["scales"].([]any)[0] = "999" },
		func(c object) { c["scales"] = []string{} },
		func(c object) { c["p_sf"] = []string{"1"} },
		func(c object) { c["scaled_sturm_seq"].([]any)[1] = []string{"2"} },
		func(c object) { c["scaled_sturm_seq"].([]any)[4] = []string{"1", "1"} },
		func(c object) { c["sign_counts"].(object)["v_a"] = 1 },
		func(c object) { delete(c["sign_counts"].(object), "p_b_sign") },
		func(c object) { c["sign_counts"].(object)["other"] = 0 },
		func(c object) { c["interval"] = []string{"2", "2"} },
		func(c object) { c["poly"] = []string{"0"} },
	} {
		c := call(t, positive(near, "-2", "2"))
		mutate(c)
		reject(t, encode(t, c), "--mode", "verify")
	}
}

func TestMalformed(t *testing.T) {
	for _, s := range []string{"1/0", " 1", "1 ", "1.0", "1e3", "-", "1/-2", "01", "0"} {
		reject(t, encode(t, positive([]string{s}, "0", "1")))
	}
	for _, s := range []string{`{}`, `null`, `{"poly":["1"],"poly":["2"]}`, `{"poly":["1"],"extra":0}`, `{"poly":[null]}`, `{"poly":null}`, `{"poly":[1]}`, `{"poly":["1"]}{}`, `{"poly":["1"]`, `{"poly":["` + "\xff" + `"]}`} {
		reject(t, s, "--mode", "isolate")
	}
	for _, b := range []string{"0", "-1"} {
		reject(t, encode(t, positive([]string{"1"}, "0", b)))
	}
}

func TestFiles(t *testing.T) {
	dir := t.TempDir()
	src, dst := filepath.Join(dir, "input"), filepath.Join(dir, "output")
	data := encode(t, positive(near, "-2", "2"))
	if err := os.WriteFile(src, []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"--spec", src, "--out", dst}, nil, io.Discard); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"--spec", dst, "--mode", "verify"}, nil, io.Discard); err != nil {
		t.Fatal(err)
	}
	sym, hard := src+".sym", src+".hard"
	if err := os.Symlink(src, sym); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(src, hard); err != nil {
		t.Fatal(err)
	}
	reject(t, "", "--spec", sym)
	linkDir := filepath.Join(dir, "link")
	if err := os.Symlink(dir, linkDir); err != nil {
		t.Fatal(err)
	}
	reject(t, "", "--spec", filepath.Join(linkDir, "input"))
	reject(t, "", "--spec", src, "--out", filepath.Join(linkDir, "new"))
	for _, path := range []string{src, dst, sym, hard} {
		reject(t, "", "--spec", src, "--out", path)
	}
	if got, err := os.ReadFile(src); err != nil || string(got) != data {
		t.Fatal("input changed")
	}
}
