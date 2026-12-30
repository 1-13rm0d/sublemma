package main

import (
	"bytes"
	"encoding/json"
	"io"
	"math/rand"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func con(n string, args ...*term) *term {
	return &term{Const: n, Args: ptr(append([]*term{}, args...))}
}
func bv(i int) *term                { return &term{Bvar: &i, Args: &[]*term{}} }
func flex(n string, x ...int) *term { return &term{Meta: n, Spine: ptr(append([]int{}, x...))} }
func lam(a *term) *term             { return &term{Body: a} }
func problem(a, b *term, d int) spec {
	for range d {
		a, b = lam(a), lam(b)
	}
	return spec{Equations: []equation{{a, b}}}
}
func encode(t *testing.T, x any) []byte {
	t.Helper()
	b, e := json.Marshal(x)
	if e != nil {
		t.Fatal(e)
	}
	return b
}
func certified(t *testing.T, s spec, code string) certificate {
	t.Helper()
	c, e := solve(s)
	if e != nil {
		t.Fatal(e)
	}
	if e = check(c); e != nil {
		t.Fatal(e)
	}
	if code == "" && c.Status != yes || code != "" && (c.Ref == nil || c.Ref.Code != code) {
		t.Fatalf("expected %q, got %s", code, encode(t, c))
	}
	if e = run([]string{"-mode", "verify"}, bytes.NewReader(encode(t, c)), io.Discard); e != nil {
		t.Fatal(e)
	}
	return c
}
func TestFrontier(t *testing.T) {
	x, y, z := bv(2), bv(1), bv(0)
	h := func(js ...int) *term { return flex("_H1", js...) }
	for _, tc := range []struct {
		a, b, want *term
		d          int
	}{
		{flex("F", 0, 1), con("f", y, z), con("f", y, z), 2},
		{flex("F", 1), con("g", flex("G", 1, 0)), con("g", h(1)), 2},
		{flex("F", 2, 1, 0), flex("F", 0, 1, 2), h(1), 3},
		{flex("F", 2, 1), flex("G", 1, 0), h(1), 3},
		{flex("F", 2, 1, 0), flex("G", 0, 2, 1), h(2, 1, 0), 3},
		{con("h", flex("F", 0), con("c0")), con("h", con("g", z, flex("G", 0)), con("c0")), con("h", con("g", z, flex("G", 0)), con("c0")), 1},
		{con("h", lam(con("k", z, x, flex("G", 0, 2, 1)))), flex("F", 1), con("h", lam(con("k", z, x, h(0, 2)))), 2},
		{flex("F", 0), con("g", flex("G", 0, 1), flex("G", 1, 0)), con("g", flex("_H2"), flex("_H2")), 2},
	} {
		c := certified(t, problem(tc.a, tc.b, tc.d), "")
		got := applyMetaSubst(tc.a, *c.Sub, &budget{})
		if !reflect.DeepEqual(got, tc.want) {
			t.Fatalf("got %s want %s", encode(t, got), encode(t, tc.want))
		}
	}
}
func TestDependencies(t *testing.T) {
	tele := telescope{[]param{{"n", []string{}}, {"v", []string{"n"}}, {"i", []string{"n"}}}, []string{"n"}}
	f := flex("F", 2, 1, 0)
	for _, tc := range []struct {
		r       *term
		blocked string
	}{
		{flex("G", 2, 1), ""}, {flex("G", 1), "v"}, {flex("G"), "target"},
		{flex("F", 0, 1, 2), "v"},
	} {
		s := problem(f, tc.r, 3)
		s.Tel = &map[string]telescope{"F": tele}
		if tc.blocked == "" {
			certified(t, s, "")
			continue
		}
		w := certified(t, s, "DEP_PRUNE_BLOCKED").Ref
		if w.Blocked != tc.blocked || !reflect.DeepEqual(w.Missing, []string{"n"}) {
			t.Fatal(w)
		}
	}
	s := problem(flex("G", 1, 2), f, 3)
	s.Tel = &map[string]telescope{"F": tele}
	s.Equations = append(s.Equations, problem(flex("X", 1), con("g", flex("G", 1, 2)), 3).Equations...)
	if certified(t, s, "DEP_PRUNE_BLOCKED").Ref.Blocked != "v" {
		t.Fatal("lost projected telescope")
	}
	tele.Params[0].Deps = []string{"v"}
	if _, e := solve(s); e == nil {
		t.Fatal("forward dependency")
	}
}
func TestFailures(t *testing.T) {
	a, b := con("a"), con("b")
	f := flex("F", 0)
	for _, tc := range []struct {
		a, b       *term
		code, path string
	}{
		{f, con("g", f), "OCCURS_CHECK", "/body/rhs/args/0"},
		{lam(flex("F", 1)), lam(bv(0)), "SCOPE_ESCAPE", "/body/body/rhs"},
		{con("f", bv(0)), con("g", bv(0)), "HEAD_CLASH", "/body"},
		{con("f", a), con("f", a, b), "HEAD_CLASH", "/body"},
		{a, b, "HEAD_CLASH", "/body"},
		{lam(a), f, "TYPE_SHAPE_MISMATCH", "/body"},
		{a, lam(a), "TYPE_SHAPE_MISMATCH", "/body"},
		{con("f", lam(bv(1))), flex("F"), "SCOPE_ESCAPE", "/body/lhs/args/0/body"},
	} {
		w := certified(t, problem(tc.a, tc.b, 1), tc.code).Ref
		if w.Path != tc.path {
			t.Fatal(w)
		}
	}
	np := problem(flex("F", 0, 0), con("f", bv(0), con("c")), 1)
	certified(t, np, "NON_PATTERN")
	for i := range 2 {
		s := subst{"F": {2, con("f", bv(i), con("c"))}}
		if !reflect.DeepEqual(applyMetaSubst(np.Equations[0].L, s, &budget{}), np.Equations[0].R) {
			t.Fatal(i)
		}
	}
}
func TestFirstOrder(t *testing.T) {
	x, y := flex("X"), flex("Y")
	s := spec{Equations: []equation{{x, con("f", y)}, {y, con("g", x)}}}
	if certified(t, s, "OCCURS_CHECK").Ref.Index != 1 {
		t.Fatal("wrong equation")
	}
	s.Equations[1].R = con("a")
	c := certified(t, s, "")
	if !reflect.DeepEqual((*c.Sub)["X"].Body, con("f", con("a"))) {
		t.Fatal("not normalized")
	}
	a := con("a")
	for range 100 {
		a = con("f", a)
	}
	certified(t, problem(a, x, 0), "")
	certified(t, problem(a, a, 0), "")
}
func TestPermutationFactoring(t *testing.T) {
	rng := rand.New(rand.NewSource(16))
	for range 80 {
		k := 1 + rng.Intn(8)
		x, y := rng.Perm(k), rng.Perm(k)
		f, g := flex("_H1", x...), flex("G", y...)
		c := certified(t, problem(f, g, k), "")
		for _, u := range []*term{f, g} {
			v := applyMetaSubst(u, *c.Sub, &budget{})
			if !reflect.DeepEqual(v, applyMetaSubst(v, *c.Sub, &budget{})) {
				t.Fatal("not idempotent")
			}
			args, want := []*term{}, []*term{}
			for i, j := range x {
				args = append(args, bv(k-1-i))
				want = append(want, bv(j))
			}
			factor := subst{"_H2": {k, con("p", args...)}}
			if !reflect.DeepEqual(applyMetaSubst(v, factor, &budget{}), con("p", want...)) {
				t.Fatal("permutation lost")
			}
		}
	}
}
func TestTampering(t *testing.T) {
	reject := func(c certificate) {
		t.Helper()
		if run([]string{"-mode", "verify"}, bytes.NewReader(encode(t, c)), io.Discard) == nil {
			t.Fatalf("accepted %s", encode(t, c))
		}
	}
	s := problem(flex("X"), flex("Y"), 0)
	for _, body := range []*term{con("a"), flex("Y"), flex("X")} {
		c := certified(t, s, "")
		(*c.Sub)["X"] = binding{0, body}
		reject(c)
		(*c.Sub)["Y"] = binding{0, body}
		reject(c)
	}
	c := certified(t, s, "")
	c.Trace[0].Rule = "identity"
	reject(c)
	c = certified(t, s, "")
	c.Ref = &witness{Code: "HEAD_CLASH"}
	reject(c)
	c.Status = no
	reject(c)
	for _, code := range []string{"HEAD_CLASH", "SCOPE_ESCAPE", "OCCURS_CHECK", "DEP_PRUNE_BLOCKED", "NON_PATTERN", "TYPE_SHAPE_MISMATCH"} {
		c = certified(t, s, "")
		c.Status = no
		c.Sub = nil
		c.Ref = &witness{Code: code}
		reject(c)
	}
	c = certified(t, problem(flex("X"), con("f", flex("X")), 1), "OCCURS_CHECK")
	c.Ref.Path = "/lhs"
	reject(c)
	c = certified(t, problem(flex("F", 0, 0), bv(0), 1), "NON_PATTERN")
	c.Ref.Duplicate = ptr(1)
	reject(c)
	c = certified(t, problem(flex("X"), con("a"), 0), "")
	c.Trace[0].Bind["X"] = binding{0, con("b")}
	reject(c)
}
func TestCLI(t *testing.T) {
	s := encode(t, problem(flex("F", 0), con("g", bv(0)), 1))
	path := filepath.Join(t.TempDir(), "spec.json")
	for i := range 20 {
		data := s
		for _, mode := range []string{"solve", "verify"} {
			args := []string{"-mode", mode}
			if i%2 != 0 {
				if e := os.WriteFile(path, data, 0600); e != nil {
					t.Fatal(e)
				}
				args = append(args, "-spec", path)
				data = nil
			}
			var out bytes.Buffer
			if e := run(args, bytes.NewReader(data), &out); e != nil {
				t.Fatal(e)
			}
			data = out.Bytes()
		}
		if string(data) != "{\"status\":\"verified\"}\n" {
			t.Fatal(string(data))
		}
	}
}
func TestMalformed(t *testing.T) {
	for _, x := range []string{`{"equations":[]}`, `{"equations":[null]}`, `{"equations":[],"equations":[]}`, `{"unknown":0}`, `{}{}`, strings.Repeat("[", 330) + strings.Repeat("]", 330), strings.Repeat(" ", (16<<20)+1)} {
		if run(nil, strings.NewReader(x), io.Discard) == nil {
			t.Fatal("accepted bad JSON")
		}
	}
	for _, a := range []*term{bv(-1), bv(1), flex("F", -1), flex("F", 0, 0), {Const: "f"}, {Body: bv(0), Meta: "X"}} {
		if run(nil, bytes.NewReader(encode(t, problem(a, flex("F", 0), 1))), io.Discard) == nil {
			t.Fatal(a)
		}
	}
}

func TestStrictCertificates(t *testing.T) {
	c := certified(t, problem(con("a"), con("a"), 0), "")
	good := string(encode(t, c))
	for _, bad := range []string{
		strings.Replace(good, `"status"`, `"Status"`, 1),
		strings.Replace(good, `"status"`, `"status":"UNIFIABLE","status"`, 1),
		strings.Replace(good, `"trace"`, `"extra":0,"trace"`, 1),
		strings.Replace(good, `"args":[]`, `"args":null`, 1),
		strings.Replace(good, `"args":[]`, `"args":[null]`, 1),
		strings.Replace(good, `"args":[]`, `"args":[],"meta":""`, 1),
		good + "{}",
	} {
		if run([]string{"-mode", "verify"}, strings.NewReader(bad), io.Discard) == nil {
			t.Fatal(bad)
		}
	}
}
func TestLimits(t *testing.T) {
	a := con("a")
	deep := a
	for range maxDepth {
		deep = lam(deep)
	}
	wide := make([]*term, maxNodes)
	for i := range wide {
		wide[i] = a
	}
	for _, s := range []spec{
		problem(deep, a, 0), problem(con("wide", wide...), a, 0),
		problem(flex("F", make([]int, maxArity+1)...), a, 1),
		{Context: ptr(maxContext + 1), Equations: []equation{{a, a}}},
		{Equations: make([]equation, 1025)},
	} {
		if _, err := solve(s); err == nil {
			t.Fatal("accepted oversized problem")
		}
	}
}

func TestRefutationPrefix(t *testing.T) {
	s := spec{Equations: []equation{
		{flex("X"), con("a")},
		{flex("X"), con("b")},
	}}
	c := certified(t, s, "HEAD_CLASH")
	c.Trace[0].Bind["X"] = binding{0, con("c")}
	c.Ref.LH = "const:c"
	if check(c) == nil {
		t.Fatal("accepted clash reached by invalid inversion")
	}
	c = certified(t, s, "HEAD_CLASH")
	c.Ref.LA = ptr(1)
	if check(c) == nil {
		t.Fatal("accepted false arity")
	}
	c = certified(t, s, "HEAD_CLASH")
	c.Trace = nil
	if check(c) == nil {
		t.Fatal("accepted missing prefix")
	}
}

func TestMetaCase(t *testing.T) {
	for _, input := range []string{
		`{"equations":[{"lhs":{"meta":"F","spine":[]},"rhs":{"meta":"f","spine":[]}}]}`,
		string(encode(t, problem(flex("S"), flex("ſ"), 0))),
	} {
		var out bytes.Buffer
		if err := run(nil, strings.NewReader(input), &out); err == nil || !strings.Contains(err.Error(), "case-colliding metavariable") || out.Len() != 0 {
			t.Errorf("%s: %v, %s", input, err, out.String())
		}
	}
	for name, want := range map[string]string{"_h1": "_H2", "_H1": "_H2", "F": "_H1"} {
		var out bytes.Buffer
		if err := run(nil, bytes.NewReader(encode(t, problem(flex(name), flex("G"), 0))), &out); err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(out.String(), `"meta":"`+want+`"`) {
			t.Errorf("%s: expected %s in %s", name, want, out.String())
		}
		if err := run([]string{"-mode", "verify"}, &out, io.Discard); err != nil {
			t.Error(err)
		}
	}
}
