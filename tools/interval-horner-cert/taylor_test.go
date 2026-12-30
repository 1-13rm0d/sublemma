package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"strings"
	"testing"
)

func ptr[T any](v T) *T { return &v }

func specJSON(t *testing.T, s Spec) string {
	t.Helper()
	data, e := json.Marshal(s)
	if e != nil {
		t.Fatal(e)
	}
	return string(data)
}

func roundSpec(t *testing.T, s Spec) Spec {
	t.Helper()
	v, e := decodeSpec(strings.NewReader(specJSON(t, s)))
	if e != nil {
		t.Fatal(e)
	}
	return v
}

func certified(t *testing.T, s Spec) CertResult {
	t.Helper()
	res, e := verifyExact(roundSpec(t, s))
	if e != nil || !res.OK {
		t.Fatalf("rejected %v %s", e, res.Reason)
	}
	return res
}

func rejected(t *testing.T, s Spec, reason string) {
	t.Helper()
	res, e := verifyExact(s)
	if res.OK || !strings.Contains(fmt.Sprint(e, res.Reason), reason) {
		t.Fatalf("expected rejection %q got ok=%v err=%v reason=%s", reason, res.OK, e, res.Reason)
	}
}

func variable(k string) TaylorNode { return TaylorNode{Op: "var", Name: &k} }

func literal(v string) TaylorNode { return TaylorNode{Op: "const", Value: &v} }

func op(k string, args ...int) TaylorNode { return TaylorNode{Op: k, Args: args} }

func square(i int) TaylorNode { return TaylorNode{Op: "pow", Args: []int{i}, Exp: ptr(2)} }

func dag(nodes ...TaylorNode) Spec {
	return Spec{Mode: modeTaylor, TaylorDomain: map[string][]string{"x": {"0", "1"}}, TaylorDAG: nodes}
}

func expSpec() Spec {
	s := dag(variable("x"), op("exp", 0), literal("1"), op("sub", 1, 2), op("sub", 3, 0), literal("1/100"), op("add", 4, 5))
	s.TaylorDomain["x"][0] = "-1"
	return s
}

func polynomial() Spec {
	s := dag()
	s.TaylorOrder = ptr(1)
	s.TaylorPolyCoeffs = []string{"109/900", "-2/3", "1"}
	return s
}

func TestTaylorWitnesses(t *testing.T) {
	x := variable("x")
	for _, s := range []Spec{expSpec(), dag(x, literal("1"), op("add", 0, 1), op("log", 2), op("sin", 0), op("add", 3, 4), literal("1/2"), op("add", 5, 6)), dag(x, literal("1/3"), op("sub", 0, 1), square(2), literal("1/100"), op("add", 3, 4)), polynomial()} {
		r := certified(t, s)
		s.TaylorCertificate = r.TaylorCertificate
		if certified(t, s).TotalLeaves != r.TotalLeaves {
			t.Fatal("replay changed leaves")
		}
	}
}

func TestTaylorReplayNegatives(t *testing.T) {
	s := polynomial()
	s.TaylorCertificate = certified(t, s).TaylorCertificate
	if s.TaylorCertificate.Left == nil {
		t.Fatal("expected bisection")
	}
	for _, change := range []func(*TaylorCertNode){
		func(n *TaylorCertNode) { n.Mid = ptr("1/3") },
		func(n *TaylorCertNode) { n.Right = nil },
		func(n *TaylorCertNode) { n.Axis = ptr("y") },
		func(n *TaylorCertNode) { n.Box = map[string][]string{} },
		func(n *TaylorCertNode) { n.Left = n.Right },
	} {
		v := roundSpec(t, s)
		change(v.TaylorCertificate)
		rejected(t, v, "")
	}
	for _, change := range []func(*TaylorCertNode){
		func(n *TaylorCertNode) { delete(n.Box, "x") },
		func(n *TaylorCertNode) { n.Box["z"] = []string{"0", "1"} },
		func(n *TaylorCertNode) { n.Box["x"][1] = "1" },
		func(n *TaylorCertNode) { n.Box["x"][1] = "0" },
		func(n *TaylorCertNode) { n.Enclosure[0] = "123" },
		func(n *TaylorCertNode) { n.Mid = ptr("0") },
	} {
		v := roundSpec(t, s)
		leaf := v.TaylorCertificate
		for leaf.Left != nil {
			leaf = leaf.Left
		}
		change(leaf)
		rejected(t, v, "")
	}
	v := dag(literal("0"))
	v.Relation = ">="
	v.TaylorCertificate = certified(t, v).TaylorCertificate
	v.Relation = ">"
	rejected(t, v, "positivity")
}

func TestRationalDAG(t *testing.T) {
	s := dag(variable("x"), literal("1"), op("add", 0, 1), variable("y"), literal("2"), op("add", 3, 4), op("div", 2, 5), variable("z"), op("sub", 7, 1), op("mul", 6, 8))
	s.TaylorDomain["y"] = []string{"-1", "0"}
	s.TaylorDomain["z"] = []string{"-1", "4"}
	p, b := prepareTaylor(s)
	v, c := p.eval(b)
	if fmt.Sprint(v.strings()) != "[-4 6]" || c.ops != 14 || c.cmps != 14 || c.ops > 8*len(p.dag) || c.cmps > 8*len(p.dag) {
		t.Fatal(v, c)
	}
	p, b = prepareTaylor(dag(variable("x"), op("sub", 0, 0)))
	v, _ = p.eval(b)
	if fmt.Sprint(v.strings()) != "[-1 1]" {
		t.Fatal(v)
	}
}

func TestTaylorIntervals(t *testing.T) {
	p, b := prepareTaylor(polynomial())
	r, _ := p.eval(b)
	if fmt.Sprint(r.strings()) != "[-29/225 409/900]" {
		t.Fatal(r.strings())
	}
	for a := -4; a <= 4; a++ {
		for h := a; h <= 4; h++ {
			x := interval{integer(a), integer(h)}
			for n := 0; n <= 6; n++ {
				y := x.pow(n)
				for j := a; j <= h; j++ {
					v := power(integer(j), n)
					if v.Cmp(y.Lo) < 0 || v.Cmp(y.Hi) > 0 {
						t.Fatal(x, n, v, y)
					}
				}
			}
		}
	}
}

func TestTaylorReject(t *testing.T) {
	x := variable("x")
	rejected(t, dag(literal("1"), x, literal("1/2"), op("sub", 1, 2), op("div", 0, 3)), "DIV_CONTAINS_ZERO")
	rejected(t, dag(x, op("log", 0)), "LOG_DOMAIN")
	rejected(t, dag(x, literal("1/2"), op("sub", 0, 1), square(2), literal("1/10000"), op("sub", 3, 4)), "NONPOSITIVE_BOX")
	rejected(t, Spec{Mode: modeTaylor, TaylorDomain: map[string][]string{}, TaylorDAG: []TaylorNode{literal("1")}}, "invalid Taylor domain")
	for _, s := range []Spec{dag(x, op("neg", 1)), dag(x, op("add", 0, -1)), dag(x, op("add", 0)), dag(variable("y")), dag(literal("65"), op("exp", 0)), dag(literal("999999999999999999999999"), op("exp", 0)), dag(literal(strings.Repeat("9", 1300))), dag(literal(strings.Repeat("9", 700)), square(0)), dag(x, TaylorNode{Op: "pow", Args: []int{0}, Exp: ptr(math.MaxInt)}), dag(make([]TaylorNode, 257)...)} {
		rejected(t, s, "")
	}
	for _, change := range []func(*Spec){
		func(s *Spec) { s.MaxDepth = 25 }, func(s *Spec) { s.MaxBoxes = ptr(4097) }, func(s *Spec) { s.MaxBoxes = ptr(1) }, func(s *Spec) { s.TaylorOrder = ptr(33) }, func(s *Spec) { s.TaylorCenterOrder = ptr(-1) }, func(s *Spec) { s.TaylorDomain["x"] = []string{"0", "1", "2"} }, func(s *Spec) {
			for i := 0; i < 17; i++ {
				s.TaylorDomain[fmt.Sprint(i)] = []string{"0", "1"}
			}
		},
	} {
		s := expSpec()
		change(&s)
		rejected(t, s, "")
	}
}

func TestExactCLI(t *testing.T) {
	for _, s := range []Spec{polynomial(), quadratic()} {
		for _, format := range []string{"json", "text"} {
			var out, err bytes.Buffer
			if code := run([]string{"-spec", "-", "-format", format}, strings.NewReader(specJSON(t, s)), &out, &err); code != 0 || out.Len() == 0 {
				t.Fatal(code, err.String())
			}
			if code := run([]string{"-spec", "-", "-emit", "unused"}, strings.NewReader(specJSON(t, s)), &out, &err); code != 2 {
				t.Fatal(code)
			}
		}
	}
	for _, raw := range []string{`{"mode":"polya_bernstein","polya_terms":[null]}`, `{"mode":"taylor_positivity","taylor_domain":{"x":null}}`, `{"taylor_dag":[{"unknown":1}]}`, `{"polya_degree":99999999999999999999}`} {
		if _, e := decodeSpec(strings.NewReader(raw)); e == nil {
			t.Fatal(raw)
		}
	}
}

func TestTaylorOrderAndDepthZero(t *testing.T) {
	raw := `{"mode":"taylor_positivity","max_depth":0,"taylor_domain":{"x":["0","1"]},"taylor_poly_coeffs":["109/900","-2/3","1"]}`
	s, e := decodeSpec(strings.NewReader(raw))
	if e != nil {
		t.Fatal(e)
	}
	rejected(t, s, "MAX_DEPTH")
	for _, tc := range []struct {
		node  string
		value string
		want  string
	}{
		{"exp", "0", "[1 1]"}, {"exp", "1", "[-2 4]"}, {"exp", "-1", "[0 2]"},
		{"sin", "0", "[0 0]"}, {"sin", "1", "[5/6 1]"}, {"log", "1", "[0 0]"},
		{"log", "3", "[8/9 10/9]"},
	} {
		s := dag(literal(tc.value), op(tc.node, 0))
		s.TaylorOrder = ptr(0)
		p, b := prepareTaylor(s)
		x, _ := p.eval(b)
		if fmt.Sprint(x.strings()) != tc.want {
			t.Fatal(tc, x.strings())
		}
	}
}

func TestPolynomialRemainderEnclosesSamples(t *testing.T) {
	s := polynomial()
	s.TaylorPolyCoeffs = []string{"-3", "5", "-2", "1/4", "-1/7"}
	s.TaylorDomain["x"] = []string{"-2", "1"}
	for n := 0; n <= 5; n++ {
		s.TaylorOrder = &n
		p, b := prepareTaylor(s)
		v, _ := p.eval(b)
		for i := -16; i <= 8; i++ {
			x := quotient(integer(i), integer(8))
			y := integer(0)
			for j, c := range p.poly {
				y = plus(y, times(c, power(x, j)))
			}
			if y.Cmp(v.Lo) < 0 || y.Cmp(v.Hi) > 0 {
				t.Fatal(n, x, y, v)
			}
		}
	}
}

func TestTaylorMultiAxisCoverage(t *testing.T) {
	// Both dependencies must shrink. The tie on the root goes to x.
	s := dag(variable("x"), variable("y"), op("sub", 0, 0), op("sub", 1, 1), op("add", 2, 3), literal("5/4"), op("add", 4, 5))
	s.TaylorDomain["y"] = []string{"0", "1"}
	r := certified(t, s)
	if r.TotalLeaves != 4 || *r.TaylorCertificate.Axis != "x" || *r.TaylorCertificate.Left.Axis != "y" {
		t.Fatal(r)
	}
	s.TaylorCertificate = r.TaylorCertificate
	certified(t, s)
	s.MaxBoxes = ptr(6)
	rejected(t, s, "tree size")
}
