package main

import (
	"bytes"
	"encoding/json"
	"io"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

func linear(kind string, b int, a ...int) constraint {
	c := constraint{Kind: kind, RHS: strconv.Itoa(b)}
	for _, v := range a {
		c.Coeffs = append(c.Coeffs, strconv.Itoa(v))
	}
	return c
}
func modular(kind string, m, b int, a ...int) constraint {
	c := linear(kind, b, a...)
	c.Modulus, c.Offset, c.RHS = strconv.Itoa(m), c.RHS, ""
	return c
}
func encoded(t *testing.T, v any) []byte {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return b
}
func replay(t *testing.T, s spec, status string) certificate {
	t.Helper()
	var out, verified bytes.Buffer
	data := encoded(t, s)
	if err := run([]string{"-mode", "solve", "-spec", "-"}, bytes.NewReader(data), &out); err != nil {
		t.Fatalf("%s: %v", data, err)
	}
	var c certificate
	if err := json.Unmarshal(out.Bytes(), &c); err != nil || c.Status != status || !bytes.Equal(encoded(t, c), bytes.TrimSpace(out.Bytes())) {
		t.Fatalf("expected %s, got %s (%v)", status, &out, err)
	}
	if err := run([]string{"-mode", "verify"}, &out, &verified); err != nil || verified.String() != "{\"status\":\"verified\"}\n" {
		t.Fatalf("verify: %v %s", err, &verified)
	}
	return c
}
func reject(t *testing.T, c certificate) {
	t.Helper()
	if run([]string{"-mode", "verify"}, bytes.NewReader(encoded(t, c)), io.Discard) == nil {
		t.Fatalf("accepted %s", encoded(t, c))
	}
}
func TestBounds(t *testing.T) {
	for _, tc := range []struct {
		s    spec
		d, b int64
	}{
		{spec{1, []constraint{}}, 1, 3},
		{spec{1, []constraint{linear("le", 5, 2), linear("le", -1, -1)}}, 50, 250},
		{spec{2, []constraint{linear("le", 1, 1, 0), linear("le", 0, 0, 1), linear("le", 0, 1, 1)}}, 5, 40},
	} {
		s, err := compile(tc.s)
		if err != nil {
			t.Fatal(err)
		}
		d, b, err := s.bounds()
		if err != nil || d.Cmp(big.NewInt(tc.d)) != 0 || b.Cmp(big.NewInt(tc.b)) != 0 {
			t.Fatal(d, b, err)
		}
	}
	s := system{n: 1, rows: make([]row, maxConstraints)}
	for i := range s.rows {
		s.rows[i] = row{unit(1, 0), new(big.Int).Lsh(one, 255)}
	}
	if _, _, err := s.bounds(); err == nil {
		t.Fatal("unbounded radicand")
	}
}

func TestModels(t *testing.T) {
	replay(t, spec{1, []constraint{}}, "SAT")
	c := replay(t, spec{2, []constraint{
		linear("le", -1, 1, 0), linear("eq", -3, 1, 1), linear("ne", 0, 0, 1),
		modular("divides", 3, 1, 1, 0), modular("not_divides", 4, 0, 0, 1),
	}}, "SAT")
	if !strings.HasPrefix(c.Model[0], "-") {
		t.Fatal(c)
	}
	large := linear("eq", 0, 1)
	large.RHS = "123456789012345678901234567890"
	if replay(t, spec{1, []constraint{large}}, "SAT").Model[0] != large.RHS {
		t.Fatal("precision loss")
	}
	for _, a := range []constraint{linear("le", -1, 1), linear("eq", 2, 1), linear("ne", 0, 1), modular("divides", 3, 1, 1), modular("not_divides", 3, 0, 1)} {
		c := replay(t, spec{1, []constraint{a}}, "SAT")
		c.Model = []string{"0"}
		reject(t, c)
		c.Model = nil
		reject(t, c)
		c.Model = []string{"1", "1"}
		reject(t, c)
		c.Model = []string{"1"}
		c.Refutation = &node{Kind: "gcd"}
		reject(t, c)
	}
}

func TestGCD(t *testing.T) {
	for _, a := range []constraint{linear("eq", 1, 2), linear("eq", 1, 0), linear("eq", 1, 2, -2), modular("divides", 4, 1, 2)} {
		c := replay(t, spec{len(a.Coeffs), []constraint{a}}, "UNSAT")
		if c.Refutation.Kind != "gcd" {
			t.Fatal(c)
		}
		c.Refutation.Rows[0] = -1
		reject(t, c)
	}
	c := replay(t, spec{1, []constraint{modular("divides", 2, 0, 1), modular("divides", 2, 1, 1)}}, "UNSAT")
	c.Refutation.Weights = []string{"0", "0"}
	reject(t, c)
	reject(t, certificate{Spec: spec{1, []constraint{linear("eq", 2, 2)}}, Status: "UNSAT", Refutation: &node{Kind: "gcd", Rows: []int{0, 1}}})
}
func leaf(k ...string) *node { return &node{Kind: "farkas", Multipliers: k} }
func TestFractional(t *testing.T) {
	// 2x = 1 has a second refutation independent of the GCD shortcut.
	p := &node{Kind: "split", Coeffs: []string{"1"}, Bound: "0", Left: leaf("0", "1/2", "1"), Right: leaf("1/2", "0", "1")}
	c := certificate{Spec: spec{1, []constraint{linear("eq", 1, 2)}}, Status: "UNSAT", Refutation: p}
	if err := check(c); err != nil {
		t.Fatal(err)
	}
	p.Right = nil
	reject(t, c)
	// A proof using x >= 2 would exclude the actual solution x=1.
	c.Spec.Constraints[0] = linear("eq", 1, 1)
	p.Left, p.Right = leaf("0", "1", "1"), leaf("1", "0", "1")
	reject(t, c)
	// Diamond centered at (1/2,1/2), with no lattice points.
	c = replay(t, spec{2, []constraint{linear("le", -2, -2, -2), linear("le", 3, 2, 2), linear("le", 1, 2, -2), linear("le", 1, -2, 2)}}, "UNSAT")
	if c.Refutation.Kind != "box" || c.Refutation.Child.Kind != "split" || c.Refutation.Child.Left.Kind != "farkas" {
		t.Fatal("expected boxed split")
	}
	c.Refutation.Bound = "1"
	reject(t, c)
}
func TestCases(t *testing.T) {
	c := replay(t, spec{1, []constraint{linear("ne", 0, 1), linear("eq", 0, 1)}}, "UNSAT")
	if c.Refutation.Kind != "diseq_split" {
		t.Fatal(c)
	}
	c.Refutation = &node{Kind: "box", Bound: "100", Child: c.Refutation}
	if err := check(c); err == nil || !strings.Contains(err.Error(), "before case") {
		t.Fatal(err)
	}
	c = replay(t, spec{1, []constraint{modular("not_divides", 3, 0, 1), linear("eq", 0, 1)}}, "UNSAT")
	if len(c.Refutation.Children) != 2 {
		t.Fatal(c)
	}
	c.Refutation.Children = c.Refutation.Children[:1]
	reject(t, c)
	c = replay(t, spec{1, []constraint{modular("not_divides", 1, 0, 1)}}, "UNSAT")
	c.Refutation.Children = nil
	reject(t, c)
}
func TestFarkas(t *testing.T) {
	c := replay(t, spec{1, []constraint{linear("le", -1, 1), linear("le", 0, -1)}}, "UNSAT")
	for _, k := range [][]string{{"-1", "-1"}, {"1", "2"}, {"0", "0"}, {"1"}, {"2/2", "1"}, {"1/0", "1"}, {"1e1", "10"}} {
		c.Refutation = leaf(k...)
		reject(t, c)
	}
	c.Refutation = leaf("1", "1")
	c.Refutation.Bound = "3"
	reject(t, c)
	c.Refutation = nil
	reject(t, c)
	c.Model = []string{"1"}
	c.Refutation = leaf("1", "1")
	reject(t, c)
}

func TestThreeSAT(t *testing.T) {
	// Each sign pattern forbids exactly one Boolean assignment.
	s := spec{NumVars: 3}
	for i := range 3 {
		a := []int{0, 0, 0}
		a[i] = 1
		s.Constraints = append(s.Constraints, linear("le", 1, a...))
		a[i] = -1
		s.Constraints = append(s.Constraints, linear("le", 0, a...))
	}
	for mask := range 8 {
		a := []int{-1, -1, -1}
		b := -1
		for i := range a {
			if mask&(1<<i) != 0 {
				a[i] = 1
				b++
			}
		}
		s.Constraints = append(s.Constraints, linear("le", b, a...))
		if mask == 6 {
			replay(t, s, "SAT")
		}
	}
	replay(t, s, "UNSAT")
}

func TestEnumeration(t *testing.T) {
	rng := rand.New(rand.NewSource(31))
	for range 150 {
		s := spec{2, []constraint{linear("le", 2, 1, 0), linear("le", 2, -1, 0), linear("le", 2, 0, 1), linear("le", 2, 0, -1)}}
		var oracle []func(int, int) bool
		for range 3 {
			a, b, c, m := rng.Intn(7)-3, rng.Intn(7)-3, rng.Intn(7)-3, rng.Intn(4)+1
			k := rng.Intn(5)
			kind := []string{"le", "eq", "ne", "divides", "not_divides"}[k]
			r := linear(kind, c, a, b)
			if k >= 3 {
				r = modular(kind, m, c, a, b)
			}
			s.Constraints = append(s.Constraints, r)
			oracle = append(oracle, func(x, y int) bool {
				v := a*x + b*y
				return []bool{v <= c, v == c, v != c, (v+c)%m == 0, (v+c)%m != 0}[k]
			})
		}
		status := "UNSAT"
		for x := -2; x <= 2; x++ {
			for y := -2; y <= 2; y++ {
				if oracle[0](x, y) && oracle[1](x, y) && oracle[2](x, y) {
					status = "SAT"
				}
			}
		}
		replay(t, s, status)
	}
}

func TestCLI(t *testing.T) {
	for _, arg := range []string{"-h", "--help"} {
		if err := run([]string{arg}, nil, io.Discard); err != nil {
			t.Fatal(err)
		}
	}
	for _, args := range [][]string{{"-mode", "guess"}, {"extra"}} {
		if run(args, nil, io.Discard) == nil {
			t.Fatal(args)
		}
	}
	path := filepath.Join(t.TempDir(), "spec.json")
	if err := os.WriteFile(path, encoded(t, spec{1, []constraint{}}), 0600); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := run([]string{"-spec", path}, nil, &out); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, out.Bytes(), 0600); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"-mode", "verify", "-spec", path}, nil, io.Discard); err != nil {
		t.Fatal(err)
	}
}
func TestStrictInput(t *testing.T) {
	for _, v := range []string{
		`{}`, `null`, `{"num_vars":1,"constraints":[]} true`, `{"num_vars":1,"constraints":[],"extra":0}`,
		`{"num_vars":1,"constraints":[null]}`, `{"num_vars":1,"constraints":null}`, `{"Num_vars":1,"constraints":[]}`,
		`{"num_vars":1,"num_vars":1,"constraints":[]}`, `{"num_vars":33,"constraints":[]}`, `{"num_vars":0,"constraints":[]}`,
		`{"num_vars":1,"constraints":[{"kind":"eq","coeffs":["1"],"RHS":"0"}]}`,
		`{"num_vars":1,"constraints":[{"kind":"le","coeffs":[1],"rhs":"0"}]}`,
		strings.Repeat(" ", maxBytes+1),
	} {
		if run(nil, strings.NewReader(v), io.Discard) == nil {
			t.Fatal("invalid JSON accepted")
		}
	}
	for _, s := range []string{"", " 1", "+1", "01", "-0", "1.0", "0x1", "1e2", strings.Repeat("9", 80)} {
		c := linear("eq", 1, 1)
		c.RHS = s
		if _, err := compile(spec{1, []constraint{c}}); err == nil {
			t.Fatal(s)
		}
	}
	for _, c := range []constraint{linear("bad", 1, 1), linear("eq", 1, 1, 2), modular("divides", 0, 1, 1), modular("not_divides", 33, 0, 1)} {
		if _, err := compile(spec{1, []constraint{c}}); err == nil {
			t.Fatal(c)
		}
	}
	for _, suffix := range []string{`"Model":["0"]`, `"model":["0"],"refutation":null`, `"model":[null]`, `"model":["0"],"unknown":1`, `"model":["0"],"model":["0"]`} {
		v := `{"spec":{"num_vars":1,"constraints":[]},"status":"SAT",` + suffix + "}"
		if run([]string{"-mode", "verify"}, strings.NewReader(v), io.Discard) == nil {
			t.Fatal(v)
		}
	}
}

func TestLimits(t *testing.T) {
	s, err := compile(spec{1, []constraint{linear("le", -1, 1), linear("le", 0, -1)}})
	if err != nil {
		t.Fatal(err)
	}
	p := leaf("1", "1")
	for _, tc := range []struct{ depth, nodes int }{{1, 0}, {maxDepth + 1, 1}} {
		budget := tc.nodes
		if verify(s, p, tc.depth, &budget) == nil {
			t.Fatal(tc)
		}
		w := search{nodes: tc.nodes, cells: 100}
		if _, err := w.visit(s, tc.depth, false); err == nil {
			t.Fatal(tc)
		}
	}
	w := search{nodes: 10}
	if _, err := w.visit(s, 1, false); err == nil || !strings.Contains(err.Error(), "pivot") {
		t.Fatal(err)
	}
	if _, err := compile(spec{1, make([]constraint, maxConstraints+1)}); err == nil {
		t.Fatal("constraint limit")
	}
}

func TestProofShapes(t *testing.T) {
	c := replay(t, spec{1, []constraint{linear("ne", 0, 1), linear("eq", 0, 1)}}, "UNSAT")
	for _, i := range []int{-1, 1, 2} {
		c.Refutation.Index = &i
		reject(t, c)
	}
	c.Refutation.Index = nil
	reject(t, c)
	c.Refutation = &node{Kind: "split", Coeffs: []string{"1", "0"}, Bound: "0", Left: leaf("0", "1", "1"), Right: leaf("1", "0", "1")}
	reject(t, c)
	c = replay(t, spec{1, []constraint{modular("not_divides", 3, 0, 1), linear("eq", 0, 1)}}, "UNSAT")
	// With x = 1, only the second remainder is impossible. Both
	// children must be checked in their own quotient context.
	c.Spec.Constraints[1].RHS = "1"
	c.Refutation.Children[0] = c.Refutation.Children[1]
	reject(t, c)
}

func TestFalseRefutations(t *testing.T) {
	// The weighted sum is 0 <= -1. Only the sign check rules this out.
	c := certificate{Spec: spec{1, []constraint{linear("le", 0, 1), linear("le", 1, 1)}}, Status: "UNSAT", Refutation: leaf("1", "-1")}
	reject(t, c)
	// x >= 2 is consistent until a fraudulent box excludes x = 2.
	c.Spec.Constraints = []constraint{linear("le", -2, -1)}
	c.Refutation = &node{Kind: "box", Bound: "1", Child: leaf("1", "1", "0")}
	reject(t, c)
	// A box for the empty linear subsystem would have radius 3.
	// Excluding all seven values still leaves infinitely many witnesses.
	c.Spec.Constraints = []constraint{}
	for i := -3; i <= 3; i++ {
		c.Spec.Constraints = append(c.Spec.Constraints, linear("ne", i, 1))
	}
	s, err := compile(c.Spec)
	if err != nil {
		t.Fatal(err)
	}
	s.box(big.NewInt(3))
	w := search{nodes: maxNodes, cells: 20000000}
	child, err := w.visit(s, 2, true)
	if err != nil {
		t.Fatal(err)
	}
	budget := maxNodes
	if err := verify(s, child, 2, &budget); err != nil {
		t.Fatal(err)
	}
	c.Refutation = &node{Kind: "box", Bound: "3", Child: child}
	reject(t, c)
	replay(t, c.Spec, "SAT")
}
