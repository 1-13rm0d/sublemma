package main

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

func reject(t *testing.T, mode, s string) {
	t.Helper()
	if _, err := process(mode, []byte(s)); err == nil {
		t.Fatalf("accepted %.250s", s)
	}
}
func TestLogic(t *testing.T) {
	x, y := object{"op": "var", "index": 0}, object{"op": "var", "index": 1}
	f := func(op string, args ...object) object { return object{"op": op, "args": args} }
	neg := func(a object) object { return f("not", a) }
	imp := func(a, b object) object { return f("imp", a, b) }
	for _, tc := range []struct {
		expr object
		want string
	}{
		{imp(imp(imp(x, y), x), x), "[0]"},
		{f("iff", imp(x, y), imp(neg(y), neg(x))), "[0]"},
		{f("iff", neg(f("and", x, y)), f("or", neg(x), neg(y))), "[0]"},
		{f("or", x, neg(x)), "[0]"},
		{imp(f("and", x, imp(x, y)), y), "[0]"},
		{f("and", x, neg(x)), "[]"},
		{imp(x, y), "[3,1,0]"}, {f("or", x, y), "[3,2,1]"}, {f("xor", x, y), "[2,1]"},
	} {
		checkANF(t, `"formula":`+wire(t, tc.expr), tc.want)
	}
	for input, want := range map[string]string{
		`[]`: "[0]", `[[]]`: "[]",
		`[[{"index":0,"positive":true}]]`:                                "[1]",
		`[[{"index":0,"positive":true}],[{"index":0,"positive":false}]]`: "[]",
		`[[{"index":0,"positive":true},{"index":1,"positive":true}]]`:    "[3,2,1]",
	} {
		checkANF(t, `"cnf":`+input, want)
	}
}
func checkANF(t *testing.T, body, want string) {
	t.Helper()
	o := must(t, "anf", `{"version":1,"n":2,`+body+`}`)
	if wire(t, o["anf"]) != want || replay(t, o["trace"].(object)) != want || o["tautology"] != (want == "[0]") || o["unsat"] != (want == "[]") || o["satisfiable"] != (want != "[]") {
		t.Fatal(body, o)
	}
}

func TestWitness(t *testing.T) {
	for _, tc := range []struct{ domain, want string }{
		{"N", "[[[2,0],1],[[1,1],2],[[0,2],1]]"}, {"B", "[2,1]"},
	} {
		steps := strings.Join([]string{step("var", 0), step("var", 1), step("add", 0, 1), step("mul", 2, 2)}, ",")
		tr := must(t, "normalize", request(tc.domain, 2, "value", steps))
		if replay(t, tr) != tc.want {
			t.Fatal(tc)
		}
		base := wire(t, tr)
		with := func(p string) string { return strings.Replace(base, `"op":"mul"`, `"op":"mul","pairs":`+p, 1) }
		good, bad := `[[0,0],[0,1],[1,0],[1,1]]`, `[[0,1],[1,0],[0,0],[1,1]]`
		if tc.domain == "B" {
			good, bad = bad, good
		}
		if wire(t, must(t, "verify", with(good))["poly"]) != tc.want {
			t.Fatal(tc)
		}
		for _, p := range []string{bad, `[]`, `[[0,0],[0,1],[1,0],[1,0]]`, `[[0,0],[0,1],[1,0],[1,2]]`, `[[0],[0,1],[1,0],[1,1]]`} {
			reject(t, "verify", with(p))
		}
		reject(t, "verify", strings.Replace(base, `"op":"add"`, `"op":"add","pairs":[]`, 1))
		if tc.domain == "B" {
			for _, v := range []string{"[1,2]", "[2,2]", "[4,1]", "[2]"} {
				reject(t, "verify", strings.Replace(base, `"poly":[2,1]`, `"poly":`+v, 1))
			}
		} else {
			for _, v := range []string{"[[[0,2],1],[[1,1],2],[[2,0],1]]", "[[[2,0],0],[[1,1],2],[[0,2],1]]"} {
				reject(t, "verify", strings.Replace(base, tc.want, v, 1))
			}
		}
	}
}

func TestReject(t *testing.T) {
	valid := request("B", 1, "value", step("var", 0))
	for _, v := range []string{"-0", "+0", "00", "0.0", "0e0", `"0"`, "null", "true", "1"} {
		reject(t, "normalize", strings.Replace(valid, "[0]", "["+v+"]", 1))
	}
	for _, s := range []string{
		valid + "{}", strings.Replace(valid, `"n"`, `"n":1,"n"`, 1), strings.Replace(valid, `"n"`, `"N":1,"n"`, 1),
		strings.Replace(valid, `"op"`, `"poly":[],"op"`, 1), strings.Replace(valid, `"op"`, `"pairs":[],"op"`, 1),
		strings.Repeat("[", 13) + "0" + strings.Repeat("]", 13), valid + strings.Repeat(" ", maxBytes),
		request("N", 1, "value", step("axiom_idemp", 0)), request("B", 1, "value", step("const", 2)),
		request("N", 0, "value", ""), request("B", 13, "value", step("const", 1)),
		request("B", 1, "equal", step("var", 0)), request("N", 0, "tautology", step("const", 1)),
		request("B", 1, "unsat", step("var", 0)), request("B", 1, "tautology", step("var", 0)),
		request("B", 1, "value", step("add", 0, 0)), request("B", 1, "value", step("mul", 1, 0)+","+step("var", 0)),
		request("B", 1, "value", step("var", 0)+","+step("const", 0)+","+step("assert_eq", 0, 1)),
	} {
		reject(t, "normalize", s)
	}
	tr := must(t, "normalize", request("B", 1, "equal", step("axiom_idemp", 0)+","+step("var", 0)+","+step("assert_eq", 0, 1)))
	if replay(t, tr) != "[1]" {
		t.Fatal(tr)
	}
	reject(t, "verify", strings.Replace(wire(t, tr), `"poly":0`, `"poly":1`, 1))
	for _, body := range []string{`"cnf":[],"formula":{}`, `"cnf":[[{"index":0,"positive":1}]]`, `"formula":{"op":"add","args":[]}`, `"foo":[]`} {
		reject(t, "anf", `{"version":1,"n":1,`+body+`}`)
	}
	for _, goal := range []string{"tautology", "unsat"} {
		tr := must(t, "normalize", request("B", 0, goal, step("const", map[string]int{"tautology": 1}[goal])))
		replay(t, tr)
	}
}

func TestLimits(t *testing.T) {
	s := step("var", 0)
	for i := 0; i < 8; i++ {
		s += "," + step("mul", i, i)
	}
	must(t, "normalize", request("N", 1, "value", s))
	reject(t, "normalize", request("N", 1, "value", s+","+step("mul", 8, 0)))
	for _, v := range []string{new(big.Int).Lsh(big.NewInt(1), 4096).String(), strings.Repeat("9", 1235)} {
		reject(t, "normalize", request("N", 0, "value", fmt.Sprintf(`{"op":"const","args":[%s]}`, v)))
	}
	for _, op := range []string{"mul", "add"} {
		reject(t, "normalize", request("N", 0, "value", fmt.Sprintf(`{"op":"const","args":[%s]},`, new(big.Int).Lsh(big.NewInt(1), 4095))+step(op, 0, 0)))
	}
	for _, tc := range []struct {
		b       budget
		witness bool
		n, cost int
	}{
		{budget{}, false, 0, 84}, {budget{}, false, 2, 108}, {budget{}, true, 2, 30},
	} {
		b := tc.b
		b.reserve(3, 2, tc.n, tc.witness)
		if b.work != tc.cost || b.products != 6 {
			t.Fatal(b)
		}
	}
	b := budget{work: maxWork - 5, products: maxProducts - 1}
	b.reserve(1, 1, 0, true)
	b.reserve(0, 4096, 12, false)
	for _, fn := range []func(){
		func() { b.reserve(1, 1, 0, true) }, func() { b.charge(1, 1) },
		func() { new(budget).reserve(512, 512, 12, false) },
		func() { new(budget).reserve(4096, 4096, 0, true) },
		func() { e := engine{values: make([]poly, maxSteps)}; e.emit("const", 0) },
		func() { o := output{budget: new(budget), terms: make(poly, maxTerms)}; o.emit(term{}) },
	} {
		func() {
			defer func() {
				if _, ok := recover().(failure); !ok {
					t.Error("expected limit failure")
				}
			}()
			fn()
		}()
	}
}

func TestDepthAndAccounting(t *testing.T) {
	f := `{"op":"const","value":1}`
	for i := 0; i < 5; i++ {
		f = `{"op":"not","args":[` + f + `]}`
	}
	checkANF(t, `"formula":`+f, "[]")
	reject(t, "anf", `{"version":1,"n":0,"formula":{"op":"not","args":[`+f+`]}}`)
	e := engine{boolean: true, n: 2}
	e.emit("var", 0)
	e.emit("var", 1)
	e.emit("add", 0, 1)
	e.emit("assert_eq", 2, 2)
	e.emit("mul", 2, 2)
	if e.work != 4+4+7+6+77 || e.products != 4 {
		t.Fatal(e.budget)
	}
}

func TestBooleanProductsPointwise(t *testing.T) {
	// All pairs of two-variable ANFs, including even runs and empty rows.
	forms := make([]poly, 16)
	tables := make([][]bool, 16)
	for i := range forms {
		coeff := make([]bool, 4)
		for m := 3; m >= 0; m-- {
			if i&(1<<m) != 0 {
				coeff[m] = true
				forms[i] = append(forms[i], term{m: mon{uint16(m)}})
			}
		}
		tables[i] = Phi(coeff)
	}
	for i, a := range forms {
		for j, b := range forms {
			out := output{budget: new(budget)}
			out.mul(a, b, 2, nil)
			coeff := make([]bool, 4)
			for _, v := range out.terms {
				coeff[v.m[0]] = true
			}
			for k, x := range Phi(coeff) {
				if x != (tables[i][k] && tables[j][k]) {
					t.Fatal(i, j, k)
				}
			}
		}
	}
}
