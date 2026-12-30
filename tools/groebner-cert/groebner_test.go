package main

import (
	"bytes"
	"encoding/json"
	"math/big"
	"os"
	"os/exec"
	"reflect"
	"strings"
	"testing"
)

func marshal(t *testing.T, x any) []byte {
	t.Helper()
	b, err := json.Marshal(x)
	if err != nil {
		t.Fatal(err)
	}
	return b
}
func call(t *testing.T, mode string, x any) object {
	t.Helper()
	o, err := process(mode, marshal(t, x))
	if err != nil {
		t.Fatal(err)
	}
	return o
}
func reject(t *testing.T, mode string, x any, reason string) {
	t.Helper()
	if _, err := process(mode, marshal(t, x)); err == nil || !strings.Contains(err.Error(), reason) {
		t.Fatalf("expected %q, got %v", reason, err)
	}
}
func fixture(r *ring) ([]poly, []poly) {
	x, y, z := poly{axis(0): r.one()}, poly{axis(1): r.one()}, poly{axis(2): r.one()}
	square := func(p poly) poly { return r.mul(p, p) }
	two := r.add(r.unit(), r.unit())
	t := r.add(square(z), r.unit())
	u := r.add(square(t), r.unit())
	return []poly{r.sub(x, r.add(square(y), r.unit())), r.sub(y, t), r.sub(square(x), two)}, []poly{r.sub(square(u), two), r.sub(y, t), r.sub(x, u)}
}
func statement(r *ring, f []poly, target poly) object {
	field, order := "Q", "grevlex"
	if r.binary {
		field = "F2"
	}
	if r.lex {
		order = "lex"
	}
	return object{"version": 1, "field": field, "n": r.n, "order": order, "F": r.encodeRow(f), "f": r.encode(target)}
}
func TestSeparation(t *testing.T) {
	r := ring{n: 3}
	f, want := fixture(&r)
	g, _, small := r.buch(f)
	rules, a, ops := r.convert(g, true)
	h, _, large := r.buch(f)
	if small != (peaks{3, 5, 3}) || large != (peaks{14, 15, 6}) || len(a) != 8 || ops != 3072 || ops > 8*3*8*8*8 {
		t.Fatal(small, large, a, ops)
	}
	for i, b := range a {
		if b != (mon{0, 0, uint16(i)}) {
			t.Fatal(a)
		}
	}
	if !reflect.DeepEqual(rules, want) {
		t.Fatal(rules)
	}
	// Independently interreduce the direct lex basis.
	var reduced []poly
	for i, p := range h {
		others := append(append([]poly{}, h[:i]...), h[i+1:]...)
		if r.standard(r.lm(p), others) {
			_, rem := r.divide(p, others, nil)
			reduced = append(reduced, rem)
		}
	}
	if len(reduced) != 3 || !reflect.DeepEqual(rules, []poly{reduced[2], reduced[1], reduced[0]}) {
		t.Fatal(reduced)
	}
}
func mutate(t *testing.T, r *ring, cert object, row []any) {
	t.Helper()
	for i, old := range row {
		var raw any
		d := json.NewDecoder(bytes.NewReader(marshal(t, old)))
		d.UseNumber()
		if err := d.Decode(&raw); err != nil {
			t.Fatal(err)
		}
		row[i] = r.encode(r.add(r.parse(raw), r.unit()))
		if _, err := process("verify", marshal(t, cert)); err == nil || (!strings.Contains(err.Error(), "identity") && err.Error() != "strict pair bound") {
			t.Fatalf("mutation %d: %v", i, err)
		}
		row[i] = old
	}
}
func TestMembership(t *testing.T) {
	r := ring{n: 3, lex: true}
	f, want := fixture(&r)
	target := r.mul(poly{{}: rational(big.NewRat(3, 7))}, want[0])
	for _, kind := range []string{"member", "nonmember"} {
		if kind == "nonmember" {
			target = r.add(target, r.unit())
		}
		cert := call(t, "prove", statement(&r, f, target))
		if call(t, "verify", cert)["kind"] != kind {
			t.Fatal(kind)
		}
		p := cert["proof"].(object)
		if kind == "member" {
			mutate(t, &r, cert, p["h"].([]any))
			continue
		}
		for _, key := range []string{"C", "B"} {
			for _, row := range p[key].([]any) {
				mutate(t, &r, cert, row.([]any))
			}
		}
		mutate(t, &r, cert, p["q"].([]any))
		pairs := p["pairs"].([]any)
		for _, row := range pairs {
			mutate(t, &r, cert, row.([]any))
		}
		p["pairs"] = pairs[1:]
		reject(t, "verify", cert, "pair count")
		p["pairs"] = pairs
		cert["f"] = []any{}
		reject(t, "verify", cert, "remainder identity")
	}
}
func TestFalseBasis(t *testing.T) {
	r := ring{n: 2, lex: true}
	x, y := poly{axis(0): r.one()}, poly{axis(1): r.one()}
	cert := call(t, "prove", statement(&r, []poly{x, y}, r.unit()))
	p := cert["proof"].(object)
	// S=0, but y*x - x*y reaches the forbidden lcm.
	p["pairs"] = []any{r.encodeRow([]poly{y, r.sub(nil, x)})}
	reject(t, "verify", cert, "strict pair bound")
	p["pairs"] = []any{r.encodeRow([]poly{nil, nil})}
	cert["f"] = r.encode(x)
	p["r"] = cert["f"]
	reject(t, "verify", cert, "unreduced remainder")
	// Both inclusions hold but x and x+y have S=-y.
	cert["F"] = r.encodeRow([]poly{x, r.add(x, y)})
	p["G"] = cert["F"]
	reject(t, "verify", cert, "pair identity")
}

func clauses() []any {
	var cnf []any
	for mask := 0; mask < 8; mask++ {
		var clause []any
		for i := range 3 {
			clause = append(clause, object{"index": i, "positive": mask&(1<<(2-i)) == 0})
		}
		cnf = append(cnf, clause)
	}
	return cnf
}
func TestBoolean(t *testing.T) {
	r := ring{binary: true, n: 3}
	cnf := clauses()
	spec := object{"version": 1, "field": "F2", "n": 3, "order": "grevlex", "cnf": cnf}
	cert := call(t, "prove", spec)
	if call(t, "verify", cert)["kind"] != "unsat" {
		t.Fatal(cert)
	}
	p := cert["proof"].(object)
	h := p["h"].([]any)
	if len(h) != 11 {
		t.Fatal(len(h))
	}
	mutate(t, &r, cert, h)
	// Exercise the ordinary ring correction x(1+x)(1+y)(1+z).
	var raw any
	d := json.NewDecoder(bytes.NewReader(marshal(t, cert["F"])))
	d.UseNumber()
	if err := d.Decode(&raw); err != nil {
		t.Fatal(err)
	}
	gens := r.list(raw)
	h[0] = r.encode(r.add(gens[0], poly{axis(0): r.one()}))
	h[8] = r.encode(r.mul(r.add(r.unit(), poly{axis(1): r.one()}), r.add(r.unit(), poly{axis(2): r.one()})))
	call(t, "verify", cert)
	mutate(t, &r, cert, h)
	p["cnf"] = cnf[:7]
	reject(t, "verify", cert, "Boolean statement")
	spec["cnf"] = cnf[:7]
	cert = call(t, "prove", spec)
	if call(t, "verify", cert)["kind"] != "sat" {
		t.Fatal(cert)
	}
	p = cert["proof"].(object)
	if !reflect.DeepEqual(p["point"], []int{1, 1, 1}) {
		t.Fatal(p)
	}
	for mask := 0; mask < 7; mask++ {
		p["point"] = []int{mask & 1, (mask >> 1) & 1, mask >> 2}
		reject(t, "verify", cert, "unsatisfied")
	}
	p["point"] = []int{1, 1, 1}
	cert["F"].([]any)[0] = []any{}
	reject(t, "verify", cert, "CNF binding")
}

func TestEdges(t *testing.T) {
	for _, n := range []int{0, 1} {
		r := ring{n: n, binary: true, lex: true}
		for _, f := range [][]poly{nil, {nil}, {nil, r.unit()}} {
			for _, target := range []poly{nil, r.unit()} {
				cert := call(t, "prove", statement(&r, f, target))
				call(t, "verify", cert)
			}
		}
		spec := object{"version": 1, "field": "F2", "n": n, "from_order": "lex", "to_order": "grevlex", "F": []any{}}
		if n == 1 {
			reject(t, "fglm", spec, "dimension limit")
			spec["F"] = r.encodeRow([]poly{{{65}: r.one()}})
			reject(t, "fglm", spec, "dimension limit")
			spec["F"] = r.encodeRow([]poly{{{1}: r.one(), {}: r.one()}})
		}
		out := call(t, "fglm", spec)
		if out["dimension"] != 1 || out["field_ops"] != 8*n || len(out["basis"].([]any)) != n {
			t.Fatal(out)
		}
		spec["F"] = r.encodeRow([]poly{nil, r.unit()})
		out = call(t, "fglm", spec)
		if out["dimension"] != 0 || out["field_ops"] != 0 || !reflect.DeepEqual(out["basis"], r.encodeRow([]poly{r.unit()})) {
			t.Fatal(out)
		}
	}
}

func TestMalformed(t *testing.T) {
	base := `{"version":1,"field":"Q","n":1,"order":"lex","F":[],"f":[{"exp":[1],"num":"1","den":"1"}],"proof":{"kind":"nonmember","G":[],"C":[],"B":[],"pairs":[],"q":[],"r":[{"exp":[1],"num":"1","den":"1"}]}}`
	if _, err := process("verify", []byte(base)); err != nil {
		t.Fatal(err)
	}
	for _, change := range [][2]string{
		{`"n":1`, `"n":1,"\u006e":1`}, {`"n":1`, `"n":1,"extra":true`}, {`"F":[]`, `"F":null`}, {`"q":[]`, `"Q":[]`},
		{`"n":1`, `"n":-0`}, {`"n":1`, `"n":1e0`}, {`"Q"`, `"\ud800"`}, {`[1]`, `[18446744073709551616]`}, {`[1]`, `[4294967295]`}, {`[1]`, `[2147483648]`}, {`[1]`, `[257]`},
		{`"num":"1"`, `"num":"01"`}, {`"den":"1"`, `"den":"0"`}, {`"num":"1","den":"1"`, `"num":"2","den":"4"`},
		{`"num":"1"`, `"num":"0"`}, {`"num":"1"`, `"num":"` + strings.Repeat("9", 1300) + `"`},
	} {
		if _, err := process("verify", []byte(strings.ReplaceAll(base, change[0], change[1]))); err == nil {
			t.Fatal(change)
		}
	}
	for _, bad := range []string{base + "{}", base[:len(base)-1], ""} {
		if _, err := process("verify", []byte(bad)); err == nil {
			t.Fatal(bad)
		}
	}
}

func TestCLI(t *testing.T) {
	if os.Getenv("GROEBNER_TEST_CHILD") == "1" {
		os.Args = []string{"groebner-cert", "verify"}
		main()
		return
	}
	r := ring{n: 3}
	f, _ := fixture(&r)
	input := marshal(t, statement(&r, f, r.unit()))
	var cert, out bytes.Buffer
	if err := run([]string{"prove"}, bytes.NewReader(input), &cert); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"verify"}, bytes.NewReader(cert.Bytes()), &out); err != nil || !strings.Contains(out.String(), `"ok":true`) {
		t.Fatal(out.String(), err)
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestCLI$")
	cmd.Env = append(os.Environ(), "GROEBNER_TEST_CHILD=1")
	cmd.Stdin = strings.NewReader("{}")
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	if b, err := cmd.Output(); err == nil || cmd.ProcessState.ExitCode() != 1 || len(b) != 0 || stderr.Len() == 0 {
		t.Fatal(err, string(b), stderr.String())
	}
	file, err := os.CreateTemp(".", "cli-*.json")
	if err != nil {
		t.Fatal(err)
	}
	path := file.Name()
	defer os.Remove(path)
	spec := object{"version": 1, "field": "Q", "n": 3, "from_order": "grevlex", "to_order": "lex", "F": r.encodeRow(f)}
	if err = json.NewEncoder(file).Encode(spec); err != nil {
		t.Fatal(err)
	}
	if err = file.Close(); err != nil {
		t.Fatal(err)
	}
	if err = run([]string{"fglm", "-in", path, "-out", path}, nil, &out); err == nil {
		t.Fatal("accepted alias")
	}
	output := path + ".out"
	if err = run([]string{"fglm", "-in", path, "-out", output}, nil, &out); err != nil {
		t.Fatal(err)
	}
	defer os.Remove(output)
	data, err := os.ReadFile(output)
	if err != nil || !json.Valid(data) || !bytes.Contains(data, []byte(`"field_ops":3072`)) {
		t.Fatal(err, string(data))
	}
}

func TestLimits(t *testing.T) {
	for _, tc := range []struct {
		name string
		run  func()
	}{
		{"degree limit", func() { product(mon{256}, mon{1}) }},
		{"step limit", func() { r := ring{}; r.charge(20_000_001) }},
		{"term product limit", func() { r := ring{products: 1_000_000}; r.mul(r.unit(), r.unit()) }},
		{"term limit", func() {
			p := poly{}
			for i := 0; i <= maxTerms; i++ {
				p.accumulate(mon{uint16(i / 64), uint16(i % 64)}, scalar{bit: 1})
			}
		}},
		{"basis or pair limit", func() {
			r := ring{}
			f := make([]poly, maxRows+1)
			for i := range f {
				f[i] = r.unit()
			}
			r.buch(f)
		}},
		{"coefficient bit limit", func() { x := rational(new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), maxBits-1))); x.mul(x) }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defer func() {
				if got := recover(); got != failure(tc.name) {
					t.Fatalf("got %v", got)
				}
			}()
			tc.run()
		})
	}
}

func TestBooleanCompletion(t *testing.T) {
	for _, m := range []int{7, 8} {
		r := ring{n: 3, binary: true}
		var raw any
		d := json.NewDecoder(bytes.NewReader(marshal(t, clauses()[:m])))
		d.UseNumber()
		if err := d.Decode(&raw); err != nil {
			t.Fatal(err)
		}
		f := r.boolean(raw)
		cert := call(t, "prove", statement(&r, f, r.unit()))
		want := "member"
		if m == 7 {
			want = "nonmember"
		}
		if call(t, "verify", cert)["kind"] != want {
			t.Fatal(want)
		}
	}
}

func TestReplayDegree(t *testing.T) {
	for _, degree := range []uint16{255, 256} {
		r := ring{n: 1, binary: true}
		power := poly{mon{degree}: r.one()}
		s := statement(&r, []poly{r.add(power, r.unit()), power}, poly{axis(0): r.one()})
		if degree == 256 {
			reject(t, "prove", s, "degree limit")
			continue
		}
		if got := call(t, "verify", call(t, "prove", s)); got["kind"] != "member" {
			t.Fatal(got)
		}
	}
}
