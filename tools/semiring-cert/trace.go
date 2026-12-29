package main

import (
	"encoding/json"
	"math/big"
	"strconv"
)

type object = map[string]any

func keys(o object, names ...string) {
	require(len(o) == len(names), "missing or unexpected field")
	for _, name := range names {
		_, ok := o[name]
		require(ok, "missing "+name)
	}
}
func array(v any, limit int) []any {
	a, ok := v.([]any)
	require(ok && len(a) <= limit, "invalid or oversized array")
	return a
}
func unsigned(v any, limit int) int {
	n, ok := v.(json.Number)
	if !ok || limit < 0 {
		panic(failure("invalid unsigned integer"))
	}
	s := string(n)
	if s == "" || (len(s) > 1 && s[0] == '0') || s[0] < '0' || s[0] > '9' {
		panic(failure("invalid unsigned integer"))
	}
	x, err := strconv.Atoi(s)
	if err != nil || x < 0 || x > limit {
		panic(failure("invalid unsigned integer"))
	}
	return x
}

func tuple(v any, size int) []any {
	a := array(v, size)
	require(len(a) == size, "wrong array length")
	return a
}
func numeral(v any) *big.Int {
	n, ok := v.(json.Number)
	require(ok && len(n) > 0 && len(n) <= 1234, "invalid coefficient")
	for _, d := range n {
		require(d >= '0' && d <= '9', "invalid numeral")
	}
	x, ok := new(big.Int).SetString(string(n), 10)
	require(ok, "invalid numeral")
	return checked(x)
}

type engine struct {
	budget
	n               int
	boolean, record bool
	values          []poly
	steps           []json.RawMessage
	size            int
}

func (e *engine) encode(p poly) []any {
	out := make([]any, len(p))
	for i, t := range p {
		if e.boolean {
			out[i] = t.m[0]
		} else {
			out[i] = [2]any{t.m[:e.n], t.c}
		}
	}
	return out
}

// Exact positional matching to canonical results also checks order, degree,
// coefficient positivity and uniqueness without sorting untrusted input.
func (e *engine) match(p poly, decl []any) {
	require(len(p) == len(decl), "wrong support")
	for i, t := range p {
		if e.boolean {
			require(unsigned(decl[i], (1<<e.n)-1) == int(t.m[0]), "wrong mask")
			continue
		}
		pair := tuple(decl[i], 2)
		for k, x := range tuple(pair[0], e.n) {
			require(unsigned(x, maxDegree) == int(t.m[k]), "wrong exponent")
		}
		require(numeral(pair[1]).Cmp(t.c) == 0, "wrong coefficient")
	}
}

func (e *engine) step(op string, args []any, decl, pairs any) int {
	id := len(e.values)
	require(id < maxSteps, "step limit")
	e.charge(1, 1)
	out := output{budget: &e.budget, prepaid: decl != nil}
	var claimed []any
	if decl != nil && op != "assert_eq" {
		claimed = array(decl, maxTerms)
		e.charge(len(claimed), 2)
	}
	switch op {
	case "const", "var", "axiom_idemp":
		require(len(args) == 1, "expected one argument")
		e.charge(1, 1)
		var t term
		if op == "const" {
			c := numeral(args[0])
			if e.boolean {
				require(c.BitLen() <= 1, "invalid Boolean constant")
			} else {
				t.c = c
			}
			if c.Sign() != 0 {
				out.emit(t)
			}
		} else {
			i := unsigned(args[0], e.n-1)
			if e.boolean {
				t.m[0] = 1 << i
			} else {
				require(op == "var", "axiom_idemp requires B")
				t.m[i] = 1
				t.c = big.NewInt(1)
			}
			out.emit(t)
		}
	case "add", "mul", "assert_eq":
		require(len(args) == 2, "expected two references")
		i, j := unsigned(args[0], id-1), unsigned(args[1], id-1)
		a, b := e.values[i], e.values[j]
		switch op {
		case "add":
			out.add(a, b)
		case "mul":
			bits := 0
			if e.boolean {
				bits = e.n
			}
			out.mul(a, b, bits, pairs)
		case "assert_eq":
			e.charge(1, 1)
			e.charge(len(a), 2)
			require(decl == nil || unsigned(decl, id-1) == i, "wrong assertion alias")
			require(equal(a, b), "failed assertion")
			out.terms = a
		}
	default:
		panic(failure("unknown operation"))
	}
	if decl != nil && op != "assert_eq" {
		e.match(out.terms, claimed)
	}
	e.values = append(e.values, out.terms)
	if e.record {
		var wire any
		if op == "assert_eq" {
			wire = args[0]
		} else {
			wire = e.encode(out.terms)
		}
		data, err := json.Marshal(object{"op": op, "args": args, "poly": wire})
		require(err == nil && len(data) <= maxBytes-e.size, "output size limit")
		e.size += len(data)
		e.steps = append(e.steps, data)
	}
	return id
}

func (e *engine) certificate(goal string) object {
	domain := "N"
	if e.boolean {
		domain = "B"
	}
	return object{"version": 1, "domain": domain, "mode": "verify", "goal": goal, "n": e.n, "steps": e.steps}
}
func (e *engine) trace(o object, mode string) object {
	keys(o, "version", "mode", "domain", "n", "goal", "steps")
	require(o["mode"] == mode, "wrong mode")
	steps := array(o["steps"], maxSteps)
	require(len(steps) > 0, "empty trace")
	var op string
	for _, raw := range steps {
		s, _ := raw.(object)
		op, _ = s["op"].(string)
		if mode == "normalize" {
			keys(s, "op", "args")
		} else if op == "mul" && s["pairs"] != nil {
			keys(s, "op", "args", "poly", "pairs")
		} else {
			keys(s, "op", "args", "poly")
		}
		e.step(op, array(s["args"], 2), s["poly"], s["pairs"])
	}
	root := e.values[len(steps)-1]
	goal, _ := o["goal"].(string)
	switch goal {
	case "value":
	case "equal":
		require(op == "assert_eq", "expected final assertion")
	case "tautology":
		require(e.boolean && isOne(root), "not a Boolean tautology")
	case "unsat":
		require(e.boolean && len(root) == 0, "not Boolean zero")
	default:
		panic(failure("invalid goal"))
	}
	if mode == "verify" {
		return object{"poly": e.encode(root)}
	}
	return e.certificate(goal)
}
func isOne(p poly) bool { return len(p) == 1 && p[0].m == mon{} }
