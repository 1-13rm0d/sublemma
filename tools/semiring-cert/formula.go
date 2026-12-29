package main

import (
	"encoding/json"
	"strconv"
)

func (e *engine) emit(op string, indices ...int) int {
	args := make([]any, len(indices))
	for k, i := range indices {
		args[k] = json.Number(strconv.Itoa(i))
	}
	return e.step(op, args, nil, nil)
}

func (e *engine) neg(i int) int   { return e.emit("add", e.emit("const", 1), i) }
func (e *engine) or(i, j int) int { return e.emit("add", e.emit("add", i, j), e.emit("mul", i, j)) }

func (e *engine) expr(raw any, logic bool) int {
	o, _ := raw.(object)
	op, _ := o["op"].(string)
	switch op {
	case "const", "var":
		key := "value"
		if op == "var" {
			key = "index"
		}
		keys(o, "op", key)
		return e.step(op, []any{o[key]}, nil, nil)
	case "not":
		require(logic, "unexpected not")
		keys(o, "op", "args")
		return e.neg(e.expr(tuple(o["args"], 1)[0], true))
	case "add", "mul":
		require(!logic, "expected connective")
	case "and", "or", "xor", "imp", "iff":
		require(logic, "expected arithmetic")
	default:
		panic(failure("invalid expression"))
	}
	keys(o, "op", "args")
	args := tuple(o["args"], 2)
	i, j := e.expr(args[0], logic), e.expr(args[1], logic)
	switch op {
	case "and":
		return e.emit("mul", i, j)
	case "xor":
		return e.emit("add", i, j)
	case "or":
		return e.or(i, j)
	case "imp":
		return e.emit("add", e.neg(i), e.emit("mul", i, j))
	case "iff":
		return e.neg(e.emit("add", i, j))
	default:
		return e.emit(op, i, j)
	}
}

func (e *engine) anf(o object) object {
	var root int
	if f, ok := o["formula"]; ok {
		keys(o, "version", "n", "formula")
		root = e.expr(f, true)
	} else {
		keys(o, "version", "n", "cnf")
		root = e.emit("const", 1)
		for _, raw := range array(o["cnf"], maxSteps) {
			clause := e.emit("const", 0)
			for _, lit := range array(raw, maxSteps) {
				l, _ := lit.(object)
				keys(l, "index", "positive")
				pos, ok := l["positive"].(bool)
				require(ok, "expected literal polarity")
				v := e.emit("var", unsigned(l["index"], e.n-1))
				if !pos {
					v = e.neg(v)
				}
				clause = e.or(clause, v)
			}
			root = e.emit("mul", root, clause)
		}
	}
	p := e.values[root]
	return object{"anf": e.encode(p), "tautology": isOne(p), "unsat": len(p) == 0, "satisfiable": len(p) != 0, "trace": e.certificate("value")}
}

// The subset transform over F2 is its own inverse.
func Phi(a []bool) []bool {
	require(len(a) > 0 && len(a) <= 1<<maxVars && len(a)&(len(a)-1) == 0, "invalid cube")
	v := append([]bool(nil), a...)
	for bit := 1; bit < len(v); bit <<= 1 {
		for i := range v {
			if i&bit != 0 {
				v[i] = v[i] != v[i^bit]
			}
		}
	}
	return v
}
func Psi(f []bool) []bool { return Phi(f) }
