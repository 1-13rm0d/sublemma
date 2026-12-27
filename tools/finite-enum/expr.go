package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
)

type valueKind uint8

const (
	number valueKind = iota
	boolean
)

type value struct {
	n *big.Int
	b bool
}

func (v value) MarshalJSON() ([]byte, error) {
	if v.n != nil {
		return v.n.MarshalJSON()
	}
	return json.Marshal(v.b)
}

type variable struct {
	index int
	kind  valueKind
}

type expression struct {
	kind      valueKind
	op        string
	args      []*expression
	index     int
	table     []integer
	tableName string
	value     value
}

type signature struct {
	arity             int
	arguments, result string
}

var operators = map[string]signature{
	"+": {2, "n", "n"}, "-": {2, "n", "n"}, "int_sub": {2, "n", "n"},
	"nat_sub": {2, "n", "n"}, "*": {2, "n", "n"}, "div": {2, "n", "n"},
	"mod": {2, "n", "n"}, "pow": {2, "n", "n"}, "powmod": {3, "n", "n"},
	"gcd": {2, "n", "n"}, "abs": {1, "n", "n"}, "lookup": {1, "n", "n"},
	"<": {2, "n", "b"}, "<=": {2, "n", "b"}, ">": {2, "n", "b"},
	">=": {2, "n", "b"}, "dvd": {2, "n", "b"},
	"and": {2, "b", "b"}, "or": {2, "b", "b"}, "not": {1, "b", "b"},
	"implies": {2, "b", "b"},
	"=":       {2, "same", "b"}, "!=": {2, "same", "b"}, "if": {3, "if", "if"},
}

func parseExpression(raw []byte, vars map[string]variable, tables map[string][]integer) (*expression, error) {
	raw = bytes.TrimSpace(raw)
	switch {
	case bytes.Equal(raw, []byte("true")), bytes.Equal(raw, []byte("false")):
		return &expression{kind: boolean, value: value{b: raw[0] == 't'}}, nil
	case integerLiteral.Match(raw):
		var n integer
		if err := n.UnmarshalJSON(raw); err != nil {
			return nil, err
		}
		return &expression{value: value{n: &n.Int}}, nil
	case len(raw) == 0 || raw[0] != '{':
		return nil, errors.New("expected integer, Boolean, variable or operator expression")
	}

	var node struct {
		Var   string            `json:"var"`
		Op    string            `json:"op"`
		Args  []json.RawMessage `json:"args"`
		Table string            `json:"table"`
	}
	fields, err := object(raw, &node, "var", "op", "args", "table")
	if err != nil {
		return nil, err
	}
	if _, ok := fields["var"]; ok {
		v, found := vars[node.Var]
		if len(fields) != 1 || !found {
			return nil, fmt.Errorf("invalid variable reference %q", node.Var)
		}
		return &expression{kind: v.kind, op: "var", index: v.index}, nil
	}
	sig, ok := operators[node.Op]
	if !ok || len(node.Args) != sig.arity {
		return nil, fmt.Errorf("unknown operator or wrong arity for %q", node.Op)
	}
	e := &expression{op: node.Op}
	_, hasTable := fields["table"]
	if node.Op == "lookup" {
		e.tableName = node.Table
		e.table = tables[node.Table]
		if len(e.table) == 0 {
			return nil, fmt.Errorf("unknown table %q", node.Table)
		}
	} else if hasTable {
		return nil, errors.New("table is only allowed on lookup")
	}
	for _, rawArg := range node.Args {
		arg, err := parseExpression(rawArg, vars, tables)
		if err != nil {
			return nil, err
		}
		e.args = append(e.args, arg)
	}
	for i, arg := range e.args {
		var expected valueKind
		switch sig.arguments {
		case "n":
			expected = number
		case "b":
			expected = boolean
		case "same":
			expected = e.args[0].kind
		case "if":
			expected = e.args[1].kind
			if i == 0 {
				expected = boolean
			}
		}
		if arg.kind != expected {
			return nil, fmt.Errorf("wrong type for argument %d of %q", i+1, node.Op)
		}
	}
	switch sig.result {
	case "b":
		e.kind = boolean
	case "if":
		e.kind = e.args[1].kind
	}
	return e, nil
}

func (e *expression) exceedsLiteralBudget(bits int) bool {
	if e.value.n != nil && e.value.n.BitLen() > bits {
		return true
	}
	for _, arg := range e.args {
		if arg.exceedsLiteralBudget(bits) {
			return true
		}
	}
	return false
}

var errBudget = errors.New("decision or bit budget exceeded")

func (e *expression) eval(env []value, bits int) (value, error) {
	switch e.op {
	case "":
		return checkBits(e.value, bits)
	case "var":
		return checkBits(env[e.index], bits)
	}
	a, err := e.args[0].eval(env, bits)
	if err != nil {
		return value{}, err
	}
	switch e.op {
	case "if":
		if a.b {
			return e.args[1].eval(env, bits)
		}
		return e.args[2].eval(env, bits)
	case "not":
		return value{b: !a.b}, nil
	case "and":
		if !a.b {
			return a, nil
		}
	case "or":
		if a.b {
			return a, nil
		}
	case "implies":
		if !a.b {
			return value{b: true}, nil
		}
	case "abs":
		return checkBits(value{n: new(big.Int).Abs(a.n)}, bits)
	case "lookup":
		if !a.n.IsUint64() || a.n.Uint64() >= uint64(len(e.table)) {
			return value{}, errors.New("lookup index out of range")
		}
		return checkBits(value{n: &e.table[a.n.Uint64()].Int}, bits)
	}
	b, err := e.args[1].eval(env, bits)
	if err != nil {
		return value{}, err
	}
	var modulus *big.Int
	if e.op == "powmod" {
		c, err := e.args[2].eval(env, bits)
		if err != nil {
			return value{}, err
		}
		modulus = c.n
	}
	return e.binary(a, b, modulus, bits)
}

func checkBits(v value, bits int) (value, error) {
	if v.n != nil && v.n.BitLen() > bits {
		return value{}, errBudget
	}
	return v, nil
}

func (e *expression) binary(a, b value, modulus *big.Int, bits int) (value, error) {
	n := new(big.Int)
	switch e.op {
	case "and", "or", "implies":
		return b, nil
	case "=", "!=":
		equal := a.b == b.b
		if a.n != nil {
			equal = a.n.Cmp(b.n) == 0
		}
		return value{b: equal == (e.op == "=")}, nil
	case "<":
		return value{b: a.n.Cmp(b.n) < 0}, nil
	case "<=":
		return value{b: a.n.Cmp(b.n) <= 0}, nil
	case ">":
		return value{b: a.n.Cmp(b.n) > 0}, nil
	case ">=":
		return value{b: a.n.Cmp(b.n) >= 0}, nil
	case "dvd":
		if a.n.Sign() == 0 {
			return value{b: b.n.Sign() == 0}, nil
		}
		return value{b: n.Mod(b.n, a.n).Sign() == 0}, nil
	case "+":
		n.Add(a.n, b.n)
	case "-", "int_sub":
		n.Sub(a.n, b.n)
	case "nat_sub":
		if a.n.Sign() < 0 || b.n.Sign() < 0 {
			return value{}, errors.New("nat_sub requires nonnegative operands")
		}
		if a.n.Cmp(b.n) >= 0 {
			n.Sub(a.n, b.n)
		}
	case "*":
		n.Mul(a.n, b.n)
	case "div", "mod":
		if b.n.Sign() == 0 {
			return value{}, errors.New("zero divisor")
		}
		if e.op == "div" {
			n.Div(a.n, b.n)
		} else {
			n.Mod(a.n, b.n)
		}
	case "gcd":
		n.GCD(nil, nil, a.n, b.n)
	case "pow", "powmod":
		if b.n.Sign() < 0 {
			return value{}, errors.New("negative exponent")
		}
		if modulus != nil {
			if modulus.Sign() <= 0 {
				return value{}, errors.New("powmod requires a positive modulus")
			}
			n.Exp(a.n, b.n, modulus)
			break
		}
		// For |base| >= 2, the power needs at least 1+exponent*(bitlen-1)
		// bits. Passing this guard limits allocation to less than twice bits.
		if a.n.BitLen() > 1 && b.n.Cmp(big.NewInt(int64((bits-1)/(a.n.BitLen()-1)))) > 0 {
			return value{}, errBudget
		}
		n.Exp(a.n, b.n, nil)
	default:
		panic("unvalidated operator")
	}
	return checkBits(value{n: n}, bits)
}
