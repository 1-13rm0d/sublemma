package main

import (
	"regexp"
	"strconv"
	"strings"
)

// Arithmetic operands stay below 2^30, so even intermediate products fit int64.
const limit = 1_000_000_000

func bounded(n int64) bool { return n >= -limit && n <= limit }

type expr struct {
	op             string
	left, right    *expr
	value          int64
	prop, variable bool
	height         int
}
type parser struct {
	tokens []string
	names  []string
	signed bool
}

var token = regexp.MustCompile(`[a-zA-Z_][a-zA-Z_0-9]*|[0-9]+|[^ ]`)
var namePattern = regexp.MustCompile(`^[a-z][0-9]?$`)

func lex(s string) *parser {
	if len(s) > 4096 || strings.Contains(s, "--") {
		return nil
	}
	ts := token.FindAllString(s, 257)
	if len(ts) > 256 {
		return nil
	}
	return &parser{tokens: ts}
}
func (p *parser) peek() string {
	if len(p.tokens) == 0 {
		return ""
	}
	return p.tokens[0]
}
func (p *parser) take(s string) bool {
	if s == "" || p.peek() != s {
		return false
	}
	p.tokens = p.tokens[1:]
	return true
}

var prec = map[string]int{"→": 1, "∨": 2, "∧": 3, "=": 4, "≠": 4, "<": 4, "≤": 4, ">": 4, "≥": 4, "+": 5, "-": 5, "*": 6, "%": 6, "^": 7}

func (p *parser) parse(min, depth int) *expr {
	if depth > 32 {
		return nil
	}
	t := p.peek()
	if !p.take(t) {
		return nil
	}
	a := &expr{op: t, height: 1}
	switch t {
	case "(":
		a = p.parse(1, depth+1)
		if a == nil || !p.take(")") {
			return nil
		}
	case "¬", "-":
		level := 4
		if t == "-" {
			if !p.signed {
				return nil
			}
			level = 7
		}
		b := p.parse(level, depth+1)
		if b == nil || b.prop != (t == "¬") {
			return nil
		}
		a.left = b
		a.prop = b.prop
		a.variable = b.variable
		a.height = b.height + 1
	case "True", "False":
		a.prop = true
	default:
		for _, n := range p.names {
			if n == t {
				a.variable = true
			}
		}
		if !a.variable {
			v, err := strconv.ParseInt(t, 10, 64)
			if err != nil || !bounded(v) || strconv.FormatInt(v, 10) != t {
				return nil
			}
			a.op = "num"
			a.value = v
		}
	}
	for prec[p.peek()] >= min {
		op := p.peek()
		p.take(op)
		rank := prec[op]
		next := rank + 1
		if op == "→" || op == "^" {
			next = rank
		}
		b := p.parse(next, depth+1)
		if b == nil || a.prop != (rank < 4) || b.prop != a.prop {
			return nil
		}
		// Avoid implicit Nat/Int coercions in constant subtraction and exponents.
		if p.signed && ((op == "-" && !a.variable && !b.variable) || op == "%" || op == "^") {
			return nil
		}
		a = &expr{op: op, left: a, right: b, prop: rank <= 4, variable: a.variable || b.variable, height: 1 + max(a.height, b.height)}
		if a.height > 32 {
			return nil
		}
	}
	return a
}
func (p *parser) finish(prop bool) *expr {
	e := p.parse(1, 0)
	if e == nil || e.height > 32 || e.prop != prop || len(p.tokens) != 0 {
		return nil
	}
	return e
}

func bit(b bool) int64 {
	if b {
		return 1
	}
	return 0
}
func (e *expr) eval(env map[string]int64, signed bool) (int64, bool) {
	if e.left == nil {
		switch e.op {
		case "num":
			return e.value, true
		case "True", "False":
			return bit(e.op == "True"), true
		}
		v, ok := env[e.op]
		return v, ok
	}
	a, ok := e.left.eval(env, signed)
	if !ok {
		return 0, false
	}
	if e.right == nil {
		if e.op == "¬" {
			return bit(a == 0), true
		}
		return -a, true
	}
	b, ok := e.right.eval(env, signed)
	if !ok {
		return 0, false
	}
	var v int64
	switch e.op {
	case "+":
		v = a + b
	case "-":
		v = a - b
		if !signed {
			v = max(0, v)
		}
	case "*":
		v = a * b
	case "%":
		if b == 0 {
			return 0, false
		}
		v = a % b
	case "^":
		if b < 0 || b > 64 {
			return 0, false
		}
		v = 1
		for range b {
			v *= a
			if !bounded(v) {
				return 0, false
			}
		}
	case "=":
		v = bit(a == b)
	case "≠":
		v = bit(a != b)
	case "≤":
		v = bit(a <= b)
	case "≥":
		v = bit(a >= b)
	case "<":
		v = bit(a < b)
	case ">":
		v = bit(a > b)
	case "∧":
		v = bit(a+b == 2)
	case "∨":
		v = bit(a+b > 0)
	case "→":
		v = bit(a <= b)
	default:
		return 0, false
	}
	return v, bounded(v)
}
