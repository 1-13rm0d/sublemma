package main

import "math/big"

type shape struct{ rows, cols int }

type expr struct {
	op, name string
	args     []*expr
	exponent int
	shape    shape
	value    value
}

type value struct {
	scalar *big.Rat
	matrix matrix
}

func (v value) output() any {
	if v.scalar != nil {
		return v.scalar.RatString()
	}
	return v.matrix.strings()
}

func parseExpr(v any, s *spec) *expr {
	m, ok := v.(object)
	if !ok {
		invalid("expected a typed expression object")
	}
	e := &expr{op: stringValue(m["op"])}
	arity := 1
	switch e.op {
	case "matrix":
		fields(m, "op name", "")
		e.name = stringValue(m["name"])
		a, ok := s.matrices[e.name]
		if !ok {
			invalid("unknown matrix %q", e.name)
		}
		e.shape = shape{len(a), a.cols()}
		e.value.matrix = a
		return e
	case "scalar":
		fields(m, "op value", "")
		e.value.scalar = number(m["value"], &s.b)
		return e
	case "+", "-", "*", "scale":
		arity = 2
		fields(m, "op args", "")
	case "pow":
		fields(m, "op args exponent", "")
		e.exponent = natural(m["exponent"], 64)
	case "transpose", "trace", "det", "inv":
		fields(m, "op args", "")
	default:
		invalid("unknown expression operator %q", e.op)
	}
	args := array(m["args"])
	if len(args) != arity {
		invalid("%s requires %d operands", e.op, arity)
	}
	for _, arg := range args {
		e.args = append(e.args, parseExpr(arg, s))
	}
	a := e.args[0].shape
	e.shape = a
	switch e.op {
	case "+", "-":
		if a != e.args[1].shape {
			invalid("%s requires operands of the same shape", e.op)
		}
	case "*":
		c := e.args[1].shape
		if (a.rows == 0) != (c.rows == 0) || a.cols != c.rows {
			invalid("* requires two scalars or compatible matrices")
		}
		e.shape = shape{a.rows, c.cols}
	case "scale":
		if a.rows != 0 || e.args[1].shape.rows == 0 {
			invalid("scale requires a scalar followed by a matrix")
		}
		e.shape = e.args[1].shape
	case "transpose":
		if a.rows == 0 {
			invalid("transpose requires a matrix")
		}
		e.shape = shape{a.cols, a.rows}
	case "trace", "det", "inv", "pow":
		if a.rows != a.cols || (a.rows == 0 && e.op != "pow") {
			invalid("%s requires a square matrix (pow also accepts scalars)", e.op)
		}
		if e.op == "trace" || e.op == "det" {
			e.shape = shape{}
		}
	}
	return e
}

func (e *expr) evaluate(b *budget) value {
	if len(e.args) == 0 {
		return e.value
	}
	a := e.args[0].evaluate(b)
	var c value
	if len(e.args) == 2 {
		c = e.args[1].evaluate(b)
	}
	var out value
	switch e.op {
	case "+", "-":
		combine := b.add
		if e.op == "-" {
			combine = b.sub
		}
		if a.scalar != nil {
			out.scalar = combine(a.scalar, c.scalar)
			break
		}
		out.matrix = newMatrix(e.shape.rows, e.shape.cols)
		for i, row := range out.matrix {
			for j := range row {
				row[j] = combine(a.matrix[i][j], c.matrix[i][j])
			}
		}
	case "*":
		if a.scalar != nil {
			out.scalar = b.mul(a.scalar, c.scalar)
		} else {
			out.matrix = multiply(a.matrix, c.matrix, b)
		}
	case "scale":
		out.matrix = newMatrix(e.shape.rows, e.shape.cols)
		for i, row := range out.matrix {
			for j := range row {
				row[j] = b.mul(a.scalar, c.matrix[i][j])
			}
		}
	case "transpose":
		out.matrix = newMatrix(e.shape.rows, e.shape.cols)
		for i, row := range out.matrix {
			for j := range row {
				row[j] = a.matrix[j][i]
			}
		}
	case "trace":
		out.scalar = new(big.Rat)
		for i, row := range a.matrix {
			out.scalar = b.add(out.scalar, row[i])
		}
	case "det":
		out.scalar, _ = determinant(a.matrix, b)
	case "inv":
		out.matrix = inverse(a.matrix, b)
	case "pow":
		if a.scalar != nil {
			out.scalar = power(a.scalar, new(big.Rat).SetInt64(1), e.exponent, b.mul)
		} else {
			out.matrix = power(a.matrix, identity(len(a.matrix)), e.exponent,
				func(x, y matrix) matrix { return multiply(x, y, b) })
		}
	}
	e.value = out
	return out
}

func power[T any](base, one T, n int, mul func(T, T) T) T {
	result := one
	for n > 0 {
		if n%2 == 1 {
			result = mul(result, base)
		}
		n /= 2
		if n > 0 {
			base = mul(base, base)
		}
	}
	return result
}

func firstDifference(a, c matrix) []int {
	for i, row := range a {
		for j, x := range row {
			if x.Cmp(c[i][j]) != 0 {
				return []int{i, j}
			}
		}
	}
	return nil
}
