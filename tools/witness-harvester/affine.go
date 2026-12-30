package main

// A row denotes x*X + y*Y + c. Predicate rows are required to be >= 0.
// Input coefficients are capped at 10^4. Substitution produces at most
// 2*10^8+10^4, so determinants and their constant-weighted sums fit int64.
type row struct{ x, y, c int64 }

func (a row) add(b row) row     { return row{a.x + b.x, a.y + b.y, a.c + b.c} }
func (a row) scale(k int64) row { return row{a.x * k, a.y * k, a.c * k} }
func (a row) small() bool {
	for _, v := range []int64{a.x, a.y, a.c} {
		if v < -10000 || v > 10000 {
			return false
		}
	}
	return true
}
func (a row) after(x, y row) row { return x.scale(a.x).add(y.scale(a.y)).add(row{c: a.c}) }
func (a row) at(s point) int64   { return a.x*s[0] + a.y*s[1] + a.c }

func linear(e *expr) (row, bool) {
	var r row
	switch e.op {
	case "num":
		r.c = e.value
	case "x":
		r.x = 1
	case "y":
		r.y = 1
	case "+", "-", "*":
		a, ok := linear(e.left)
		if !ok {
			return row{}, false
		}
		if e.right == nil {
			return a.scale(-1), true
		}
		b, ok := linear(e.right)
		if !ok {
			return row{}, false
		}
		switch e.op {
		case "+":
			r = a.add(b)
		case "-":
			r = a.add(b.scale(-1))
		case "*":
			if !e.left.variable {
				r = b.scale(a.c)
			} else if !e.right.variable {
				r = a.scale(b.c)
			} else {
				return row{}, false
			}
		}
	default:
		return row{}, false
	}
	return r, r.small()
}

type predicate []row

func constraints(e *expr) (predicate, bool) {
	if e.op == "∧" {
		a, ok := constraints(e.left)
		b, valid := constraints(e.right)
		return append(a, b...), ok && valid
	}
	switch e.op {
	case "≤", "≥", "<", ">", "=":
	default:
		return nil, false
	}
	a, ok := linear(e.left)
	b, valid := linear(e.right)
	r := a.add(b.scale(-1))
	if e.op == "≤" || e.op == "<" {
		r = r.scale(-1)
	}
	if e.op == "<" || e.op == ">" {
		r.c--
	}
	if !ok || !valid || !r.small() {
		return nil, false
	}
	if e.op == "=" {
		return predicate{r, r.scale(-1)}, true
	}
	return predicate{r}, true
}
func (q predicate) holds(s point) bool {
	for _, a := range q {
		if a.at(s) < 0 {
			return false
		}
	}
	return true
}
func det(a, b row) int64 { return a.x*b.y - a.y*b.x }

// Certify a target as a nonnegative rational combination of one or two
// hypotheses plus a nonnegative constant. A missing certificate is a miss.
func (q predicate) implies(t row) bool {
	if t.x == 0 && t.y == 0 {
		return t.c >= 0
	}
	for _, a := range q {
		if det(a, t) == 0 {
			d, n := a.x, t.x
			if d == 0 {
				d, n = a.y, t.y
			}
			if d < 0 {
				d, n = -d, -n
			}
			if d > 0 && n >= 0 && d*t.c >= n*a.c {
				return true
			}
		}
		for _, b := range q {
			d := det(a, b)
			if d <= 0 {
				continue
			}
			u, v := det(t, b), det(a, t)
			if u >= 0 && v >= 0 && d*t.c >= u*a.c+v*b.c {
				return true
			}
		}
	}
	return false
}
func (q predicate) inductive(p predicate, x, y row) bool {
	for _, r := range p {
		if !q.implies(r) {
			return false
		}
	}
	for _, r := range q {
		if !q.implies(r.after(x, y)) {
			return false
		}
	}
	return true
}
