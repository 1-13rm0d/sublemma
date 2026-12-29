package main

import (
	"encoding/json"
	"math/big"
	"regexp"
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
func order(v any) bool {
	require(v == "lex" || v == "grevlex", "invalid order")
	return v == "lex"
}

var numerator = regexp.MustCompile("^-?[1-9][0-9]*$")
var denominator = regexp.MustCompile("^[1-9][0-9]*$")

func (r *ring) parse(v any) poly {
	p := poly{}
	var prev mon
	for _, raw := range array(v, maxTerms) {
		o, _ := raw.(object)
		keys(o, "exp", "num", "den")
		e := array(o["exp"], r.n)
		require(len(e) == r.n, "exponent width")
		var a mon
		for i, x := range e {
			val := unsigned(x, maxDegree)
			if val < 0 || val > maxDegree {
				panic(failure("degree limit"))
			}
			a[i] = uint16(val)
		}
		require(degree(a) <= maxDegree && (len(p) == 0 || r.cmp(prev, a) > 0), "degree limit or noncanonical order")
		prev = a
		n, _ := o["num"].(string)
		d, _ := o["den"].(string)
		if r.binary {
			require(n == "1" && d == "1", "invalid F2 coefficient")
			p[a] = r.one()
			continue
		}
		require(len(n) <= maxBits && len(d) <= maxBits && numerator.MatchString(n) && denominator.MatchString(d), "invalid fraction")
		q, ok := new(big.Rat).SetString(n + "/" + d)
		require(ok && q.Num().String() == n && q.Denom().String() == d, "unreduced fraction")
		p[a] = rational(q)
	}
	return p
}
func (r *ring) list(v any) []poly {
	a := array(v, maxRows)
	out := make([]poly, len(a))
	for i, x := range a {
		out[i] = r.parse(x)
	}
	return out
}
func (r *ring) encode(p poly) []any {
	out := make([]any, 0, len(p))
	for _, a := range r.keys(p) {
		n, d := "1", "1"
		if q := p[a].q; q != nil {
			n, d = q.Num().String(), q.Denom().String()
		}
		// Lower bound on encoded size before retaining more term objects.
		r.outputBytes += len(n) + len(d) + 28 + 2*r.n
		require(r.outputBytes <= maxBytes, "output size limit")
		out = append(out, object{"exp": a[:r.n], "num": n, "den": d})
	}
	return out
}
func (r *ring) encodeRow(row []poly) []any {
	out := make([]any, len(row))
	for i, p := range row {
		out[i] = r.encode(p)
	}
	return out
}
