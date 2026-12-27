package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

type failure struct {
	code    int
	message string
}

func invalid(format string, args ...any) {
	panic(failure{2, fmt.Sprintf(format, args...)})
}

func budgetExceeded(limit string) {
	panic(failure{1, "budget_exceeded: " + limit})
}

func executionError(message string) {
	panic(failure{1, message})
}

type budget struct {
	dim, bits, terms, work int
}

func (b *budget) spend() {
	if b.work == 0 {
		budgetExceeded("operation limit")
	}
	b.work--
}

func (b *budget) integer(x *big.Int) *big.Int {
	if x.BitLen() > b.bits {
		budgetExceeded("max_bits")
	}
	return x
}

func (b *budget) rational(x *big.Rat) *big.Rat {
	b.integer(x.Num())
	b.integer(x.Denom())
	return x
}

type spec struct {
	mode        string
	b           budget
	a           matrix
	matrices    map[string]matrix
	lhs, rhs    *expr
	left, right radical
	relation    string
	vars        []string
	p, q        []term
}

type object map[string]any

// Decode tokens once to enforce exact key spelling and reject duplicate keys at
// every level, including keys whose JSON escapes decode to the same string.
func decodeValue(d *json.Decoder, depth int) any {
	if depth > 64 {
		invalid("JSON nesting exceeds 64")
	}
	t, err := d.Token()
	if err != nil {
		invalid("invalid JSON: %v", err)
	}
	switch t {
	case json.Delim('{'):
		m := object{}
		for d.More() {
			key, err := d.Token()
			if err != nil {
				invalid("invalid object key: %v", err)
			}
			name := key.(string)
			if _, exists := m[name]; exists {
				invalid("duplicate JSON key %q", name)
			}
			m[name] = decodeValue(d, depth+1)
		}
		requireEnd(d, '}')
		return m
	case json.Delim('['):
		out := []any{}
		for d.More() {
			out = append(out, decodeValue(d, depth+1))
		}
		requireEnd(d, ']')
		return out
	default:
		return t
	}
}

func requireEnd(d *json.Decoder, end json.Delim) {
	if t, err := d.Token(); err != nil || t != end {
		invalid("invalid JSON container")
	}
}

func fields(value any, required, optional string) object {
	m, ok := value.(object)
	if !ok {
		invalid("expected an object")
	}
	allowed := strings.Fields(required + " " + optional)
	for _, k := range keys(m) {
		if !slices.Contains(allowed, k) {
			invalid("unknown field %q", k)
		}
	}
	for _, k := range strings.Fields(required) {
		if m[k] == nil {
			invalid("missing or null field %q", k)
		}
	}
	for _, k := range strings.Fields(optional) {
		if v, exists := m[k]; exists && v == nil {
			invalid("null field %q", k)
		}
	}
	return m
}

func keys[V any, M ~map[string]V](m M) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func array(v any) []any {
	if a, ok := v.([]any); ok {
		return a
	}
	invalid("expected an array")
	return nil
}

func stringValue(v any) string {
	if s, ok := v.(string); ok {
		return s
	}
	invalid("expected a string")
	return ""
}

func natural(v any, maximum int) int {
	if n, ok := v.(json.Number); ok {
		i, err := strconv.Atoi(string(n))
		if err == nil && i >= 0 && i <= maximum && !strings.HasPrefix(string(n), "-") {
			return i
		}
	}
	invalid("expected an integer in [0, %d]", maximum)
	return 0
}

var (
	integerPattern  = regexp.MustCompile(`^-?[0-9]+$`)
	fractionPattern = regexp.MustCompile(`^[+-]?[0-9]+/[+-]?[0-9]+$`)
	namePattern     = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]{0,63}$`)
)

func number(v any, b *budget) *big.Rat {
	var text string
	switch v := v.(type) {
	case json.Number:
		text = string(v)
		if !integerPattern.MatchString(text) {
			invalid("entries must be integers or p/q strings")
		}
	case string:
		text = v
		if !fractionPattern.MatchString(text) {
			invalid("expected a p/q rational string")
		}
	default:
		invalid("expected an integer or p/q rational string")
	}
	numerator, denominator, fraction := strings.Cut(text, "/")
	if !fraction {
		denominator = "1"
	}
	if strings.TrimLeft(denominator, "+-0") == "" {
		invalid("zero denominator")
	}
	parse := func(digits string) *big.Int {
		negative := strings.HasPrefix(digits, "-")
		digits = strings.TrimLeft(digits, "+-0")
		if len(digits) > b.bits {
			budgetExceeded("max_bits")
		}
		z := new(big.Int)
		if digits != "" {
			z.SetString(digits, 10)
		}
		if negative {
			z.Neg(z)
		}
		return b.integer(z)
	}
	return new(big.Rat).SetFrac(parse(numerator), parse(denominator))
}

type radical struct {
	coeff, radicand *big.Rat
}

func parseRadical(v any, b *budget) radical {
	m := fields(v, "coeff radicand", "")
	a, rad := number(m["coeff"], b), number(m["radicand"], b)
	if rad.Sign() < 0 {
		invalid("negative radicand")
	}
	return radical{a, rad}
}

func parseMatrix(v any, square bool, b *budget) matrix {
	rows := array(v)
	if len(rows) == 0 {
		invalid("matrix must have at least one row")
	}
	width := len(array(rows[0]))
	if width == 0 {
		invalid("matrix must have at least one column")
	}
	for _, row := range rows {
		if len(array(row)) != width {
			invalid("matrix must be rectangular")
		}
	}
	if square && len(rows) != width {
		invalid("det requires a square matrix")
	}
	if len(rows) > b.dim || width > b.dim {
		budgetExceeded("max_dim")
	}
	a := newMatrix(len(rows), width)
	for i, row := range rows {
		for j, cell := range array(row) {
			a[i][j] = number(cell, b)
		}
	}
	return a
}

func parseSpec(raw []byte) spec {
	if !utf8.Valid(raw) {
		invalid("spec is not valid UTF-8")
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	root := decodeValue(d, 0)
	if _, err := d.Token(); !errors.Is(err, io.EOF) {
		invalid("expected a single JSON value")
	}
	m, ok := root.(object)
	if !ok {
		invalid("spec must be an object")
	}
	s := spec{mode: stringValue(m["mode"]), b: budget{dim: 64, bits: 4096, terms: 4096, work: 4_000_000}}
	limits := "max_dim max_bits max_terms"
	switch s.mode {
	case "det", "nullvec":
		fields(m, "mode matrix", limits)
	case "matrix_identity":
		fields(m, "mode matrices lhs rhs relation", limits)
	case "scalar_compare":
		// Validate the raw escapes and reject nulls without decoding numbers
		// into float64. Keep case folding away from user-defined matrix names.
		opts := strictjson.Options{MaxBytes: int64(len(raw)), RejectNulls: true}
		if err := strictjson.DecodeBytes(raw, &struct{}{}, opts); err != nil {
			invalid("invalid scalar comparison: %v", err)
		}
		fields(m, "mode lhs rhs relation", limits)
	case "poly_identity":
		fields(m, "mode variables lhs rhs", limits)
	default:
		invalid("unknown mode %q", s.mode)
	}
	for _, l := range []struct {
		name   string
		target *int
		max    int
	}{
		{"max_dim", &s.b.dim, 64}, {"max_bits", &s.b.bits, 16384}, {"max_terms", &s.b.terms, 16384},
	} {
		if v, ok := m[l.name]; ok {
			*l.target = natural(v, l.max)
			if *l.target == 0 {
				invalid("%s must be positive", l.name)
			}
		}
	}
	switch s.mode {
	case "det", "nullvec":
		s.a = parseMatrix(m["matrix"], s.mode == "det", &s.b)
	case "scalar_compare":
		s.relation = stringValue(m["relation"])
		switch s.relation {
		case "=", "!=", "<", "<=", ">", ">=":
		default:
			invalid("unknown relation %q", s.relation)
		}
		s.left = parseRadical(m["lhs"], &s.b)
		s.right = parseRadical(m["rhs"], &s.b)
	case "matrix_identity":
		s.relation = stringValue(m["relation"])
		switch s.relation {
		case "=", "!=", "<", "<=":
		default:
			invalid("unknown relation %q", s.relation)
		}
		named, ok := m["matrices"].(object)
		if !ok {
			invalid("matrices must be an object")
		}
		if len(named) > s.b.terms {
			budgetExceeded("max_terms")
		}
		s.matrices = make(map[string]matrix, len(named))
		for _, name := range keys(named) {
			if !namePattern.MatchString(name) {
				invalid("invalid matrix name %q", name)
			}
			s.matrices[name] = parseMatrix(named[name], false, &s.b)
		}
		s.lhs = parseExpr(m["lhs"], &s)
		s.rhs = parseExpr(m["rhs"], &s)
		if s.lhs.shape != s.rhs.shape || (s.lhs.shape.rows != 0 && (s.relation == "<" || s.relation == "<=")) {
			invalid("relation requires matching types and scalar operands for ordering")
		}
	case "poly_identity":
		vars := array(m["variables"])
		if len(vars) > s.b.dim {
			budgetExceeded("max_dim")
		}
		seen := map[string]bool{}
		for _, v := range vars {
			name := stringValue(v)
			if !namePattern.MatchString(name) || seen[name] {
				invalid("invalid or duplicate variable %q", name)
			}
			seen[name] = true
			s.vars = append(s.vars, name)
		}
		s.p = parseTerms(m["lhs"], len(vars), &s.b)
		s.q = parseTerms(m["rhs"], len(vars), &s.b)
	}
	return s
}
