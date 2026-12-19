package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"regexp"
)

const maxBitLimit = 1 << 20

var (
	identifier = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*$`)
	leanName   = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)
	problemID  = regexp.MustCompile(`^[A-Za-z0-9_][A-Za-z0-9_.-]{0,127}$`)
	decimal    = regexp.MustCompile(`^-?(0|[1-9][0-9]*)$`)
)

type theorem struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

type variable struct {
	Name         string            `json:"name"`
	Domain       string            `json:"domain"`
	Min          json.RawMessage   `json:"min"`
	Max          json.RawMessage   `json:"max"`
	Prime        bool              `json:"prime"`
	ModEq        []json.RawMessage `json:"mod_eq"`
	lo, hi       *big.Int
	mod, residue *big.Int
}

type rawSpec struct {
	ID        string                       `json:"id"`
	Mode      string                       `json:"mode"`
	Target    *theorem                     `json:"target_theorem"`
	Imports   []string                     `json:"imports"`
	Vars      []variable                   `json:"vars"`
	Tables    map[string][]json.RawMessage `json:"tables"`
	Guards    []json.RawMessage            `json:"guards"`
	Symmetry  []json.RawMessage            `json:"symmetry"`
	Predicate json.RawMessage              `json:"predicate"`
	MaxNodes  uint64                       `json:"max_nodes"`
	MaxBits   int                          `json:"max_bits"`
}

type spec struct {
	rawSpec
	guards, symmetry []*expr
	predicate        *expr
	tables           map[string][]*big.Int
}

type sortKind uint8

const (
	number sortKind = iota
	boolean
)

type expr struct {
	op    string
	val   *big.Int
	index int
	table string
	args  []*expr
}

type signature struct {
	in, out  sortKind
	min, max int
}

var operations = map[string]signature{
	"+": {number, number, 2, 2}, "nat_sub": {number, number, 2, 2},
	"int_sub": {number, number, 2, 2}, "-": {number, number, 2, 2},
	"*": {number, number, 2, 2}, "div": {number, number, 2, 2},
	"div_euclid": {number, number, 2, 2}, "div_trunc": {number, number, 2, 2},
	"mod": {number, number, 2, 2}, "mod_trunc": {number, number, 2, 2},
	"pow": {number, number, 2, 2}, "powmod": {number, number, 3, 3},
	"factorial": {number, number, 1, 1}, "gcd": {number, number, 2, 2},
	"lcm": {number, number, 2, 2}, "isqrt": {number, number, 1, 1},
	"=": {number, boolean, 2, 2}, "!=": {number, boolean, 2, 2},
	"<": {number, boolean, 2, 2}, "<=": {number, boolean, 2, 2},
	">": {number, boolean, 2, 2}, ">=": {number, boolean, 2, 2},
	"dvd": {number, boolean, 2, 2}, "prime": {number, boolean, 1, 1},
	"composite": {number, boolean, 1, 1}, "is_square": {number, boolean, 1, 1},
	"and": {boolean, boolean, 2, -1}, "or": {boolean, boolean, 2, -1},
	"not": {boolean, boolean, 1, 1}, "implies": {boolean, boolean, 2, 2},
	"lookup": {number, number, 1, 1},
}

// Check object keys before decoding into structs, where encoding/json would
// otherwise accept duplicate keys, null scalars and case-insensitive aliases.
func checkJSON(d *json.Decoder, depth int) error {
	if depth > 256 {
		return fmt.Errorf("JSON nesting exceeds 256")
	}
	t, err := d.Token()
	if err != nil {
		return err
	}
	switch t {
	case nil:
		return fmt.Errorf("null is not allowed")
	case json.Delim('{'), json.Delim('['):
		seen := map[string]bool{}
		for d.More() {
			if t == json.Delim('{') {
				k, err := d.Token()
				if err != nil {
					return err
				}
				key := k.(string)
				if seen[key] {
					return fmt.Errorf("duplicate field %q", key)
				}
				seen[key] = true
			}
			if err := checkJSON(d, depth+1); err != nil {
				return err
			}
		}
		_, err = d.Token()
	}
	return err
}

func decodeStrict(raw []byte, out any) error {
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	if err := checkJSON(d, 0); err != nil {
		return err
	}
	if _, err := d.Token(); err != io.EOF {
		return fmt.Errorf("expected exactly one JSON value")
	}
	d = json.NewDecoder(bytes.NewReader(raw))
	d.DisallowUnknownFields()
	return d.Decode(out)
}

func exactFields(raw json.RawMessage, allowed ...string) error {
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(raw, &fields); err != nil {
		return err
	}
	for key := range fields {
		valid := false
		for _, name := range allowed {
			valid = valid || key == name
		}
		if !valid {
			return fmt.Errorf("unknown field %q", key)
		}
	}
	return nil
}

func integer(raw json.RawMessage, bits int) (*big.Int, error) {
	s := string(raw)
	if len(raw) > 0 && raw[0] == '"' {
		if err := json.Unmarshal(raw, &s); err != nil {
			return nil, err
		}
	}
	// A decimal with over bits+1 characters cannot fit, even with a sign.
	if len(s) > bits+1 || !decimal.MatchString(s) {
		return nil, fmt.Errorf("expected a decimal integer within max_bits")
	}
	z, ok := new(big.Int).SetString(s, 10)
	if !ok || z.BitLen() > bits {
		return nil, fmt.Errorf("integer exceeds max_bits")
	}
	return z, nil
}

func parseSpec(raw []byte) (*spec, error) {
	s := &spec{tables: map[string][]*big.Int{}}
	if err := decodeStrict(raw, &s.rawSpec); err != nil {
		return nil, err
	}
	if err := exactFields(raw, "id", "mode", "target_theorem", "imports", "vars", "tables", "guards", "symmetry", "predicate", "max_nodes", "max_bits"); err != nil {
		return nil, err
	}
	if !problemID.MatchString(s.ID) || (s.Mode != "exists" && s.Mode != "forall_refute") {
		return nil, fmt.Errorf("expected a valid id and mode")
	}
	if s.MaxNodes == 0 || s.MaxBits < 1 || s.MaxBits > maxBitLimit {
		return nil, fmt.Errorf("max_nodes must be positive and max_bits in [1,%d]", maxBitLimit)
	}
	if len(s.Vars) == 0 || len(s.Vars) > 128 || s.Guards == nil || len(s.Predicate) == 0 {
		return nil, fmt.Errorf("expected 1 to 128 vars, a guards array, and a predicate")
	}
	var fields struct {
		Vars   []json.RawMessage `json:"vars"`
		Target json.RawMessage   `json:"target_theorem"`
	}
	if err := json.Unmarshal(raw, &fields); err != nil {
		return nil, err
	}
	if s.Target != nil {
		if err := exactFields(fields.Target, "name", "type"); err != nil {
			return nil, err
		}
		if !leanName.MatchString(s.Target.Name) || !validLeanType(s.Target.Type) {
			return nil, fmt.Errorf("target_theorem requires a Lean name and a single-line type")
		}
	}
	for _, imp := range s.Imports {
		if !leanName.MatchString(imp) {
			return nil, fmt.Errorf("invalid Lean import %q", imp)
		}
	}
	names := map[string]int{}
	for i := range s.Vars {
		v := &s.Vars[i]
		if err := exactFields(fields.Vars[i], "name", "domain", "min", "max", "prime", "mod_eq"); err != nil {
			return nil, err
		}
		_, duplicate := names[v.Name]
		if duplicate || !identifier.MatchString(v.Name) || (v.Domain != "nat" && v.Domain != "int") {
			return nil, fmt.Errorf("variable %d has invalid name or domain", i)
		}
		names[v.Name] = i
		var err error
		if v.lo, err = integer(v.Min, s.MaxBits); err != nil {
			return nil, fmt.Errorf("%s min: %w", v.Name, err)
		}
		if v.hi, err = integer(v.Max, s.MaxBits); err != nil {
			return nil, fmt.Errorf("%s max: %w", v.Name, err)
		}
		if v.lo.Cmp(v.hi) > 0 || (v.Domain == "nat" && v.lo.Sign() < 0) {
			return nil, fmt.Errorf("%s has an invalid interval", v.Name)
		}
		if v.ModEq == nil {
			continue
		}
		if len(v.ModEq) != 2 {
			return nil, fmt.Errorf("%s mod_eq requires [modulus, residue]", v.Name)
		}
		m, errM := integer(v.ModEq[0], s.MaxBits)
		r, errR := integer(v.ModEq[1], s.MaxBits)
		if errM != nil || errR != nil || m.Sign() <= 0 || r.Sign() < 0 || r.Cmp(m) >= 0 {
			return nil, fmt.Errorf("%s mod_eq requires modulus > 0 and 0 <= residue < modulus", v.Name)
		}
		v.mod, v.residue = m, r
	}
	for name, entries := range s.Tables {
		if !identifier.MatchString(name) || len(entries) == 0 || uint64(len(entries)) > s.MaxNodes {
			return nil, fmt.Errorf("invalid table %q", name)
		}
		values := make([]*big.Int, len(entries))
		for i, item := range entries {
			n, err := integer(item, s.MaxBits)
			if err != nil {
				return nil, fmt.Errorf("table %s[%d]: %w", name, i, err)
			}
			values[i] = n
		}
		s.tables[name] = values
	}
	left := s.MaxNodes
	parse := func(item json.RawMessage) (*expr, error) {
		return s.parseExpr(bytes.TrimSpace(item), boolean, names, &left)
	}
	for _, group := range []struct {
		label string
		items []json.RawMessage
		dest  *[]*expr
	}{{"guards", s.Guards, &s.guards}, {"symmetry", s.Symmetry, &s.symmetry}} {
		for i, item := range group.items {
			e, err := parse(item)
			if err != nil {
				return nil, fmt.Errorf("%s[%d]: %w", group.label, i, err)
			}
			*group.dest = append(*group.dest, e)
		}
	}
	var err error
	if s.predicate, err = parse(s.Predicate); err != nil {
		return nil, fmt.Errorf("predicate: %w", err)
	}
	return s, nil
}

func (s *spec) parseExpr(raw json.RawMessage, want sortKind, names map[string]int, remaining *uint64) (*expr, error) {
	if *remaining == 0 {
		return nil, fmt.Errorf("expression tree exceeds max_nodes")
	}
	*remaining--
	switch raw[0] {
	case '[':
		var parts []json.RawMessage
		if err := json.Unmarshal(raw, &parts); err != nil || len(parts) == 0 {
			return nil, fmt.Errorf("expected a nonempty operator array")
		}
		var op string
		if err := json.Unmarshal(parts[0], &op); err != nil {
			return nil, fmt.Errorf("expected an operator name")
		}
		sig, ok := operations[op]
		args := parts[1:]
		e := &expr{op: op}
		if op == "lookup" {
			if len(args) != 2 || json.Unmarshal(args[0], &e.table) != nil || s.tables[e.table] == nil {
				return nil, fmt.Errorf("lookup requires a defined table and an integer index")
			}
			args = args[1:]
		}
		if !ok || want != sig.out || len(args) < sig.min || (sig.max >= 0 && len(args) > sig.max) {
			return nil, fmt.Errorf("unknown operator, wrong arity or wrong result type for %q", op)
		}
		for _, arg := range args {
			child, err := s.parseExpr(arg, sig.in, names, remaining)
			if err != nil {
				return nil, fmt.Errorf("%s: %w", op, err)
			}
			e.args = append(e.args, child)
		}
		return e, nil
	case '"':
		var token string
		if err := json.Unmarshal(raw, &token); err != nil {
			return nil, err
		}
		if i, ok := names[token]; ok && want == number {
			return &expr{op: "var", index: i}, nil
		}
	case 't', 'f':
		if want == boolean {
			return &expr{op: string(raw)}, nil
		}
	}
	if want == number {
		n, err := integer(raw, s.MaxBits)
		if err != nil {
			return nil, err
		}
		return &expr{op: "literal", val: n}, nil
	}
	return nil, fmt.Errorf("expected a boolean expression")
}
