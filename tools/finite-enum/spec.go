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
	"unicode/utf8"
)

const (
	decisionCap = 1_000_000
	bitCap      = 4096
)

type spec struct {
	Mode          string               `json:"mode"`
	Vars          []json.RawMessage    `json:"vars"`
	WitnessVars   []json.RawMessage    `json:"witness_vars"`
	Predicate     json.RawMessage      `json:"predicate"`
	Tables        map[string][]integer `json:"tables"`
	MaxDecisions  int                  `json:"max_decisions"`
	MaxBits       int                  `json:"max_bits"`
	MaxWitnesses  *int                 `json:"max_witnesses"`
	ExpectedCount *int64               `json:"expected_count"`
	SetSystem     json.RawMessage      `json:"set_system"`
	RowChoices    json.RawMessage      `json:"row_choices"`

	outer, inner []domain
	predicate    *expression
	design       *design
	rowChoices   *rowChoicesSpec
}

type integer struct{ big.Int }

func (n *integer) UnmarshalJSON(raw []byte) error {
	if !integerLiteral.Match(raw) {
		return errors.New("expected a JSON integer")
	}
	// More than 1234 decimal digits cannot fit the absolute bit cap.
	// Keep an over-budget sentinel so parsing never builds an unbounded Int.
	if len(bytes.TrimPrefix(raw, []byte("-"))) > 1234 {
		n.SetBit(&n.Int, bitCap, 1)
	} else {
		n.SetString(string(raw), 10)
	}
	return nil
}

type domain struct {
	Name   string  `json:"name"`
	Kind   string  `json:"kind"`
	Size   int64   `json:"size"`
	Lo     *int64  `json:"lo"`
	Hi     *int64  `json:"hi"`
	Values []int64 `json:"values"`

	length int
}

var (
	identifier     = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]{0,63}$`)
	integerLiteral = regexp.MustCompile(`^-?(0|[1-9][0-9]*)$`)
)

// validateJSON examines tokens before decoding objects, preserving duplicate
// keys and rejecting nulls even inside arrays of scalar Go values.
func validateJSON(raw []byte) error {
	if !utf8.Valid(raw) {
		return errors.New("spec must be valid UTF-8")
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var read func(int) error
	read = func(depth int) error {
		if depth > 128 {
			return errors.New("JSON nesting exceeds 128")
		}
		token, err := d.Token()
		if err != nil {
			return err
		}
		switch token {
		case nil:
			return errors.New("null is not allowed")
		case json.Delim('{'):
			seen := map[string]bool{}
			for d.More() {
				key, err := d.Token()
				if err != nil {
					return err
				}
				name := key.(string)
				if seen[name] {
					return fmt.Errorf("duplicate key %q", name)
				}
				seen[name] = true
				if err := read(depth + 1); err != nil {
					return err
				}
			}
		case json.Delim('['):
			for d.More() {
				if err := read(depth + 1); err != nil {
					return err
				}
			}
		default:
			return nil
		}
		_, err = d.Token()
		return err
	}
	if err := read(0); err != nil {
		return err
	}
	if _, err := d.Token(); err != io.EOF {
		return errors.New("expected exactly one JSON value")
	}
	return nil
}

func object(raw []byte, target any, allowed ...string) (map[string]json.RawMessage, error) {
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(raw, &fields); err != nil {
		return nil, err
	}
	// Sort keys so diagnostics are deterministic when several fields are invalid.
	var keys []string
	for key := range fields {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	for _, key := range keys {
		if !slices.Contains(allowed, key) {
			return nil, fmt.Errorf("unknown or inapplicable field %q", key)
		}
	}
	return fields, json.Unmarshal(raw, target)
}

func parseSpec(raw []byte) (*spec, error) {
	if err := validateJSON(raw); err != nil {
		return nil, err
	}
	var header struct{ Mode string }
	if err := json.Unmarshal(raw, &header); err != nil {
		return nil, err
	}
	s := &spec{}
	fields := []string{"mode", "max_decisions", "max_bits"}
	switch header.Mode {
	case "forall_check":
		fields = append(fields, "vars", "predicate", "tables")
	case "forall_exists":
		fields = append(fields, "vars", "witness_vars", "predicate", "tables")
	case "count":
		fields = append(fields, "vars", "predicate", "tables", "expected_count", "max_witnesses")
	case "set_system":
		fields = append(fields, "set_system")
	case "row_choices":
		fields = append(fields, "row_choices")
	default:
		return nil, fmt.Errorf("unknown mode %q", header.Mode)
	}
	top, err := object(raw, s, fields...)
	if err != nil {
		return nil, err
	}
	if s.MaxDecisions < 1 || s.MaxDecisions > decisionCap || s.MaxBits < 1 || s.MaxBits > bitCap {
		return nil, fmt.Errorf("require max_decisions in 1..%d and max_bits in 1..%d", decisionCap, bitCap)
	}
	if s.Mode == "set_system" {
		d, err := parseDesign(s.SetSystem)
		s.design = d
		return s, err
	}
	if s.Mode == "row_choices" {
		if _, ok := top["row_choices"]; !ok {
			return nil, errors.New("row_choices mode requires row_choices")
		}
		s.rowChoices, err = parseRowChoices(s.RowChoices)
		return s, err
	}
	if s.MaxWitnesses != nil && (*s.MaxWitnesses < 0 || *s.MaxWitnesses > decisionCap) {
		return nil, fmt.Errorf("max_witnesses must be in 0..%d", decisionCap)
	}
	if s.ExpectedCount != nil && *s.ExpectedCount < 0 {
		return nil, errors.New("expected_count must be nonnegative")
	}
	if s.Vars == nil || (s.Mode == "forall_exists" && s.WitnessVars == nil) {
		return nil, errors.New("vars and, for forall_exists, witness_vars must be arrays")
	}
	if len(s.Vars)+len(s.WitnessVars) > 64 {
		return nil, errors.New("at most 64 variables are supported")
	}
	var tableNames []string
	for name := range s.Tables {
		tableNames = append(tableNames, name)
	}
	slices.Sort(tableNames)
	for _, name := range tableNames {
		if !identifier.MatchString(name) || len(s.Tables[name]) == 0 {
			return nil, fmt.Errorf("invalid or empty table %q", name)
		}
	}
	vars := map[string]variable{}
	s.outer, err = parseDomains(s.Vars, vars)
	if err != nil {
		return nil, err
	}
	s.inner, err = parseDomains(s.WitnessVars, vars)
	if err != nil {
		return nil, err
	}
	s.predicate, err = parseExpression(s.Predicate, vars, s.Tables)
	if err == nil && s.predicate.kind != boolean {
		err = errors.New("predicate must be Boolean")
	}
	return s, err
}

func parseDomains(raw []json.RawMessage, vars map[string]variable) ([]domain, error) {
	domains := make([]domain, 0, len(raw))
	for _, item := range raw {
		var d domain
		if err := json.Unmarshal(item, &d); err != nil {
			return nil, err
		}
		keys := []string{"name", "kind"}
		kind := number
		var size uint64
		switch d.Kind {
		case "fin", "zmod":
			keys = append(keys, "size")
			if d.Size <= 0 {
				return nil, fmt.Errorf("%s requires a positive size", d.Kind)
			}
			size = uint64(d.Size)
		case "icc":
			keys = append(keys, "lo", "hi")
			if d.Lo == nil || d.Hi == nil || *d.Lo > *d.Hi {
				return nil, errors.New("icc requires lo <= hi")
			}
			// Clamp before adding one so the full int64 interval cannot wrap.
			size = min(uint64(*d.Hi)-uint64(*d.Lo), decisionCap) + 1
		case "bool":
			size, kind = 2, boolean
		case "set":
			keys = append(keys, "values")
			slices.Sort(d.Values)
			for i := 1; i < len(d.Values); i++ {
				if d.Values[i-1] == d.Values[i] {
					return nil, errors.New("duplicate set value")
				}
			}
			size = uint64(len(d.Values))
		default:
			return nil, fmt.Errorf("unknown domain kind %q", d.Kind)
		}
		var checked domain
		if _, err := object(item, &checked, keys...); err != nil {
			return nil, err
		}
		if !identifier.MatchString(d.Name) || size == 0 {
			return nil, fmt.Errorf("invalid name or empty domain %q", d.Name)
		}
		if _, found := vars[d.Name]; found {
			return nil, fmt.Errorf("duplicate variable %q", d.Name)
		}
		d.length = int(min(size, decisionCap+1))
		vars[d.Name] = variable{len(vars), kind}
		domains = append(domains, d)
	}
	return domains, nil
}
