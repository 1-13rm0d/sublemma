package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

const (
	maxCount = 1_000_000
	maxBits  = 65_536
	maxDepth = 128
)

type spec struct {
	id, mode, domain                    string
	step, target                        *expression
	initial, seeds                      []*big.Int
	minSeed, maxSeed                    *big.Int
	steps, maxSteps, maxBits, maxStates int
	maxTrace                            int
	sieve                               *sieveSpec
}

type expression struct {
	op   string
	args []*expression
	num  *big.Int
	lag  int
}

var (
	validID = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9_.-]{0,127}$`)
	decimal = regexp.MustCompile(`^-?(0|[1-9][0-9]*)$`)
)

// Read exactly one JSON value, rejecting duplicate keys before schema validation.
func decodeValue(d *json.Decoder, depth int) (any, error) {
	if depth > maxDepth {
		return nil, fmt.Errorf("JSON nesting exceeds %d", maxDepth)
	}
	token, err := d.Token()
	if err != nil {
		return nil, err
	}
	switch token {
	case json.Delim('{'):
		object := make(map[string]any)
		for d.More() {
			key, err := d.Token()
			if err != nil {
				return nil, err
			}
			name := key.(string)
			if _, exists := object[name]; exists {
				return nil, fmt.Errorf("duplicate field %q", name)
			}
			object[name], err = decodeValue(d, depth+1)
			if err != nil {
				return nil, err
			}
		}
		_, err = d.Token()
		return object, err
	case json.Delim('['):
		var array []any
		for d.More() {
			item, err := decodeValue(d, depth+1)
			if err != nil {
				return nil, err
			}
			array = append(array, item)
		}
		_, err = d.Token()
		return array, err
	default:
		return token, nil
	}
}

func fields(value any, names string) (map[string]any, error) {
	object, ok := value.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("expected an object")
	}
	var unknown []string
	for key := range object {
		if !slices.Contains(strings.Fields(names), key) {
			unknown = append(unknown, key)
		}
	}
	if len(unknown) != 0 {
		slices.Sort(unknown)
		return nil, fmt.Errorf("unknown field %q", unknown[0])
	}
	return object, nil
}

func count(value any, name string, min, max int) (int, error) {
	n, ok := value.(json.Number)
	if ok {
		if result, err := strconv.Atoi(string(n)); err == nil && result >= min && result <= max && string(n) != "-0" {
			return result, nil
		}
	}
	return 0, fmt.Errorf("%s must be a JSON integer in [%d, %d]", name, min, max)
}

func integer(value any, domain string) (*big.Int, error) {
	var raw string
	switch v := value.(type) {
	case string:
		raw = v
	case json.Number:
		raw = string(v)
	}
	// A hard limit bounds conversion independently of the caller's input byte cap.
	if len(raw) > 20_000 || !decimal.MatchString(raw) {
		return nil, fmt.Errorf("expected a decimal integer of at most 20000 characters")
	}
	n, _ := new(big.Int).SetString(raw, 10)
	if domain == "nat" && n.Sign() < 0 {
		return nil, fmt.Errorf("negative integer in nat domain")
	}
	return n, nil
}

func parseSpec(raw []byte) (*spec, error) {
	if !utf8.Valid(raw) {
		return nil, fmt.Errorf("spec is not valid UTF-8")
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	value, err := decodeValue(d, 0)
	if err != nil {
		return nil, err
	}
	if _, err := d.Token(); err != io.EOF {
		return nil, fmt.Errorf("expected exactly one JSON value")
	}
	obj, ok := value.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("expected an object")
	}
	s := &spec{maxTrace: 1024}
	s.id, _ = obj["id"].(string)
	s.mode, _ = obj["mode"].(string)
	s.domain, _ = obj["domain"].(string)
	if !validID.MatchString(s.id) || (s.domain != "nat" && s.domain != "int") {
		return nil, fmt.Errorf("expected a valid id and domain nat or int")
	}
	if s.mode == modeModularSieve {
		return parseModularSieveSpec(obj, s)
	}
	if _, err := fields(value, "id mode domain step target seeds steps max_steps max_bits max_states max_trace_len"); err != nil {
		return nil, err
	}
	for _, limit := range []struct {
		name     string
		dest     *int
		min, max int
	}{
		{"max_steps", &s.maxSteps, 1, maxCount},
		{"max_bits", &s.maxBits, 1, maxBits},
		{"max_states", &s.maxStates, 1, maxCount},
		{"max_trace_len", &s.maxTrace, 0, maxCount},
	} {
		value, present := obj[limit.name]
		if !present && limit.name == "max_trace_len" {
			continue
		}
		*limit.dest, err = count(value, limit.name, limit.min, limit.max)
		if err != nil {
			return nil, err
		}
	}

	step := obj["step"]
	if _, ok := step.(map[string]any); ok {
		rec, err := fields(step, "initial next")
		if err != nil {
			return nil, fmt.Errorf("step: %w", err)
		}
		initial, ok := rec["initial"].([]any)
		if !ok || len(initial) == 0 || len(initial) >= 32 {
			return nil, fmt.Errorf("step.initial must have 1 to 31 values")
		}
		for _, item := range initial {
			n, err := integer(item, s.domain)
			if err != nil {
				return nil, fmt.Errorf("step.initial: %w", err)
			}
			s.initial = append(s.initial, n)
		}
		step = rec["next"]
	}
	s.step, err = s.parseExpr(step, false)
	if err != nil {
		return nil, fmt.Errorf("step: %w", err)
	}
	_, hasTarget := obj["target"]
	_, hasSteps := obj["steps"]
	switch s.mode {
	case "fixed_steps":
		if hasTarget {
			return nil, fmt.Errorf("target is only valid in search modes")
		}
		s.steps, err = count(obj["steps"], "steps", 0, maxCount)
	case "reach_target", "cycle_avoid":
		if hasSteps {
			return nil, fmt.Errorf("steps is only valid in fixed_steps mode")
		}
		s.target, err = s.parseExpr(obj["target"], true)
	default:
		return nil, fmt.Errorf("expected mode reach_target, fixed_steps, or cycle_avoid")
	}
	if err != nil {
		return nil, err
	}
	return s, s.parseSeeds(obj["seeds"])
}

func (s *spec) parseSeeds(value any) error {
	if list, ok := value.([]any); ok {
		if len(list) == 0 || len(list) > maxCount {
			return fmt.Errorf("seeds must have 1 to %d entries", maxCount)
		}
		for _, item := range list {
			n, err := integer(item, s.domain)
			if err != nil {
				return fmt.Errorf("seeds: %w", err)
			}
			s.seeds = append(s.seeds, n)
		}
		slices.SortFunc(s.seeds, (*big.Int).Cmp)
		s.seeds = slices.CompactFunc(s.seeds, func(a, b *big.Int) bool { return a.Cmp(b) == 0 })
		return nil
	}
	r, err := fields(value, "min max")
	if err == nil {
		s.minSeed, err = integer(r["min"], s.domain)
	}
	if err == nil {
		s.maxSeed, err = integer(r["max"], s.domain)
	}
	if err != nil {
		return fmt.Errorf("seeds range: %w", err)
	}
	span := new(big.Int).Sub(s.maxSeed, s.minSeed)
	if span.Sign() < 0 || span.Cmp(big.NewInt(maxCount)) >= 0 {
		return fmt.Errorf("seeds range must have 1 to %d entries", maxCount)
	}
	return nil
}

func (s *spec) parseExpr(value any, predicate bool) (*expression, error) {
	if items, ok := value.([]any); ok {
		if len(items) == 0 {
			return nil, fmt.Errorf("empty expression")
		}
		op, _ := items[0].(string)
		var signature string
		switch op {
		case "+", "nat_sub", "int_sub", "-", "*", "div", "mod", "pow", "gcd",
			"digit_sum", "digit_prod", "digit_len", "reverse_digits":
			signature = "nn"
		case "isqrt", "smallest_prime_factor", "largest_prime_factor", "omega_distinct", "big_omega", "phi", "sigma1":
			signature = "n"
		case "if":
			signature = "pnn"
		case "=", "!=", "<", "<=", ">", ">=", "dvd":
			signature = "p:nn"
		case "prime", "composite", "is_square":
			signature = "p:n"
		case "and", "or":
			signature = "p:pp"
		case "not":
			signature = "p:p"
		default:
			return nil, fmt.Errorf("unknown operator %q", op)
		}
		args, isPredicate := strings.CutPrefix(signature, "p:")
		if predicate != isPredicate || len(items) != len(args)+1 {
			return nil, fmt.Errorf("wrong type or arity for %q", op)
		}
		if s.domain == "nat" && (op == "int_sub" || op == "-") {
			return nil, fmt.Errorf("%q requires int domain; use nat_sub for nat", op)
		}
		e := &expression{op: op}
		for i := range args {
			arg, err := s.parseExpr(items[i+1], args[i] == 'p')
			if err != nil {
				return nil, fmt.Errorf("%s argument %d: %w", op, i+1, err)
			}
			e.args = append(e.args, arg)
		}
		return e, nil
	}
	if predicate {
		if v, ok := value.(bool); ok {
			return &expression{op: strconv.FormatBool(v)}, nil
		}
		return nil, fmt.Errorf("expected a predicate")
	}
	if name, ok := value.(string); ok {
		if name == "x" {
			return &expression{op: "state"}, nil
		}
		if suffix, ok := strings.CutPrefix(name, "x"); ok {
			lag, err := strconv.Atoi(suffix)
			if err == nil && lag >= 0 && lag <= len(s.initial) && strconv.Itoa(lag) == suffix {
				return &expression{op: "state", lag: lag}, nil
			}
			return nil, fmt.Errorf("invalid lag %q", name)
		}
	}
	n, err := integer(value, s.domain)
	if err != nil {
		return nil, err
	}
	return &expression{op: "literal", num: n}, nil
}
