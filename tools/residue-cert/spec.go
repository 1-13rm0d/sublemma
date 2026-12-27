package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"strings"
	"unicode/utf8"
)

const (
	maxTable          = 100_000
	maxVariables      = 16
	maxExprNodes      = 256
	maxIntegerBits    = 4096
	maxEvaluationWork = 2_000_000
	maxRangeEnd       = 1_000_000
)

var errBudget = errors.New("budget_exceeded")

type inputError struct{ error }

func invalid(format string, args ...any) error {
	return inputError{fmt.Errorf(format, args...)}
}

func budget(resource string) error { return fmt.Errorf("%w: %s", errBudget, resource) }

type congruence struct {
	Residue *big.Int `json:"residue"`
	Modulus *big.Int `json:"modulus"`
}

type coveringSpec struct {
	Mode           string       `json:"mode"`
	Classes        []congruence `json:"classes"`
	DistinctModuli bool         `json:"distinct_moduli"`
	OddModuli      bool         `json:"odd_moduli"`
	MinModulus     *big.Int     `json:"min_modulus"`
	MaxLCM         *big.Int     `json:"max_lcm"`
}

type variable struct {
	Name           string     `json:"name"`
	Residues       []*big.Int `json:"residues"`
	DivisibleBy    []*big.Int `json:"divisible_by"`
	NotDivisibleBy []*big.Int `json:"not_divisible_by"`
}

type expression struct {
	Op    string       `json:"op"`
	Value *big.Int     `json:"value"`
	Name  *string      `json:"name"`
	Args  []expression `json:"args"`
	slot  int
}

type predicate struct {
	Op       string     `json:"op"`
	Residues []*big.Int `json:"residues"`
}

type obstructionSpec struct {
	Mode           string     `json:"mode"`
	Modulus        int64      `json:"modulus"`
	MaxModulus     int64      `json:"max_modulus"`
	MaxAssignments *int64     `json:"max_assignments"`
	Variables      []variable `json:"variables"`
	Expression     expression `json:"expression"`
	Targets        []*big.Int `json:"targets"`
	Predicate      *predicate `json:"predicate"`
}

type searchObstructionSpec struct {
	Mode           string     `json:"mode"`
	MinModulus     *int64     `json:"min_modulus"`
	MaxModulus     int64      `json:"max_modulus"`
	MaxAssignments *int64     `json:"max_assignments"`
	Variables      []variable `json:"variables"`
	Expression     expression `json:"expression"`
	Targets        []*big.Int `json:"targets"`
	Predicate      *predicate `json:"predicate"`
}

type candidateRange struct {
	Min int64 `json:"min"`
	Max int64 `json:"max"`
}

type powerSpec struct {
	Mode           string          `json:"mode"`
	Base           *big.Int        `json:"base"`
	Exponent       *big.Int        `json:"exponent"`
	ExponentOffset *big.Int        `json:"exponent_offset"`
	Lift           *int64          `json:"lift"`
	Target         *big.Int        `json:"target"`
	Candidates     []*big.Int      `json:"candidates"`
	Range          *candidateRange `json:"range"`
	Filter         string          `json:"filter"`
}

func parseSpec(raw []byte) (any, error) {
	if !utf8.Valid(raw) {
		return nil, invalid("spec is not UTF-8")
	}
	scanner := json.NewDecoder(bytes.NewReader(raw))
	scanner.UseNumber()
	if err := scanJSON(scanner, 0); err != nil {
		return nil, invalid("spec: %v", err)
	}
	if _, err := scanner.Token(); err != io.EOF {
		return nil, invalid("spec must contain a single object")
	}
	var head struct {
		Mode string `json:"mode"`
	}
	if err := json.Unmarshal(raw, &head); err != nil {
		return nil, invalid("spec: %v", err)
	}
	var spec any
	switch head.Mode {
	case "covering":
		spec = new(coveringSpec)
	case "obstruction":
		spec = new(obstructionSpec)
	case "search_obstruction":
		spec = new(searchObstructionSpec)
	case "power_lift":
		spec = new(powerSpec)
	case "order":
		spec = new(orderSpec)
	default:
		return nil, invalid("mode must be covering, obstruction, search_obstruction, power_lift or order")
	}
	decoder := json.NewDecoder(bytes.NewReader(raw))
	decoder.DisallowUnknownFields()
	if err := decoder.Decode(spec); err != nil {
		return nil, invalid("spec: %v", err)
	}
	return spec, nil
}

// encoding/json accepts duplicate fields, folded field names, and null for
// scalars. Walk the tokens first so each typed field has one spelling and value.
func scanJSON(d *json.Decoder, depth int) error {
	if depth > 64 {
		return errors.New("JSON nesting exceeds 64")
	}
	token, err := d.Token()
	if err != nil {
		return err
	}
	switch token {
	case nil:
		return errors.New("null values are invalid")
	case json.Delim('{'):
		seen := make(map[string]bool)
		for d.More() {
			keyToken, err := d.Token()
			if err != nil {
				return err
			}
			key := keyToken.(string)
			if strings.IndexFunc(key, func(r rune) bool {
				return r != '_' && (r < 'a' || r > 'z')
			}) >= 0 {
				return fmt.Errorf("invalid field name %q", key)
			}
			if seen[key] {
				return fmt.Errorf("duplicate field %q", key)
			}
			seen[key] = true
			if err := scanJSON(d, depth+1); err != nil {
				return err
			}
		}
	case json.Delim('['):
		for d.More() {
			if err := scanJSON(d, depth+1); err != nil {
				return err
			}
		}
	default:
		return nil
	}
	_, err = d.Token()
	return err
}

func canonical(n *big.Int, modulus int64) int {
	return int(new(big.Int).Mod(n, big.NewInt(modulus)).Int64())
}

func checkInteger(n *big.Int, field string) error {
	if n == nil {
		return invalid("%s is required", field)
	}
	if n.BitLen() > maxIntegerBits {
		return budget(field + " integer size")
	}
	return nil
}
