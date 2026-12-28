package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
)

// Spec is the parsed, validated input certificate for sos-cert.
type Spec struct {
	Mode          string
	TheoremName   string
	Variables     []string
	VarIndex      map[string]int
	Target        *Poly
	Bound         *big.Rat // boolean_sos lower bound (defaults to 0 in real_sos)
	IntegerTarget bool

	// real_sos optional multiplier
	Multiplier        *Poly // nil => constant 1
	MultiplierSquares []WeightedSquare
	ZeroSetPoints     [][]*big.Rat

	// squares (both modes)
	Squares []WeightedSquare

	// boolean_sos symmetry & constraints
	GroupGenerators       [][]int
	OrbitSquares          []WeightedSquare
	Constraints           []*Poly
	ConstraintMultipliers []*Poly
}

type WeightedSquare struct {
	Weight *big.Rat
	Poly   *Poly
}

var (
	sosTopLevelAllowed = []string{
		"mode", "theorem_name", "variables", "target", "squares",
		"bound", "integer_target", "multiplier", "multiplier_squares",
		"zero_set_points", "group_generators", "orbit_squares",
		"constraints", "constraint_multipliers",
	}
	sosRealOnlyFields = []string{
		"multiplier", "multiplier_squares", "zero_set_points",
	}
	sosBooleanOnlyFields = []string{
		"bound", "integer_target", "group_generators", "orbit_squares",
		"constraints", "constraint_multipliers",
	}
)

func expectObjectFields(val any, allowed ...string) (map[string]any, error) {
	obj, ok := val.(map[string]any)
	if !ok {
		return nil, errors.New("expected JSON object")
	}
	folded := make(map[string]any, len(obj))
	var unknown []string
	for k, v := range obj {
		low := strings.ToLower(k)
		if !slices.Contains(allowed, low) {
			unknown = append(unknown, k)
			continue
		}
		if _, dup := folded[low]; dup {
			return nil, fmt.Errorf("duplicate field %q", k)
		}
		folded[low] = v
	}
	if len(unknown) > 0 {
		slices.Sort(unknown)
		return nil, fmt.Errorf("unknown field %q", unknown[0])
	}
	return folded, nil
}

func parseNonNegInt(val any) (int, error) {
	num, ok := val.(json.Number)
	if !ok {
		return 0, fmt.Errorf("exponent must be a non-negative integer, got %T", val)
	}
	s := string(num)
	if s == "" || (len(s) > 1 && s[0] == '0') {
		return 0, fmt.Errorf("exponent must be a canonical non-negative integer, got %q", s)
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, fmt.Errorf("exponent must be a non-negative integer, got %q", s)
		}
	}
	e, err := strconv.Atoi(s)
	if err != nil {
		return 0, fmt.Errorf("invalid integer exponent %q: %w", s, err)
	}
	if e < 0 || e > maxDegree {
		return 0, fmt.Errorf("exponent %d out of range 0..%d", e, maxDegree)
	}
	return e, nil
}

func parsePoly(val any, varIndex map[string]int, nVars int) (*Poly, error) {
	arr, ok := val.([]any)
	if !ok {
		return nil, errors.New("polynomial must be a JSON array of terms")
	}
	p := newPoly(nVars)
	for i, item := range arr {
		termObj, err := expectObjectFields(item, "c", "e")
		if err != nil {
			return nil, fmt.Errorf("term %d: %w", i, err)
		}
		cVal, hasC := termObj["c"]
		if !hasC {
			return nil, fmt.Errorf("term %d: missing coefficient \"c\"", i)
		}
		c, err := certkit.ParseCanonicalRat(cVal, "c", maxRatDigits, maxRatBits)
		if err != nil {
			return nil, fmt.Errorf("term %d coefficient: %w", i, err)
		}
		exps := make([]int, nVars)
		if eVal, hasE := termObj["e"]; hasE {
			eMap, ok := eVal.(map[string]any)
			if !ok {
				return nil, fmt.Errorf("term %d \"e\" must be a JSON object", i)
			}
			for v, rawExp := range eMap {
				idx, ok := varIndex[v]
				if !ok {
					return nil, fmt.Errorf("term %d references unknown variable %q", i, v)
				}
				e, err := parseNonNegInt(rawExp)
				if err != nil {
					return nil, fmt.Errorf("term %d variable %q: %w", i, v, err)
				}
				exps[idx] = e
			}
		}
		if err := p.addTerm(exps, c); err != nil {
			return nil, fmt.Errorf("term %d: %w", i, err)
		}
	}
	return p, nil
}

func parseWeightedSquares(val any, varIndex map[string]int, nVars int, label string) ([]WeightedSquare, error) {
	arr, ok := val.([]any)
	if !ok {
		return nil, fmt.Errorf("%s must be a JSON array", label)
	}
	if len(arr) > maxSquares {
		return nil, fmt.Errorf("%s count %d exceeds cap %d", label, len(arr), maxSquares)
	}
	out := make([]WeightedSquare, 0, len(arr))
	for i, item := range arr {
		sqObj, err := expectObjectFields(item, "w", "p")
		if err != nil {
			return nil, fmt.Errorf("%s[%d]: %w", label, i, err)
		}
		wVal, hasW := sqObj["w"]
		if !hasW {
			return nil, fmt.Errorf("%s[%d] missing weight \"w\"", label, i)
		}
		w, err := certkit.ParseCanonicalRat(wVal, "w", maxRatDigits, maxRatBits)
		if err != nil {
			return nil, fmt.Errorf("%s[%d] weight: %w", label, i, err)
		}
		pVal, hasP := sqObj["p"]
		if !hasP {
			return nil, fmt.Errorf("%s[%d] missing \"p\"", label, i)
		}
		p, err := parsePoly(pVal, varIndex, nVars)
		if err != nil {
			return nil, fmt.Errorf("%s[%d] poly: %w", label, i, err)
		}
		out = append(out, WeightedSquare{Weight: w, Poly: p})
	}
	return out, nil
}

// ParseSpec strictly decodes and validates a JSON certificate spec.
func ParseSpec(data []byte) (*Spec, error) {
	if len(data) == 0 {
		return nil, errors.New("empty spec")
	}
	if len(data) > maxSpecBytes {
		return nil, fmt.Errorf("spec size %d exceeds limit %d", len(data), maxSpecBytes)
	}
	rawVal, err := certkit.DecodeJSONBytes(data, certkit.DecodeJSONOptions{
		MaxDepth:             64,
		CaseInsensitiveKeys:  true,
		RejectNull:           true,
		CaseSensitiveParents: map[string]bool{"e": true, "zero_set_points": true},
	})
	if err != nil {
		return nil, fmt.Errorf("decode spec: %w", err)
	}
	obj, err := expectObjectFields(rawVal, sosTopLevelAllowed...)
	if err != nil {
		return nil, fmt.Errorf("decode spec: %w", err)
	}

	modeVal, hasMode := obj["mode"]
	if !hasMode {
		return nil, errors.New("missing required field \"mode\"")
	}
	mode, ok := modeVal.(string)
	if !ok {
		return nil, errors.New("field \"mode\" must be a string")
	}
	if mode != "real_sos" && mode != "boolean_sos" {
		return nil, fmt.Errorf("unsupported mode %q (want real_sos or boolean_sos)", mode)
	}

	thmName := "sos_cert_nonneg"
	if thmVal, hasThm := obj["theorem_name"]; hasThm {
		s, ok := thmVal.(string)
		if !ok {
			return nil, errors.New("field \"theorem_name\" must be a string")
		}
		if err := validateSOSIdent(s, "theorem_name"); err != nil {
			return nil, err
		}
		thmName = s
	}

	varsVal, hasVars := obj["variables"]
	if !hasVars {
		return nil, errors.New("variables must be nonempty")
	}
	varsArr, ok := varsVal.([]any)
	if !ok {
		return nil, errors.New("field \"variables\" must be an array of strings")
	}
	if len(varsArr) == 0 {
		return nil, errors.New("variables must be nonempty")
	}
	if len(varsArr) > maxVars {
		return nil, fmt.Errorf("variable count %d exceeds cap %d", len(varsArr), maxVars)
	}

	// Reject variable names that shadow the emitted theorem or helper theorems.
	emittedDecls := map[string]bool{
		thmName:                    true,
		thmName + "_identity":      true,
		thmName + "_mult_identity": true,
		thmName + "_int":           true,
	}

	variables := make([]string, len(varsArr))
	varIndex := make(map[string]int, len(varsArr))
	for i, item := range varsArr {
		v, ok := item.(string)
		if !ok {
			return nil, fmt.Errorf("variables[%d] must be a string", i)
		}
		if err := validateSOSIdent(v, "variable"); err != nil {
			return nil, err
		}
		if emittedDecls[v] {
			return nil, fmt.Errorf("variable %q shadows emitted theorem declaration", v)
		}
		if _, dup := varIndex[v]; dup {
			return nil, fmt.Errorf("duplicate variable %q", v)
		}
		variables[i] = v
		varIndex[v] = i
	}

	targetVal, hasTarget := obj["target"]
	if !hasTarget {
		return nil, errors.New("missing required field \"target\"")
	}
	target, err := parsePoly(targetVal, varIndex, len(variables))
	if err != nil {
		return nil, fmt.Errorf("target: %w", err)
	}

	var squares []WeightedSquare
	if sqVal, hasSq := obj["squares"]; hasSq {
		squares, err = parseWeightedSquares(sqVal, varIndex, len(variables), "squares")
		if err != nil {
			return nil, err
		}
	}

	spec := &Spec{
		Mode:        mode,
		TheoremName: thmName,
		Variables:   variables,
		VarIndex:    varIndex,
		Target:      target,
		Squares:     squares,
	}

	switch mode {
	case "real_sos":
		for _, field := range sosBooleanOnlyFields {
			if _, present := obj[field]; present {
				return nil, fmt.Errorf("field %q is only valid in boolean_sos mode", field)
			}
		}
		if len(squares) == 0 {
			return nil, errors.New("real_sos requires at least one square")
		}
		if multVal, hasMult := obj["multiplier"]; hasMult {
			mult, err := parsePoly(multVal, varIndex, len(variables))
			if err != nil {
				return nil, fmt.Errorf("multiplier: %w", err)
			}
			spec.Multiplier = mult
		}
		if msVal, hasMS := obj["multiplier_squares"]; hasMS {
			ms, err := parseWeightedSquares(msVal, varIndex, len(variables), "multiplier_squares")
			if err != nil {
				return nil, err
			}
			spec.MultiplierSquares = ms
		}
		if zspVal, hasZSP := obj["zero_set_points"]; hasZSP {
			zspArr, ok := zspVal.([]any)
			if !ok {
				return nil, errors.New("field \"zero_set_points\" must be an array")
			}
			for i, ptItem := range zspArr {
				pt, ok := ptItem.(map[string]any)
				if !ok {
					return nil, fmt.Errorf("zero_set_points[%d] must be a JSON object", i)
				}
				if len(pt) != len(variables) {
					return nil, fmt.Errorf("zero_set_points[%d] must assign every variable (%d != %d)", i, len(pt), len(variables))
				}
				vals := make([]*big.Rat, len(variables))
				for v, rawVal := range pt {
					idx, ok := varIndex[v]
					if !ok {
						return nil, fmt.Errorf("zero_set_points[%d] unknown variable %q", i, v)
					}
					r, err := certkit.ParseCanonicalRat(rawVal, v, maxRatDigits, maxRatBits)
					if err != nil {
						return nil, fmt.Errorf("zero_set_points[%d][%s]: %w", i, v, err)
					}
					vals[idx] = r
				}
				spec.ZeroSetPoints = append(spec.ZeroSetPoints, vals)
			}
		}

	case "boolean_sos":
		for _, field := range sosRealOnlyFields {
			if _, present := obj[field]; present {
				return nil, fmt.Errorf("field %q is only valid in real_sos mode", field)
			}
		}
		boundVal, hasBound := obj["bound"]
		if !hasBound {
			return nil, errors.New("boolean_sos requires field \"bound\"")
		}
		bound, err := certkit.ParseCanonicalRat(boundVal, "bound", maxRatDigits, maxRatBits)
		if err != nil {
			return nil, fmt.Errorf("bound: %w", err)
		}
		spec.Bound = bound
		if itVal, hasIT := obj["integer_target"]; hasIT {
			b, ok := itVal.(bool)
			if !ok {
				return nil, errors.New("field \"integer_target\" must be a boolean")
			}
			spec.IntegerTarget = b
		}
		if ggVal, hasGG := obj["group_generators"]; hasGG {
			ggArr, ok := ggVal.([]any)
			if !ok {
				return nil, errors.New("field \"group_generators\" must be an array")
			}
			for gi, genItem := range ggArr {
				genArr, ok := genItem.([]any)
				if !ok {
					return nil, fmt.Errorf("group_generators[%d] must be an array of variable names", gi)
				}
				if len(genArr) != len(variables) {
					return nil, fmt.Errorf("group_generators[%d] length %d != %d variables", gi, len(genArr), len(variables))
				}
				perm := make([]int, len(variables))
				seen := make([]bool, len(variables))
				for j, vItem := range genArr {
					v, ok := vItem.(string)
					if !ok {
						return nil, fmt.Errorf("group_generators[%d][%d] must be a string", gi, j)
					}
					idx, ok := varIndex[v]
					if !ok {
						return nil, fmt.Errorf("group_generators[%d][%d] unknown variable %q", gi, j, v)
					}
					if seen[idx] {
						return nil, fmt.Errorf("group_generators[%d] is not a bijection (duplicate %q)", gi, v)
					}
					seen[idx] = true
					perm[j] = idx
				}
				spec.GroupGenerators = append(spec.GroupGenerators, perm)
			}
		}
		if osVal, hasOS := obj["orbit_squares"]; hasOS {
			osq, err := parseWeightedSquares(osVal, varIndex, len(variables), "orbit_squares")
			if err != nil {
				return nil, err
			}
			if len(osq) > 0 && len(spec.GroupGenerators) == 0 {
				return nil, errors.New("orbit_squares requires at least one group_generators entry")
			}
			spec.OrbitSquares = osq
		}
		if len(spec.Squares) == 0 && len(spec.OrbitSquares) == 0 {
			return nil, errors.New("boolean_sos requires at least one square or orbit_square")
		}
		var rawConstraints, rawMultipliers []any
		if cVal, hasC := obj["constraints"]; hasC {
			arr, ok := cVal.([]any)
			if !ok {
				return nil, errors.New("field \"constraints\" must be an array")
			}
			rawConstraints = arr
		}
		if cmVal, hasCM := obj["constraint_multipliers"]; hasCM {
			arr, ok := cmVal.([]any)
			if !ok {
				return nil, errors.New("field \"constraint_multipliers\" must be an array")
			}
			rawMultipliers = arr
		}
		if len(rawConstraints) != len(rawMultipliers) {
			return nil, fmt.Errorf("constraints (%d) and constraint_multipliers (%d) must have equal length", len(rawConstraints), len(rawMultipliers))
		}
		for ci := range rawConstraints {
			cPoly, err := parsePoly(rawConstraints[ci], varIndex, len(variables))
			if err != nil {
				return nil, fmt.Errorf("constraints[%d]: %w", ci, err)
			}
			mPoly, err := parsePoly(rawMultipliers[ci], varIndex, len(variables))
			if err != nil {
				return nil, fmt.Errorf("constraint_multipliers[%d]: %w", ci, err)
			}
			spec.Constraints = append(spec.Constraints, cPoly)
			spec.ConstraintMultipliers = append(spec.ConstraintMultipliers, mPoly)
		}
	}

	return spec, nil
}
