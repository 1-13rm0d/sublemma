package main

import (
	"errors"
	"fmt"
	"math/big"
	"regexp"
	"strings"
)

const (
	maxVars        = 2048
	maxConstraints = 10000
	maxRatLen      = 256
)

var (
	ratRE       = regexp.MustCompile(`^-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?$`)
	leanIdentRE = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)
)

// Constraint represents one linear constraint in the original problem.
type Constraint struct {
	Label  string   `json:"label,omitempty"`
	Kind   string   `json:"kind"`   // "le", "ge", or "eq"
	Coeffs []string `json:"coeffs"` // exact rational strings, length == num_vars
	RHS    string   `json:"rhs"`    // exact rational string
}

// Spec describes an exact rational Farkas or LP certificate.
type Spec struct {
	Mode        string       `json:"mode"` // infeasible, bound, optimal, or tdi
	Primal      []string     `json:"primal,omitempty"`
	NumVars     int          `json:"num_vars"`
	NonnegVars  bool         `json:"nonneg_vars,omitempty"` // if true, assumes x_j >= 0 for all j
	Constraints []Constraint `json:"constraints"`
	Multipliers []string     `json:"multipliers"`         // one exact rational string per constraint
	Objective   []string     `json:"objective,omitempty"` // required for bound, optimal, and tdi
	Sense       string       `json:"sense,omitempty"`     // "ub" (c.x <= bound) or "lb" (c.x >= bound)
	Bound       string       `json:"bound,omitempty"`     // required for bound, optimal, and tdi
	Namespace   string       `json:"namespace,omitempty"`
	Theorem     string       `json:"theorem,omitempty"`
}

// normRow is a constraint normalized to a . x <= b (or a . x == b for eq) with multiplier y >= 0.
type normRow struct {
	Label  string
	Kind   string // "le" or "eq"
	Coeffs []*big.Rat
	RHS    *big.Rat
	Y      *big.Rat
}

// Result summarizes a verified Farkas or LP certificate.
type Result struct {
	OK                bool     `json:"ok"`
	Multipliers       []string `json:"multipliers,omitempty"`
	IntegralDual      bool     `json:"integral_dual,omitempty"`
	ReductionReverted bool     `json:"reduction_reverted,omitempty"`
	Mode              string   `json:"mode"`
	NumVars           int      `json:"num_vars"`
	NumRows           int      `json:"num_constraints"`
	ActiveRows        int      `json:"active_constraints"`
	NonnegVars        bool     `json:"nonneg_vars"`
	Sense             string   `json:"sense,omitempty"`
	CombinedRHS       string   `json:"combined_rhs"`
	TargetBound       string   `json:"target_bound,omitempty"`
	ResidualSum       []string `json:"combined_coeffs"`
	Namespace         string   `json:"namespace"`
	Theorem           string   `json:"theorem"`
	EmittedPath       string   `json:"emitted_path,omitempty"`
	EmittedBytes      int      `json:"emitted_bytes,omitempty"`
}

// VerifiedCert retains the normalized exact rows for Lean 4 emission.
type VerifiedCert struct {
	Spec      Spec
	Primal    []*big.Rat
	Rows      []normRow
	CombRHS   *big.Rat
	CombCoeff []*big.Rat
	Objective []*big.Rat
	BoundRat  *big.Rat
	Result    Result
}

func parseStrictRat(s string) (*big.Rat, error) {
	if len(s) == 0 || len(s) > maxRatLen {
		return nil, fmt.Errorf("invalid rational length %d", len(s))
	}
	if !ratRE.MatchString(s) {
		return nil, fmt.Errorf("invalid exact rational %q (expected canonical integer or p/q with q>0)", s)
	}
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		return nil, fmt.Errorf("failed to parse rational %q", s)
	}
	return r, nil
}

func negRat(r *big.Rat) *big.Rat {
	return new(big.Rat).Neg(r)
}

func cloneRat(r *big.Rat) *big.Rat {
	return new(big.Rat).Set(r)
}

func formatRat(r *big.Rat) string {
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

// Verify checks the entire rational certificate fail-closed using exact big.Rat arithmetic.
func Verify(spec Spec) (*VerifiedCert, error) {
	return verify(spec, false, false)
}

func verify(spec Spec, integral, reduce bool) (*VerifiedCert, error) {
	optimal := spec.Mode == "optimal" || spec.Mode == "tdi"
	if !optimal && (integral || reduce || spec.Primal != nil) {
		return nil, errors.New("primal and dual options require optimal or tdi mode")
	}
	if !optimal && spec.Mode != "infeasible" && spec.Mode != "bound" {
		return nil, fmt.Errorf("invalid mode %q (want infeasible, bound, optimal or tdi)", spec.Mode)
	}
	if spec.NumVars <= 0 || spec.NumVars > maxVars {
		return nil, fmt.Errorf("num_vars=%d out of range [1, %d]", spec.NumVars, maxVars)
	}
	if len(spec.Constraints) == 0 || len(spec.Constraints) > maxConstraints {
		return nil, fmt.Errorf("constraints count %d out of range [1, %d]", len(spec.Constraints), maxConstraints)
	}
	if len(spec.Multipliers) != len(spec.Constraints) {
		return nil, fmt.Errorf("multipliers length %d != constraints length %d", len(spec.Multipliers), len(spec.Constraints))
	}
	if spec.Namespace == "" {
		spec.Namespace = "FarkasCert"
	}
	if !leanIdentRE.MatchString(spec.Namespace) {
		return nil, fmt.Errorf("invalid Lean namespace %q", spec.Namespace)
	}
	if spec.Theorem == "" {
		spec.Theorem = spec.Mode + "_cert"
	}
	if optimal && spec.Theorem == "optimal_upper_bound" {
		return nil, errors.New("optimal_upper_bound is reserved for the universal theorem")
	}
	if !leanIdentRE.MatchString(spec.Theorem) || strings.Contains(spec.Theorem, ".") {
		return nil, fmt.Errorf("invalid Lean theorem name %q (must be a single identifier)", spec.Theorem)
	}

	var obj []*big.Rat
	var boundRat *big.Rat
	if spec.Mode == "bound" {
		if spec.Sense != "ub" && spec.Sense != "lb" {
			return nil, fmt.Errorf("invalid sense %q for mode=bound (want \"ub\" or \"lb\")", spec.Sense)
		}
		if len(spec.Objective) != spec.NumVars {
			return nil, fmt.Errorf("objective length %d != num_vars %d", len(spec.Objective), spec.NumVars)
		}
		obj = make([]*big.Rat, spec.NumVars)
		for j, s := range spec.Objective {
			r, err := parseStrictRat(s)
			if err != nil {
				return nil, fmt.Errorf("objective[%d]: %w", j, err)
			}
			obj[j] = r
		}
		var err error
		boundRat, err = parseStrictRat(spec.Bound)
		if err != nil {
			return nil, fmt.Errorf("bound: %w", err)
		}
	}

	rows := make([]normRow, len(spec.Constraints))

	for i, c := range spec.Constraints {
		if len(c.Coeffs) != spec.NumVars {
			return nil, fmt.Errorf("constraint[%d].coeffs length %d != num_vars %d", i, len(c.Coeffs), spec.NumVars)
		}
		rhs, err := parseStrictRat(c.RHS)
		if err != nil {
			return nil, fmt.Errorf("constraint[%d].rhs: %w", i, err)
		}
		y, err := parseStrictRat(spec.Multipliers[i])
		if err != nil {
			return nil, fmt.Errorf("multipliers[%d]: %w", i, err)
		}
		coeffs := make([]*big.Rat, spec.NumVars)
		for j, s := range c.Coeffs {
			r, err := parseStrictRat(s)
			if err != nil {
				return nil, fmt.Errorf("constraint[%d].coeffs[%d]: %w", i, j, err)
			}
			coeffs[j] = r
		}

		var nr normRow
		nr.Label = c.Label
		switch c.Kind {
		case "le":
			if y.Sign() < 0 {
				return nil, fmt.Errorf("constraint[%d] (le) requires non-negative multiplier, got %s", i, formatRat(y))
			}
			nr.Kind = "le"
			nr.Coeffs = coeffs
			nr.RHS = rhs
			nr.Y = y
		case "ge":
			if y.Sign() > 0 {
				return nil, fmt.Errorf("constraint[%d] (ge) requires non-positive multiplier, got %s", i, formatRat(y))
			}
			// Flip -a.x <= -b with multiplier -y >= 0.
			nr.Kind = "le"
			nr.Coeffs = make([]*big.Rat, spec.NumVars)
			for j := range coeffs {
				nr.Coeffs[j] = negRat(coeffs[j])
			}
			nr.RHS = negRat(rhs)
			nr.Y = negRat(y)
		case "eq":
			nr.Kind = "eq"
			if y.Sign() < 0 {
				nr.Coeffs = make([]*big.Rat, spec.NumVars)
				for j := range coeffs {
					nr.Coeffs[j] = negRat(coeffs[j])
				}
				nr.RHS = negRat(rhs)
				nr.Y = negRat(y)
			} else {
				nr.Coeffs = coeffs
				nr.RHS = rhs
				nr.Y = y
			}
		default:
			return nil, fmt.Errorf("constraint[%d].kind %q invalid (want \"le\", \"ge\", or \"eq\")", i, c.Kind)
		}

		rows[i] = nr
	}

	combCoeff, combRHS, active := combine(rows, spec.NumVars)
	if optimal {
		return verifyOptimal(spec, rows, combCoeff, combRHS, active, integral || spec.Mode == "tdi", reduce)
	}
	if active == 0 {
		return nil, errors.New("certificate has no non-zero multipliers")
	}

	switch spec.Mode {
	case "infeasible":
		for j, coef := range combCoeff {
			if spec.NonnegVars {
				// For x >= 0, (combCoeff . x) <= combRHS is impossible whenever combCoeff >= 0 and combRHS < 0.
				if coef.Sign() < 0 {
					return nil, fmt.Errorf("infeasible check failed: combined coeff[%d] = %s < 0 (must be >= 0 when nonneg_vars=true)", j, formatRat(coef))
				}
			} else {
				if coef.Sign() != 0 {
					return nil, fmt.Errorf("infeasible check failed: combined coeff[%d] = %s != 0", j, formatRat(coef))
				}
			}
		}
		if combRHS.Sign() >= 0 {
			return nil, fmt.Errorf("infeasible check failed: combined rhs = %s >= 0 (must be < 0)", formatRat(combRHS))
		}

	case "bound":
		if spec.Sense == "ub" {
			// Want combCoeff . x <= combRHS to imply obj . x <= bound.
			for j := 0; j < spec.NumVars; j++ {
				if spec.NonnegVars {
					if combCoeff[j].Cmp(obj[j]) < 0 {
						return nil, fmt.Errorf("ub check failed: combined coeff[%d]=%s < obj[%d]=%s", j, formatRat(combCoeff[j]), j, formatRat(obj[j]))
					}
				} else {
					if combCoeff[j].Cmp(obj[j]) != 0 {
						return nil, fmt.Errorf("ub check failed: combined coeff[%d]=%s != obj[%d]=%s", j, formatRat(combCoeff[j]), j, formatRat(obj[j]))
					}
				}
			}
			if combRHS.Cmp(boundRat) > 0 {
				return nil, fmt.Errorf("ub check failed: combined rhs=%s > bound=%s", formatRat(combRHS), formatRat(boundRat))
			}
		} else {
			// Sense == "lb": combined rows in <= form satisfy (-combCoeff).x >= -combRHS.
			// Want (-combCoeff).x >= -combRHS to imply obj.x >= bound.
			for j := 0; j < spec.NumVars; j++ {
				negC := negRat(combCoeff[j])
				if spec.NonnegVars {
					if negC.Cmp(obj[j]) > 0 {
						return nil, fmt.Errorf("lb check failed: -combined coeff[%d]=%s > obj[%d]=%s", j, formatRat(negC), j, formatRat(obj[j]))
					}
				} else {
					if negC.Cmp(obj[j]) != 0 {
						return nil, fmt.Errorf("lb check failed: -combined coeff[%d]=%s != obj[%d]=%s", j, formatRat(negC), j, formatRat(obj[j]))
					}
				}
			}
			negRHS := negRat(combRHS)
			if negRHS.Cmp(boundRat) < 0 {
				return nil, fmt.Errorf("lb check failed: -combined rhs=%s < bound=%s", formatRat(negRHS), formatRat(boundRat))
			}
		}
	}

	coeffStrs := make([]string, spec.NumVars)
	for j, r := range combCoeff {
		coeffStrs[j] = formatRat(r)
	}
	res := Result{
		OK:          true,
		Mode:        spec.Mode,
		NumVars:     spec.NumVars,
		NumRows:     len(spec.Constraints),
		ActiveRows:  active,
		NonnegVars:  spec.NonnegVars,
		Sense:       spec.Sense,
		CombinedRHS: formatRat(combRHS),
		ResidualSum: coeffStrs,
		Namespace:   spec.Namespace,
		Theorem:     spec.Theorem,
	}
	if boundRat != nil {
		res.TargetBound = formatRat(boundRat)
	}
	return &VerifiedCert{
		Spec:      spec,
		Rows:      rows,
		CombRHS:   cloneRat(combRHS),
		CombCoeff: combCoeff,
		Objective: obj,
		BoundRat:  boundRat,
		Result:    res,
	}, nil
}

// combine computes the exact normal and RHS of the weighted system.
func combine(rows []normRow, n int) ([]*big.Rat, *big.Rat, int) {
	coeff := make([]*big.Rat, n)
	for j := range coeff {
		coeff[j] = new(big.Rat)
	}
	rhs := new(big.Rat)
	active := 0
	for _, r := range rows {
		if r.Y.Sign() == 0 {
			continue
		}
		active++
		for j, x := range r.Coeffs {
			coeff[j].Add(coeff[j], new(big.Rat).Mul(r.Y, x))
		}
		rhs.Add(rhs, new(big.Rat).Mul(r.Y, r.RHS))
	}
	return coeff, rhs, active
}
