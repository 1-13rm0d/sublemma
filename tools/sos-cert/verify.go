package main

import (
	"fmt"
	"math/big"
	"strings"
)

const maxExpandedSquares = 4096

// Result summarizes an exact rational SOS verification.
type Result struct {
	OK              bool             `json:"ok"`
	Mode            string           `json:"mode"`
	TheoremName     string           `json:"theorem_name"`
	InputSHA256     string           `json:"input_sha256"`
	CertBytes       int              `json:"cert_bytes"`
	SquareCount     int              `json:"square_count"`
	ExpandedSquares int              `json:"expanded_squares,omitempty"`
	GroupSize       int              `json:"group_size,omitempty"`
	Bound           string           `json:"bound,omitempty"`
	CeilBound       string           `json:"ceil_bound,omitempty"`
	Reason          string           `json:"reason,omitempty"`
	Detail          string           `json:"detail,omitempty"`
	ExpandedAll     []WeightedSquare `json:"-"`
	MultiplierKind  string           `json:"-"` // "one", "pos_const", "origin_sos", "general_sos"
	BoolCofactors   []*Poly          `json:"-"` // boolean_sos: exact cofactors q_k for sum q_k*(x_k^2 - x_k)
}

// Verify runs the exact rational verifier for spec.
func Verify(spec *Spec, rawBytes []byte, shaHex string) Result {
	res := Result{
		Mode:        spec.Mode,
		TheoremName: spec.TheoremName,
		InputSHA256: shaHex,
		CertBytes:   len(rawBytes),
	}
	switch spec.Mode {
	case "real_sos":
		return verifyRealSOS(spec, res)
	case "boolean_sos":
		return verifyBooleanSOS(spec, res)
	default:
		res.Reason = "unsupported_mode"
		res.Detail = fmt.Sprintf("unsupported mode %q", spec.Mode)
		return res
	}
}

func verifyRealSOS(spec *Spec, res Result) Result {
	nVars := len(spec.Variables)
	res.SquareCount = len(spec.Squares)

	// 1. Validate all SOS square weights >= 0.
	for i, sq := range spec.Squares {
		if sq.Weight.Sign() < 0 {
			res.Reason = "negative_weight"
			res.Detail = fmt.Sprintf("squares[%d] weight %s < 0", i, formatRat(sq.Weight))
			return res
		}
	}

	// 2. Validate multiplier (default 1).
	mult := spec.Multiplier
	isConstMult := mult == nil
	if mult == nil {
		mult = constPoly(nVars, big.NewRat(1, 1))
		res.MultiplierKind = "one"
	} else if c, isConst := mult.IsConstant(); isConst {
		isConstMult = true
		if c.Sign() <= 0 {
			res.Reason = "nonpositive_multiplier"
			res.Detail = fmt.Sprintf("constant multiplier %s <= 0", formatRat(c))
			return res
		}
		if c.Cmp(big.NewRat(1, 1)) == 0 {
			res.MultiplierKind = "one"
		} else {
			res.MultiplierKind = "pos_const"
		}
	}
	if isConstMult {
		// Fail closed if multiplier_squares or zero_set_points are supplied for an omitted/constant multiplier.
		if len(spec.MultiplierSquares) > 0 {
			res.Reason = "multiplier_not_sos"
			res.Detail = "multiplier_squares is only permitted for a non-constant multiplier"
			return res
		}
		if len(spec.ZeroSetPoints) > 0 {
			res.Reason = "zero_set_nonzero_multiplier"
			res.Detail = "zero_set_points is invalid for a positive constant multiplier (empty zero set)"
			return res
		}
	} else {
		// Non-constant multiplier MUST be certified as a sum of strictly positive weighted squares.
		if len(spec.MultiplierSquares) == 0 {
			res.Reason = "multiplier_not_sos"
			res.Detail = "non-constant multiplier requires multiplier_squares"
			return res
		}
		msSum := newPoly(nVars)
		for i, ms := range spec.MultiplierSquares {
			if ms.Weight.Sign() <= 0 {
				res.Reason = "nonpositive_multiplier_weight"
				res.Detail = fmt.Sprintf("multiplier_squares[%d] weight %s <= 0", i, formatRat(ms.Weight))
				return res
			}
			sq, err := ms.Poly.Mul(ms.Poly)
			if err != nil {
				res.Reason = "poly_overflow"
				res.Detail = err.Error()
				return res
			}
			msSum, err = msSum.Add(sq.Scale(ms.Weight))
			if err != nil {
				res.Reason = "poly_overflow"
				res.Detail = err.Error()
				return res
			}
		}
		if !mult.Equal(msSum) {
			res.Reason = "multiplier_not_sos"
			res.Detail = "multiplier mismatch: " + mult.FirstDiff(msSum, spec.Variables)
			return res
		}
		if !isOriginSumOfSquares(spec.MultiplierSquares, nVars) {
			res.Reason = "unsupported_multiplier_zero_set"
			res.Detail = "non-constant multiplier must cover every variable with a positive linear square so its zero set is {0}"
			return res
		}
		res.MultiplierKind = "origin_sos"
		origin := make([]*big.Rat, nVars)
		for i := range origin {
			origin[i] = new(big.Rat)
		}
		if val := spec.Target.Eval(origin); val.Sign() < 0 {
			res.Reason = "zero_set_negative"
			res.Detail = fmt.Sprintf("target at origin is %s < 0", formatRat(val))
			return res
		}
		// Check any explicitly supplied zero_set_points.
		for i, pt := range spec.ZeroSetPoints {
			if mv := mult.Eval(pt); mv.Sign() != 0 {
				res.Reason = "zero_set_nonzero_multiplier"
				res.Detail = fmt.Sprintf("zero_set_points[%d] has multiplier=%s != 0", i, formatRat(mv))
				return res
			}
			if tv := spec.Target.Eval(pt); tv.Sign() < 0 {
				res.Reason = "zero_set_negative"
				res.Detail = fmt.Sprintf("zero_set_points[%d] has target=%s < 0", i, formatRat(tv))
				return res
			}
		}
	}

	// 3. Exact rational identity: mult * target == sum_i w_i * p_i^2.
	lhs, err := mult.Mul(spec.Target)
	if err != nil {
		res.Reason = "poly_overflow"
		res.Detail = err.Error()
		return res
	}
	rhs := newPoly(nVars)
	for _, sq := range spec.Squares {
		p2, err := sq.Poly.Mul(sq.Poly)
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
		rhs, err = rhs.Add(p2.Scale(sq.Weight))
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
	}
	if !lhs.Equal(rhs) {
		res.Reason = "poly_mismatch"
		res.Detail = lhs.FirstDiff(rhs, spec.Variables)
		return res
	}

	res.OK = true
	res.ExpandedAll = spec.Squares
	return res
}

// isOriginSumOfSquares returns true if multiplier_squares contains a positive-weighted
// pure single-variable linear term c*x_k for every variable k in 0..nVars-1 (e.g. x^2 + y^2),
// guaranteeing m(x) = 0 <=> x_0 = ... = x_{n-1} = 0.
func isOriginSumOfSquares(ms []WeightedSquare, nVars int) bool {
	covered := make([]bool, nVars)
	for _, sq := range ms {
		if sq.Weight.Sign() <= 0 || len(sq.Poly.terms) != 1 {
			continue
		}
		for _, t := range sq.Poly.terms {
			if t.coeff.Sign() == 0 {
				continue
			}
			varIdx := -1
			pure := true
			for i, e := range t.exps {
				if e == 0 {
					continue
				}
				if e == 1 && varIdx == -1 {
					varIdx = i
				} else {
					pure = false
					break
				}
			}
			if pure && varIdx >= 0 {
				covered[varIdx] = true
			}
		}
	}
	for _, ok := range covered {
		if !ok {
			return false
		}
	}
	return true
}

func verifyBooleanSOS(spec *Spec, res Result) Result {
	nVars := len(spec.Variables)
	res.Bound = formatRat(spec.Bound)

	if spec.IntegerTarget {
		if !spec.Target.AllIntegerCoeffs() {
			res.Reason = "non_integer_target"
			res.Detail = "integer_target=true requires all target coefficients to be integers"
			return res
		}
		res.CeilBound = ceilRat(spec.Bound).String()
	}

	// 1. Check weights >= 0 for both explicit squares and orbit squares.
	for i, sq := range spec.Squares {
		if sq.Weight.Sign() < 0 {
			res.Reason = "negative_weight"
			res.Detail = fmt.Sprintf("squares[%d] weight %s < 0", i, formatRat(sq.Weight))
			return res
		}
	}
	for i, sq := range spec.OrbitSquares {
		if sq.Weight.Sign() < 0 {
			res.Reason = "negative_weight"
			res.Detail = fmt.Sprintf("orbit_squares[%d] weight %s < 0", i, formatRat(sq.Weight))
			return res
		}
	}

	// 2. Verify group invariance of target and constraints (reduced modulo x_i^2 - x_i).
	targetBool, err := spec.Target.ReduceBoolean()
	if err != nil {
		res.Reason = "poly_overflow"
		res.Detail = err.Error()
		return res
	}
	constraintsBool := make([]*Poly, len(spec.Constraints))
	for i, c := range spec.Constraints {
		cb, err := c.ReduceBoolean()
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
		constraintsBool[i] = cb
	}

	var group [][]int
	if len(spec.GroupGenerators) > 0 {
		for gi, gen := range spec.GroupGenerators {
			pt, err := targetBool.Permute(gen)
			if err != nil {
				res.Reason = "poly_overflow"
				res.Detail = err.Error()
				return res
			}
			if !pt.Equal(targetBool) {
				res.Reason = "non_invariant_orbit"
				res.Detail = fmt.Sprintf("group_generators[%d] does not preserve target: %s", gi, targetBool.FirstDiff(pt, spec.Variables))
				return res
			}
			for ci, cb := range constraintsBool {
				pc, err := cb.Permute(gen)
				if err != nil {
					res.Reason = "poly_overflow"
					res.Detail = err.Error()
					return res
				}
				if !pc.Equal(cb) {
					res.Reason = "non_invariant_orbit"
					res.Detail = fmt.Sprintf("group_generators[%d] does not preserve constraints[%d]", gi, ci)
					return res
				}
			}
		}
		group, err = generateGroup(nVars, spec.GroupGenerators)
		if err != nil {
			res.Reason = "group_overflow"
			res.Detail = err.Error()
			return res
		}
		res.GroupSize = len(group)
	}

	// 3. Expand all squares (explicit + orbit squares) under explicit cap.
	totalExpanded := len(spec.Squares) + len(spec.OrbitSquares)*len(group)
	if totalExpanded > maxExpandedSquares {
		res.Reason = "square_overflow"
		res.Detail = fmt.Sprintf("expanded square count %d exceeds cap %d", totalExpanded, maxExpandedSquares)
		return res
	}
	expanded := make([]WeightedSquare, 0, totalExpanded)
	expanded = append(expanded, spec.Squares...)
	for _, osq := range spec.OrbitSquares {
		for _, perm := range group {
			pPerm, err := osq.Poly.Permute(perm)
			if err != nil {
				res.Reason = "poly_overflow"
				res.Detail = err.Error()
				return res
			}
			expanded = append(expanded, WeightedSquare{Weight: osq.Weight, Poly: pPerm})
		}
	}
	res.SquareCount = len(spec.Squares) + len(spec.OrbitSquares)
	res.ExpandedSquares = len(expanded)

	// 4. Exact rational identity modulo <x_i^2 - x_i>, plus exact polynomial cofactors q_k
	//    such that (target - bound) - (sum_i w_i * p_i^2 + sum_r h_r * g_r) = sum_k q_k * (x_k^2 - x_k).
	lhsUnred, err := spec.Target.Sub(constPoly(nVars, spec.Bound))
	if err != nil {
		res.Reason = "poly_overflow"
		res.Detail = err.Error()
		return res
	}
	rhsUnred := newPoly(nVars)
	for _, sq := range expanded {
		p2, err := sq.Poly.Mul(sq.Poly)
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
		rhsUnred, err = rhsUnred.Add(p2.Scale(sq.Weight))
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
	}
	for i, c := range spec.Constraints {
		prod, err := spec.ConstraintMultipliers[i].Mul(c)
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
		rhsUnred, err = rhsUnred.Add(prod)
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
	}
	diffUnred, err := lhsUnred.Sub(rhsUnred)
	if err != nil {
		res.Reason = "poly_overflow"
		res.Detail = err.Error()
		return res
	}
	diffRed, cofactors, err := diffUnred.ReduceBooleanWithCofactors()
	if err != nil {
		res.Reason = "poly_overflow"
		res.Detail = err.Error()
		return res
	}
	if !diffRed.IsZero() {
		lhsRed, err := lhsUnred.ReduceBoolean()
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
		rhsRed, err := rhsUnred.ReduceBoolean()
		if err != nil {
			res.Reason = "poly_overflow"
			res.Detail = err.Error()
			return res
		}
		res.Reason = "poly_mismatch"
		res.Detail = lhsRed.FirstDiff(rhsRed, spec.Variables)
		return res
	}

	res.OK = true
	res.ExpandedAll = expanded
	res.BoolCofactors = cofactors
	return res
}

func permKey(p []int) string {
	var b strings.Builder
	for i, v := range p {
		if i > 0 {
			b.WriteByte(',')
		}
		fmt.Fprintf(&b, "%d", v)
	}
	return b.String()
}

func composePerm(a, b []int) []int {
	out := make([]int, len(a))
	for i := range a {
		out[i] = b[a[i]]
	}
	return out
}

func generateGroup(nVars int, gens [][]int) ([][]int, error) {
	id := make([]int, nVars)
	for i := range id {
		id[i] = i
	}
	seen := map[string]bool{permKey(id): true}
	group := [][]int{id}
	for head := 0; head < len(group); head++ {
		cur := group[head]
		for _, g := range gens {
			next := composePerm(cur, g)
			k := permKey(next)
			if !seen[k] {
				if len(group) >= maxGroupSize {
					return nil, fmt.Errorf("generated permutation group exceeds cap %d", maxGroupSize)
				}
				seen[k] = true
				group = append(group, next)
			}
		}
	}
	return group, nil
}
