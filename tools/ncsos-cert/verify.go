package main

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
)

const (
	statusVerified = "verified"
	statusRejected = "rejected"
)

// Report is the structured verification output serialized to JSON or markdown.
type Report struct {
	Status             string `json:"status"`
	Mode               string `json:"mode"`
	TheoremName        string `json:"theorem_name"`
	Direction          string `json:"direction,omitempty"`
	Bound              string `json:"bound,omitempty"`
	InputSHA256        string `json:"input_sha256"`
	CertBytes          int    `json:"cert_bytes"`
	GeneratorCount     int    `json:"generator_count"`
	RelationCount      int    `json:"relation_count"`
	GramBlockCount     int    `json:"gram_block_count"`
	SquareCount        int    `json:"square_count"`
	IdealTermCount     int    `json:"ideal_term_count"`
	RewriteSteps       int    `json:"rewrite_steps"`
	AttainmentVerified bool   `json:"attainment_verified,omitempty"`
	Reason             string `json:"reason,omitempty"`
	Detail             string `json:"detail,omitempty"`
}

// VerifiedCert carries the exact verified algebraic decomposition used by EmitLean.
type VerifiedCert struct {
	Spec       *Spec
	Report     Report
	AllSquares []WeightedSquare
	AllIdeal   []IdealMultiplier
	LHS        NCPoly
	SOSPoly    NCPoly
	IdealPoly  NCPoly
}

// Verify performs zero-trust exact rational verification of spec.
func Verify(spec *Spec, raw []byte, shaHex string) (*Report, *VerifiedCert) {
	rep := Report{
		Status:         statusRejected,
		Mode:           spec.Mode,
		TheoremName:    spec.TheoremName,
		Direction:      spec.Direction,
		InputSHA256:    shaHex,
		CertBytes:      len(raw),
		GeneratorCount: len(spec.Generators),
		RelationCount:  len(spec.Relations),
		GramBlockCount: len(spec.GramBlocks),
	}
	if spec.Bound != nil {
		rep.Bound = certkit.FormatRat(spec.Bound)
	}
	reject := func(reason, detail string) (*Report, *VerifiedCert) {
		rep.Status = statusRejected
		rep.Reason = reason
		rep.Detail = detail
		return &rep, nil
	}

	// 1. Reject any illicit same-party commutation relation (whether declared as
	// kind="commute" or smuggled in as kind="poly" equal to c*(a*b - b*a)).
	if err := checkNoSamePartyCommutation(spec); err != nil {
		return reject("illicit_same_party_commutation", err.Error())
	}

	// 2. Verify all Gram LDL^T blocks (D >= 0, optional Matrix == L D L^T and symmetric)
	// and expand into weighted Hermitian squares.
	var allSquares []WeightedSquare
	for bi, blk := range spec.GramBlocks {
		m := len(blk.Basis)
		r := len(blk.D)
		for j := 0; j < r; j++ {
			if blk.D[j].Sign() < 0 {
				return reject("negative_weight", fmt.Sprintf("gram_blocks[%d].d[%d] = %s < 0", bi, j, certkit.FormatRat(blk.D[j])))
			}
		}
		if blk.Matrix != nil {
			// Verify symmetry and exact equality Matrix == L D L^T.
			for i := 0; i < m; i++ {
				for k := i + 1; k < m; k++ {
					if blk.Matrix[i][k].Cmp(blk.Matrix[k][i]) != 0 {
						return reject("gram_not_symmetric", fmt.Sprintf("gram_blocks[%d].matrix[%d][%d] != [%d][%d]", bi, i, k, k, i))
					}
				}
			}
			for i := 0; i < m; i++ {
				for k := 0; k < m; k++ {
					acc := big.NewRat(0, 1)
					for j := 0; j < r; j++ {
						term := new(big.Rat).Mul(blk.L[i][j], blk.D[j])
						term.Mul(term, blk.L[k][j])
						if _, err := certkit.CheckRatBits(term, "gram.ldlt", MaxBitLen); err != nil {
							return reject("arithmetic_overflow", err.Error())
						}
						acc.Add(acc, term)
						if _, err := certkit.CheckRatBits(acc, "gram.ldlt.acc", MaxBitLen); err != nil {
							return reject("arithmetic_overflow", err.Error())
						}
					}
					if acc.Cmp(blk.Matrix[i][k]) != 0 {
						return reject("gram_mismatch", fmt.Sprintf("gram_blocks[%d].matrix[%d][%d] = %s, L D L^T = %s",
							bi, i, k, certkit.FormatRat(blk.Matrix[i][k]), certkit.FormatRat(acc)))
					}
				}
			}
		}
		for j := 0; j < r; j++ {
			if blk.D[j].Sign() == 0 {
				continue
			}
			terms := make([]Term, 0, m)
			for i := 0; i < m; i++ {
				if blk.L[i][j].Sign() != 0 {
					terms = append(terms, Term{Coeff: cloneRat(blk.L[i][j]), Word: cloneWord(blk.Basis[i])})
				}
			}
			g, err := canonicalizeTerms(terms, MaxPolyTerms, MaxBitLen)
			if err != nil {
				return reject("arithmetic_overflow", err.Error())
			}
			if !g.IsZero() {
				allSquares = append(allSquares, WeightedSquare{Weight: cloneRat(blk.D[j]), Poly: g})
			}
		}
	}

	// 3. Verify explicit weighted Hermitian squares (weight >= 0).
	for i, sq := range spec.Squares {
		if sq.Weight.Sign() < 0 {
			return reject("negative_weight", fmt.Sprintf("squares[%d].weight = %s < 0", i, certkit.FormatRat(sq.Weight)))
		}
		if sq.Weight.Sign() > 0 && !sq.Poly.IsZero() {
			allSquares = append(allSquares, sq)
		}
	}
	if len(allSquares) > MaxSquares {
		return reject("square_overflow", fmt.Sprintf("total expanded square count %d exceeds limit %d", len(allSquares), MaxSquares))
	}
	rep.SquareCount = len(allSquares)

	// 4. Compute exact free *-algebra SOS polynomial: sum_i w_i * g_i^* * g_i.
	sosPoly := polyZero()
	for _, sq := range allSquares {
		adj, err := polyAdjoint(sq.Poly, spec.AdjMap, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
		prod, err := polyMul(adj, sq.Poly, MaxWordLen, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
		scaled, err := polyScale(sq.Weight, prod, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
		sosPoly, err = polyAdd(sosPoly, scaled, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
	}

	// 5. Compute explicit two-sided ideal sum: sum_m left_m * rel[m] * right_m.
	explicitIdeal := polyZero()
	for _, im := range spec.IdealMultipliers {
		relP := spec.Relations[im.RelIdx].Poly
		lr, err := polyMul(im.Left, relP, MaxWordLen, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
		full, err := polyMul(lr, im.Right, MaxWordLen, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
		explicitIdeal, err = polyAdd(explicitIdeal, full, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
	}

	// 6. Construct target LHS in the free *-algebra.
	var lhs NCPoly
	var err error
	if spec.Mode == modeBound {
		bPoly := polyConst(spec.Bound)
		if spec.Direction == dirUpper {
			lhs, err = polySub(bPoly, spec.Objective, MaxPolyTerms, MaxBitLen)
		} else {
			lhs, err = polySub(spec.Objective, bPoly, MaxPolyTerms, MaxBitLen)
		}
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
	} else {
		lhs = polyConst(big.NewRat(-1, 1))
	}

	// 7. Compute residual diff = lhs - sosPoly - explicitIdeal, then reduce modulo
	// ONLY declared rewrite relations while recording exact two-sided ideal witnesses.
	diff, err := polySub(lhs, sosPoly, MaxPolyTerms, MaxBitLen)
	if err != nil {
		return reject("arithmetic_overflow", err.Error())
	}
	diff, err = polySub(diff, explicitIdeal, MaxPolyTerms, MaxBitLen)
	if err != nil {
		return reject("arithmetic_overflow", err.Error())
	}

	rem, steps, err := reduceWithWitness(diff, spec.Relations, MaxWordLen, MaxPolyTerms, MaxRewriteSteps, MaxBitLen)
	if err != nil {
		return reject("rewrite_overflow", err.Error())
	}
	if !rem.IsZero() {
		first := rem.Terms[0]
		return reject("poly_mismatch", fmt.Sprintf("noncommutative residual has %d nonzero term(s); first mismatch: %s * %s",
			len(rem.Terms), certkit.FormatRat(first.Coeff), formatWord(first.Word, spec.Generators)))
	}
	rep.RewriteSteps = len(steps)

	// 8. Combine explicit ideal multipliers and rewrite steps, and independently
	// verify the EXACT free *-algebra identity lhs == sosPoly + idealPoly (zero relations!).
	allIdeal := make([]IdealMultiplier, 0, len(spec.IdealMultipliers)+len(steps))
	allIdeal = append(allIdeal, spec.IdealMultipliers...)
	for _, st := range steps {
		allIdeal = append(allIdeal, IdealMultiplier{
			RelIdx: st.RelIdx,
			Left:   polyWord(st.Left.Coeff, st.Left.Word),
			Right:  polyWord(big.NewRat(1, 1), st.Right),
		})
	}
	rep.IdealTermCount = len(allIdeal)

	idealPoly := polyZero()
	for _, im := range allIdeal {
		relP := spec.Relations[im.RelIdx].Poly
		lr, err := polyMul(im.Left, relP, MaxWordLen, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
		full, err := polyMul(lr, im.Right, MaxWordLen, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
		idealPoly, err = polyAdd(idealPoly, full, MaxPolyTerms, MaxBitLen)
		if err != nil {
			return reject("arithmetic_overflow", err.Error())
		}
	}

	rhsCheck, err := polyAdd(sosPoly, idealPoly, MaxPolyTerms, MaxBitLen)
	if err != nil {
		return reject("arithmetic_overflow", err.Error())
	}
	if !polyEqual(lhs, rhsCheck) {
		return reject("free_algebra_check_failed", "internal free *-algebra identity check failed")
	}

	// 9. If an attaining finite-dimensional strategy is provided, verify it exactly.
	if spec.Attainment != nil {
		if reason, detail := verifyAttainment(spec); reason != "" {
			return reject(reason, detail)
		}
		rep.AttainmentVerified = true
	}

	rep.Status = statusVerified
	vc := &VerifiedCert{
		Spec:       spec,
		Report:     rep,
		AllSquares: allSquares,
		AllIdeal:   allIdeal,
		LHS:        lhs,
		SOSPoly:    sosPoly,
		IdealPoly:  idealPoly,
	}
	return &rep, vc
}

func checkNoSamePartyCommutation(spec *Spec) error {
	for i, rel := range spec.Relations {
		switch rel.Kind {
		case relCommute:
			ga := spec.Generators[rel.A]
			gb := spec.Generators[rel.B]
			if ga.Party != "" && ga.Party == gb.Party && rel.A != rel.B {
				return fmt.Errorf("relations[%d]: illicit same-party commutation between %s and %s (party %q)", i, ga.Name, gb.Name, ga.Party)
			}
		case relPoly:
			// Fail closed: forbid any kind="poly" relation that references two or
			// more distinct generators sharing the same non-empty party (blocking
			// direct commutators a*b - b*a as well as padded/disguised forms such
			// as a*b - b*a + c^2 - 1 = 0).
			seenByParty := make(map[string]int)
			for _, t := range rel.Poly.Terms {
				for _, gIdx := range t.Word {
					g := spec.Generators[gIdx]
					if g.Party == "" {
						continue
					}
					if prev, ok := seenByParty[g.Party]; ok && prev != gIdx {
						return fmt.Errorf("relations[%d]: illicit multi-generator same-party poly relation involving %s and %s (party %q)",
							i, spec.Generators[prev].Name, g.Name, g.Party)
					}
					seenByParty[g.Party] = gIdx
				}
			}
		}
	}
	return nil
}

func verifyAttainment(spec *Spec) (string, string) {
	att := spec.Attainment
	d1 := big.NewRat(0, 1)
	d2 := big.NewRat(0, 1)
	if len(att.Radicals) >= 1 {
		d1 = new(big.Rat).SetInt(att.Radicals[0])
	}
	if len(att.Radicals) >= 2 {
		d2 = new(big.Rat).SetInt(att.Radicals[1])
	}

	// 1. Check generator adjoints: M(g)^T == M(adj(g)).
	for i, g := range spec.Generators {
		adjM := quadMatTranspose(att.Operators[i])
		if !quadMatEqual(adjM, att.Operators[g.AdjointIdx]) {
			return "attainment_adjoint_mismatch", fmt.Sprintf("operator %s transpose does not match adjoint %s", g.Name, spec.Generators[g.AdjointIdx].Name)
		}
	}

	// 2. Check every declared relation evaluates to 0.
	zeroMat := quadMatZero(att.Dim)
	for i, rel := range spec.Relations {
		ev, err := evalPolyQuadMat(rel.Poly, att.Operators, att.Dim, d1, d2, MaxBitLen)
		if err != nil {
			return "arithmetic_overflow", err.Error()
		}
		if !quadMatEqual(ev, zeroMat) {
			return "attainment_relation_violated", fmt.Sprintf("attainment operators violate relations[%d] (%s)", i, rel.Kind)
		}
	}

	// 3. Check density matrix: rho^T == rho, rho^2 == rho (rank-1 projector => PSD), Tr(rho) == 1.
	if !quadMatEqual(quadMatTranspose(att.DensityMatrix), att.DensityMatrix) {
		return "attainment_state_not_symmetric", "attainment density_matrix is not symmetric"
	}
	rhoSq, err := quadMatMul(att.DensityMatrix, att.DensityMatrix, d1, d2, MaxBitLen)
	if err != nil {
		return "arithmetic_overflow", err.Error()
	}
	if !quadMatEqual(rhoSq, att.DensityMatrix) {
		return "attainment_state_not_projector", "attainment density_matrix must satisfy rho^2 = rho (pure state projector)"
	}
	trRho, err := quadMatTrace(att.DensityMatrix, MaxBitLen)
	if err != nil {
		return "arithmetic_overflow", err.Error()
	}
	if !quadRatEqual(trRho, quadRatFromRat(big.NewRat(1, 1))) {
		return "attainment_state_trace", "attainment density_matrix must have trace 1"
	}

	// 4. Check Tr(rho * objective) == bound.
	objMat, err := evalPolyQuadMat(spec.Objective, att.Operators, att.Dim, d1, d2, MaxBitLen)
	if err != nil {
		return "arithmetic_overflow", err.Error()
	}
	rhoObj, err := quadMatMul(att.DensityMatrix, objMat, d1, d2, MaxBitLen)
	if err != nil {
		return "arithmetic_overflow", err.Error()
	}
	trObj, err := quadMatTrace(rhoObj, MaxBitLen)
	if err != nil {
		return "arithmetic_overflow", err.Error()
	}
	if !quadRatEqual(trObj, quadRatFromRat(spec.Bound)) {
		return "attainment_value_mismatch", "Tr(rho * objective) does not match certified bound"
	}

	// 5. Optional linear_objective check.
	if att.HasLinearObj {
		linMat, err := evalPolyQuadMat(att.LinearObjective, att.Operators, att.Dim, d1, d2, MaxBitLen)
		if err != nil {
			return "arithmetic_overflow", err.Error()
		}
		rhoLin, err := quadMatMul(att.DensityMatrix, linMat, d1, d2, MaxBitLen)
		if err != nil {
			return "arithmetic_overflow", err.Error()
		}
		trLin, err := quadMatTrace(rhoLin, MaxBitLen)
		if err != nil {
			return "arithmetic_overflow", err.Error()
		}
		if !quadRatEqual(trLin, att.LinearValue) {
			return "attainment_linear_mismatch", "Tr(rho * linear_objective) does not match claimed linear_value"
		}
	}

	return "", ""
}

func formatWord(w Word, gens []Generator) string {
	if len(w) == 0 {
		return "1"
	}
	parts := make([]string, len(w))
	for i, g := range w {
		parts[i] = gens[g].Name
	}
	return strings.Join(parts, "*")
}
