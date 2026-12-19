package main

import (
	"fmt"
	"math/big"
	"strings"
)

const (
	maxDim             = 256
	maxPolyVars        = 64
	maxPolyTerms       = 4096
	maxPolyExp         = 128
	maxSOSProductTerms = 250000
	maxRatBits         = 16384
)

func ratMaxBits(r *big.Rat) int {
	if r == nil {
		return 0
	}
	nb := r.Num().BitLen()
	db := r.Denom().BitLen()
	if db > nb {
		return db
	}
	return nb
}

func checkRatBits(r *big.Rat, where string) error {
	if bits := ratMaxBits(r); bits > maxRatBits {
		return fmt.Errorf("%s: intermediate rational exceeds bit budget (%d > %d bits)", where, bits, maxRatBits)
	}
	return nil
}

type verifiedInterval struct {
	ComputedLo *big.Rat
	ComputedHi *big.Rat
	ClaimedLo  *big.Rat
	ClaimedHi  *big.Rat
}

// VerifyPackInput validates input strictly in exact *big.Rat arithmetic and
// returns the independently certified computed and claimed intervals.
func VerifyPackInput(in PackInput) (verifiedInterval, error) {
	if strings.ContainsAny(in.Description, "\x00\r\n<>") ||
		strings.Contains(in.Description, "![") ||
		strings.Contains(in.Description, "](") ||
		reForbiddenHT.MatchString(in.Description) {
		return verifiedInterval{}, fmt.Errorf("description contains forbidden control characters, HTML, or Markdown link/image syntax")
	}
	if eng := strings.TrimSpace(in.Engine); eng != "" && !reEngineSlug.MatchString(eng) {
		return verifiedInterval{}, fmt.Errorf("engine %q must match ^[A-Za-z0-9._-]{1,64}$", eng)
	}

	var lo, hi *big.Rat
	var err error
	activeCount := 0
	if in.PolytopeLP != nil {
		activeCount++
	}
	if in.SOSBound != nil {
		activeCount++
	}
	if in.TaylorInterval != nil {
		activeCount++
	}
	if in.ExactAlgebra != nil {
		activeCount++
	}
	if activeCount != 1 {
		return verifiedInterval{}, fmt.Errorf("exactly one certificate payload must be set (got %d)", activeCount)
	}

	switch in.Kind {
	case KindPolytopeLP:
		if in.PolytopeLP == nil {
			return verifiedInterval{}, fmt.Errorf("kind %q requires polytope_lp payload", in.Kind)
		}
		lo, hi, err = verifyPolytopeLP(in.PolytopeLP)
	case KindSOSBound:
		if in.SOSBound == nil {
			return verifiedInterval{}, fmt.Errorf("kind %q requires sos_bound payload", in.Kind)
		}
		lo, hi, err = verifySOSBound(in.SOSBound)
	case KindTaylorInterval:
		if in.TaylorInterval == nil {
			return verifiedInterval{}, fmt.Errorf("kind %q requires taylor_interval payload", in.Kind)
		}
		lo, hi, err = verifyTaylorInterval(in.TaylorInterval)
	case KindExactAlgebra:
		if in.ExactAlgebra == nil {
			return verifiedInterval{}, fmt.Errorf("kind %q requires exact_algebra payload", in.Kind)
		}
		lo, hi, err = verifyExactAlgebra(in.ExactAlgebra)
	default:
		return verifiedInterval{}, fmt.Errorf("unsupported kind %q", in.Kind)
	}
	if err != nil {
		return verifiedInterval{}, err
	}
	if lo.Cmp(hi) > 0 {
		return verifiedInterval{}, fmt.Errorf("computed interval is inverted: [%s, %s]", formatCanonicalRat(lo), formatCanonicalRat(hi))
	}

	clo, chi := new(big.Rat).Set(lo), new(big.Rat).Set(hi)
	if len(in.ClaimedInterval) > 0 {
		if len(in.ClaimedInterval) != 2 {
			return verifiedInterval{}, fmt.Errorf("claimed_interval must have exactly 2 endpoints")
		}
		clo, err = parseExactRat(in.ClaimedInterval[0], "claimed_interval[0]")
		if err != nil {
			return verifiedInterval{}, err
		}
		chi, err = parseExactRat(in.ClaimedInterval[1], "claimed_interval[1]")
		if err != nil {
			return verifiedInterval{}, err
		}
		if clo.Cmp(chi) > 0 {
			return verifiedInterval{}, fmt.Errorf("claimed_interval is inverted: [%s, %s]", formatCanonicalRat(clo), formatCanonicalRat(chi))
		}
		if clo.Cmp(lo) > 0 || hi.Cmp(chi) > 0 {
			return verifiedInterval{}, fmt.Errorf("computed interval [%s, %s] does not lie inside claimed_interval [%s, %s]",
				formatCanonicalRat(lo), formatCanonicalRat(hi), formatCanonicalRat(clo), formatCanonicalRat(chi))
		}
	}

	return verifiedInterval{
		ComputedLo: lo,
		ComputedHi: hi,
		ClaimedLo:  clo,
		ClaimedHi:  chi,
	}, nil
}

func parseRatVec(raw []string, name string) ([]*big.Rat, error) {
	if len(raw) == 0 || len(raw) > maxDim {
		return nil, fmt.Errorf("%s length %d out of bounds [1, %d]", name, len(raw), maxDim)
	}
	out := make([]*big.Rat, len(raw))
	for i, s := range raw {
		r, err := parseExactRat(s, fmt.Sprintf("%s[%d]", name, i))
		if err != nil {
			return nil, err
		}
		out[i] = r
	}
	return out, nil
}

func parseRatMat(raw [][]string, rows, cols int, name string) ([][]*big.Rat, error) {
	if len(raw) != rows || rows <= 0 || rows > maxDim || cols <= 0 || cols > maxDim {
		return nil, fmt.Errorf("%s dimensions mismatch (got %d rows, want %dx%d)", name, len(raw), rows, cols)
	}
	out := make([][]*big.Rat, rows)
	for i := 0; i < rows; i++ {
		if len(raw[i]) != cols {
			return nil, fmt.Errorf("%s[%d] length %d != expected %d", name, i, len(raw[i]), cols)
		}
		row := make([]*big.Rat, cols)
		for j := 0; j < cols; j++ {
			r, err := parseExactRat(raw[i][j], fmt.Sprintf("%s[%d][%d]", name, i, j))
			if err != nil {
				return nil, err
			}
			row[j] = r
		}
		out[i] = row
	}
	return out, nil
}

func dotRat(a, b []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	prod := new(big.Rat)
	for i := range a {
		prod.Mul(a[i], b[i])
		sum.Add(sum, prod)
	}
	return sum
}

func verifyPolytopeLP(c *PolytopeLPCert) (*big.Rat, *big.Rat, error) {
	obj, err := parseRatVec(c.Objective, "polytope_lp.objective")
	if err != nil {
		return nil, nil, err
	}
	n := len(obj)
	b, err := parseRatVec(c.ConstraintsB, "polytope_lp.constraints_b")
	if err != nil {
		return nil, nil, err
	}
	m := len(b)
	A, err := parseRatMat(c.ConstraintsA, m, n, "polytope_lp.constraints_a")
	if err != nil {
		return nil, nil, err
	}
	x, err := parseRatVec(c.PrimalX, "polytope_lp.primal_x")
	if err != nil {
		return nil, nil, err
	}
	if len(x) != n {
		return nil, nil, fmt.Errorf("polytope_lp.primal_x length %d != %d", len(x), n)
	}
	y, err := parseRatVec(c.DualY, "polytope_lp.dual_y")
	if err != nil {
		return nil, nil, err
	}
	if len(y) != m {
		return nil, nil, fmt.Errorf("polytope_lp.dual_y length %d != %d", len(y), m)
	}

	// Primal feasibility: A x <= b (and x >= 0 if nonneg_x).
	if c.NonnegX {
		for j, xj := range x {
			if xj.Sign() < 0 {
				return nil, nil, fmt.Errorf("polytope_lp.primal_x[%d] is negative (%s) under nonneg_x=true", j, formatCanonicalRat(xj))
			}
		}
	}
	for i := 0; i < m; i++ {
		ax := dotRat(A[i], x)
		if ax.Cmp(b[i]) > 0 {
			return nil, nil, fmt.Errorf("polytope_lp primal constraint %d violated: %s > %s", i, formatCanonicalRat(ax), formatCanonicalRat(b[i]))
		}
	}

	// Dual feasibility: y >= 0 and A^T y = c (or >= c if nonneg_x).
	for i, yi := range y {
		if yi.Sign() < 0 {
			return nil, nil, fmt.Errorf("polytope_lp.dual_y[%d] is negative (%s)", i, formatCanonicalRat(yi))
		}
	}
	for j := 0; j < n; j++ {
		aty := new(big.Rat)
		prod := new(big.Rat)
		for i := 0; i < m; i++ {
			prod.Mul(A[i][j], y[i])
			aty.Add(aty, prod)
		}
		if c.NonnegX {
			if aty.Cmp(obj[j]) < 0 {
				return nil, nil, fmt.Errorf("polytope_lp dual constraint %d violated: (A^T y)[%d]=%s < c[%d]=%s",
					j, j, formatCanonicalRat(aty), j, formatCanonicalRat(obj[j]))
			}
		} else if aty.Cmp(obj[j]) != 0 {
			return nil, nil, fmt.Errorf("polytope_lp dual equality %d violated: (A^T y)[%d]=%s != c[%d]=%s",
				j, j, formatCanonicalRat(aty), j, formatCanonicalRat(obj[j]))
		}
	}

	lo := dotRat(obj, x)
	hi := dotRat(b, y)
	if lo.Cmp(hi) > 0 {
		return nil, nil, fmt.Errorf("polytope_lp weak duality violated: c^T x = %s > b^T y = %s", formatCanonicalRat(lo), formatCanonicalRat(hi))
	}
	return lo, hi, nil
}

func expKey(exps []int) string {
	var sb strings.Builder
	for i, e := range exps {
		if i > 0 {
			sb.WriteByte(',')
		}
		fmt.Fprintf(&sb, "%d", e)
	}
	return sb.String()
}

func parsePolyMap(terms []PolyTerm, numVars int, name string) (map[string]*big.Rat, []PolyTerm, []*big.Rat, error) {
	if numVars <= 0 || numVars > maxPolyVars {
		return nil, nil, nil, fmt.Errorf("%s: num_vars %d out of bounds [1, %d]", name, numVars, maxPolyVars)
	}
	if len(terms) == 0 || len(terms) > maxPolyTerms {
		return nil, nil, nil, fmt.Errorf("%s: term count %d out of bounds [1, %d]", name, len(terms), maxPolyTerms)
	}
	polyMap := make(map[string]*big.Rat, len(terms))
	coeffs := make([]*big.Rat, len(terms))
	for i, t := range terms {
		if len(t.Exponents) != numVars {
			return nil, nil, nil, fmt.Errorf("%s[%d]: exponents length %d != num_vars %d", name, i, len(t.Exponents), numVars)
		}
		totalDeg := 0
		for j, e := range t.Exponents {
			if e < 0 || e > maxPolyExp {
				return nil, nil, nil, fmt.Errorf("%s[%d].exponents[%d] = %d out of bounds [0, %d]", name, i, j, e, maxPolyExp)
			}
			totalDeg += e
			if totalDeg > maxPolyExp {
				return nil, nil, nil, fmt.Errorf("%s[%d]: total monomial degree exceeds %d", name, i, maxPolyExp)
			}
		}
		r, err := parseExactRat(t.Coeff, fmt.Sprintf("%s[%d].coeff", name, i))
		if err != nil {
			return nil, nil, nil, err
		}
		coeffs[i] = r
		k := expKey(t.Exponents)
		if cur, ok := polyMap[k]; ok {
			cur.Add(cur, r)
		} else {
			polyMap[k] = new(big.Rat).Set(r)
		}
	}
	for k, v := range polyMap {
		if v.Sign() == 0 {
			delete(polyMap, k)
		}
	}
	return polyMap, terms, coeffs, nil
}

func ratPowBounded(base *big.Rat, exp int, where string) (*big.Rat, error) {
	if exp == 0 {
		return big.NewRat(1, 1), nil
	}
	if base.Sign() == 0 {
		return new(big.Rat), nil
	}
	if bits := ratMaxBits(base); bits > 1 && bits*exp > maxRatBits {
		return nil, fmt.Errorf("%s: power bit-length estimate (%d * %d) exceeds %d-bit budget", where, bits, exp, maxRatBits)
	}
	res := big.NewRat(1, 1)
	b := new(big.Rat).Set(base)
	e := exp
	for e > 0 {
		if e&1 == 1 {
			res.Mul(res, b)
			if err := checkRatBits(res, where); err != nil {
				return nil, err
			}
		}
		e >>= 1
		if e > 0 {
			b.Mul(b, b)
			if err := checkRatBits(b, where); err != nil {
				return nil, err
			}
		}
	}
	return res, nil
}

func verifySOSBound(c *SOSBoundCert) (*big.Rat, *big.Rat, error) {
	pMap, pTerms, pCoeffs, err := parsePolyMap(c.Poly, c.NumVars, "sos_bound.poly")
	if err != nil {
		return nil, nil, err
	}
	gamma, err := parseExactRat(c.Gamma, "sos_bound.gamma")
	if err != nil {
		return nil, nil, err
	}
	if len(c.Squares) == 0 || len(c.Squares) > maxPolyTerms {
		return nil, nil, fmt.Errorf("sos_bound.squares count %d out of bounds [1, %d]", len(c.Squares), maxPolyTerms)
	}
	witness, err := parseRatVec(c.WitnessX, "sos_bound.witness_x")
	if err != nil {
		return nil, nil, err
	}
	if len(witness) != c.NumVars {
		return nil, nil, fmt.Errorf("sos_bound.witness_x length %d != num_vars %d", len(witness), c.NumVars)
	}

	// Build rhs = gamma + sum_k w_k * q_k(x)^2.
	rhs := make(map[string]*big.Rat)
	zeroExp := make([]int, c.NumVars)
	if gamma.Sign() != 0 {
		rhs[expKey(zeroExp)] = new(big.Rat).Set(gamma)
	}
	sumExps := make([]int, c.NumVars)
	totalPairs := 0
	for k, sq := range c.Squares {
		w, err := parseExactRat(sq.Weight, fmt.Sprintf("sos_bound.squares[%d].weight", k))
		if err != nil {
			return nil, nil, err
		}
		if w.Sign() < 0 {
			return nil, nil, fmt.Errorf("sos_bound.squares[%d].weight is negative (%s)", k, formatCanonicalRat(w))
		}
		_, qTerms, qCoeffs, err := parsePolyMap(sq.Poly, c.NumVars, fmt.Sprintf("sos_bound.squares[%d].poly", k))
		if err != nil {
			return nil, nil, err
		}
		pairs := len(qTerms) * len(qTerms)
		if pairs > maxSOSProductTerms-totalPairs {
			return nil, nil, fmt.Errorf("sos_bound aggregate quadratic expansion exceeds budget (%d > %d term pairs)", totalPairs+pairs, maxSOSProductTerms)
		}
		totalPairs += pairs
		for i := range qTerms {
			for j := range qTerms {
				for v := 0; v < c.NumVars; v++ {
					sumExps[v] = qTerms[i].Exponents[v] + qTerms[j].Exponents[v]
				}
				term := new(big.Rat).Mul(w, qCoeffs[i])
				term.Mul(term, qCoeffs[j])
				if err := checkRatBits(term, "sos_bound.expand"); err != nil {
					return nil, nil, err
				}
				if term.Sign() == 0 {
					continue
				}
				key := expKey(sumExps)
				if cur, ok := rhs[key]; ok {
					cur.Add(cur, term)
					if err := checkRatBits(cur, "sos_bound.expand"); err != nil {
						return nil, nil, err
					}
				} else {
					rhs[key] = term
				}
			}
		}
	}
	for k, v := range rhs {
		if v.Sign() == 0 {
			delete(rhs, k)
		}
	}
	if len(rhs) != len(pMap) {
		return nil, nil, fmt.Errorf("sos_bound identity mismatch: expanded SOS has %d nonzero terms vs poly %d", len(rhs), len(pMap))
	}
	for k, pv := range pMap {
		rv, ok := rhs[k]
		if !ok || pv.Cmp(rv) != 0 {
			return nil, nil, fmt.Errorf("sos_bound identity mismatch at monomial %s: poly=%s vs sos=%s",
				k, formatCanonicalRat(pv), formatCanonicalRat(rv))
		}
	}

	// Evaluate upper bound hi = p(witness_x) with bounded intermediate bit-length.
	hi := new(big.Rat)
	for i, t := range pTerms {
		val := new(big.Rat).Set(pCoeffs[i])
		for v := 0; v < c.NumVars; v++ {
			if t.Exponents[v] > 0 {
				pw, err := ratPowBounded(witness[v], t.Exponents[v], "sos_bound.witness_eval")
				if err != nil {
					return nil, nil, err
				}
				val.Mul(val, pw)
				if err := checkRatBits(val, "sos_bound.witness_eval"); err != nil {
					return nil, nil, err
				}
			}
		}
		hi.Add(hi, val)
		if err := checkRatBits(hi, "sos_bound.witness_eval"); err != nil {
			return nil, nil, err
		}
	}
	if gamma.Cmp(hi) > 0 {
		return nil, nil, fmt.Errorf("sos_bound lower bound %s exceeds witness value %s", formatCanonicalRat(gamma), formatCanonicalRat(hi))
	}
	return gamma, hi, nil
}

type ratInterval struct {
	lo *big.Rat
	hi *big.Rat
}

func ivAdd(a, b ratInterval) (ratInterval, error) {
	lo := new(big.Rat).Add(a.lo, b.lo)
	hi := new(big.Rat).Add(a.hi, b.hi)
	if err := checkRatBits(lo, "interval.add"); err != nil {
		return ratInterval{}, err
	}
	if err := checkRatBits(hi, "interval.add"); err != nil {
		return ratInterval{}, err
	}
	return ratInterval{lo: lo, hi: hi}, nil
}

func ivMul(a, b ratInterval) (ratInterval, error) {
	prods := []*big.Rat{
		new(big.Rat).Mul(a.lo, b.lo),
		new(big.Rat).Mul(a.lo, b.hi),
		new(big.Rat).Mul(a.hi, b.lo),
		new(big.Rat).Mul(a.hi, b.hi),
	}
	lo, hi := prods[0], prods[0]
	for _, p := range prods {
		if err := checkRatBits(p, "interval.mul"); err != nil {
			return ratInterval{}, err
		}
		if p.Cmp(lo) < 0 {
			lo = p
		}
		if p.Cmp(hi) > 0 {
			hi = p
		}
	}
	return ratInterval{lo: lo, hi: hi}, nil
}

func ivPow(a ratInterval, exp int) (ratInterval, error) {
	if exp == 0 {
		return ratInterval{lo: big.NewRat(1, 1), hi: big.NewRat(1, 1)}, nil
	}
	if exp == 1 {
		return ratInterval{lo: new(big.Rat).Set(a.lo), hi: new(big.Rat).Set(a.hi)}, nil
	}
	pLo, err := ratPowBounded(a.lo, exp, "interval.pow")
	if err != nil {
		return ratInterval{}, err
	}
	pHi, err := ratPowBounded(a.hi, exp, "interval.pow")
	if err != nil {
		return ratInterval{}, err
	}
	if exp%2 == 0 {
		if a.lo.Sign() <= 0 && a.hi.Sign() >= 0 {
			hi := pLo
			if pHi.Cmp(hi) > 0 {
				hi = pHi
			}
			return ratInterval{lo: new(big.Rat), hi: hi}, nil
		}
		if pLo.Cmp(pHi) <= 0 {
			return ratInterval{lo: pLo, hi: pHi}, nil
		}
		return ratInterval{lo: pHi, hi: pLo}, nil
	}
	return ratInterval{lo: pLo, hi: pHi}, nil
}

func factorialBigInt(n int) *big.Int {
	res := big.NewInt(1)
	for i := 2; i <= n; i++ {
		res.Mul(res, big.NewInt(int64(i)))
	}
	return res
}

func ceilNonNegRat(r *big.Rat) int {
	if r.Sign() <= 0 {
		return 0
	}
	q, rem := new(big.Int).QuoRem(r.Num(), r.Denom(), new(big.Int))
	if rem.Sign() > 0 {
		q.Add(q, big.NewInt(1))
	}
	if !q.IsInt64() {
		return maxPolyExp + 1
	}
	return int(q.Int64())
}

func maclaurinTermsAndRemainder(fn string, degree int, dom ratInterval) ([]PolyTerm, []*big.Rat, *big.Rat, error) {
	if degree < 0 || degree > maxPolyExp {
		return nil, nil, nil, fmt.Errorf("taylor_interval.degree %d out of bounds [0, %d]", degree, maxPolyExp)
	}
	var terms []PolyTerm
	var coeffs []*big.Rat
	for k := 0; k <= degree; k++ {
		var num int64
		switch fn {
		case "cos":
			switch k % 4 {
			case 0:
				num = 1
			case 2:
				num = -1
			default:
				continue
			}
		case "sin":
			switch k % 4 {
			case 1:
				num = 1
			case 3:
				num = -1
			default:
				continue
			}
		case "exp":
			num = 1
		default:
			return nil, nil, nil, fmt.Errorf("unsupported taylor_interval.analytic_func %q (expected cos, sin, or exp)", fn)
		}
		c := new(big.Rat).SetFrac(big.NewInt(num), factorialBigInt(k))
		terms = append(terms, PolyTerm{Exponents: []int{k}, Coeff: formatCanonicalRat(c)})
		coeffs = append(coeffs, c)
	}

	// Radius r = max(|dom.lo|, |dom.hi|).
	absLo := new(big.Rat).Abs(dom.lo)
	absHi := new(big.Rat).Abs(dom.hi)
	r := absLo
	if absHi.Cmp(r) > 0 {
		r = absHi
	}

	// Derivative upper bound M on [dom.lo, dom.hi]:
	// cos/sin: |f^(N+1)(xi)| <= 1; exp: e^xi <= e^(max(0, b)) <= 3^ceil(max(0, b)) since e < 3.
	boundM := big.NewRat(1, 1)
	if fn == "exp" {
		expPow := ceilNonNegRat(dom.hi)
		if expPow > maxPolyExp {
			return nil, nil, nil, fmt.Errorf("taylor_interval exp upper domain bound too large for certified 3^ceil(b) bound")
		}
		var err error
		boundM, err = ratPowBounded(big.NewRat(3, 1), expPow, "taylor_interval.exp_bound")
		if err != nil {
			return nil, nil, nil, err
		}
	}

	// Exact Lagrange remainder bound: M * r^(degree+1) / (degree+1)!.
	rPow, err := ratPowBounded(r, degree+1, "taylor_interval.remainder")
	if err != nil {
		return nil, nil, nil, err
	}
	rem := new(big.Rat).Mul(boundM, rPow)
	rem.Quo(rem, new(big.Rat).SetInt(factorialBigInt(degree+1)))
	if err := checkRatBits(rem, "taylor_interval.remainder"); err != nil {
		return nil, nil, nil, err
	}
	return terms, coeffs, rem, nil
}

func verifyTaylorInterval(c *TaylorIntervalCert) (*big.Rat, *big.Rat, error) {
	if c.NumVars <= 0 || c.NumVars > maxPolyVars {
		return nil, nil, fmt.Errorf("taylor_interval.num_vars %d out of bounds [1, %d]", c.NumVars, maxPolyVars)
	}
	if len(c.Domain) != c.NumVars {
		return nil, nil, fmt.Errorf("taylor_interval.domain length %d != num_vars %d", len(c.Domain), c.NumVars)
	}
	dom := make([]ratInterval, c.NumVars)
	for i, box := range c.Domain {
		if len(box) != 2 {
			return nil, nil, fmt.Errorf("taylor_interval.domain[%d] must have 2 endpoints", i)
		}
		lo, err := parseExactRat(box[0], fmt.Sprintf("taylor_interval.domain[%d][0]", i))
		if err != nil {
			return nil, nil, err
		}
		hi, err := parseExactRat(box[1], fmt.Sprintf("taylor_interval.domain[%d][1]", i))
		if err != nil {
			return nil, nil, err
		}
		if lo.Cmp(hi) > 0 {
			return nil, nil, fmt.Errorf("taylor_interval.domain[%d] is inverted: [%s, %s]", i, formatCanonicalRat(lo), formatCanonicalRat(hi))
		}
		dom[i] = ratInterval{lo: lo, hi: hi}
	}

	var terms []PolyTerm
	var coeffs []*big.Rat
	rem := new(big.Rat)
	fn := strings.TrimSpace(c.AnalyticFunc)
	if fn != "" {
		if c.NumVars != 1 {
			return nil, nil, fmt.Errorf("taylor_interval.analytic_func %q requires num_vars=1 (got %d)", fn, c.NumVars)
		}
		if len(c.Poly) > 0 {
			return nil, nil, fmt.Errorf("taylor_interval.poly must be omitted when analytic_func is set (derived automatically)")
		}
		var err error
		terms, coeffs, rem, err = maclaurinTermsAndRemainder(fn, c.Degree, dom[0])
		if err != nil {
			return nil, nil, err
		}
	} else {
		if c.Degree != 0 {
			return nil, nil, fmt.Errorf("taylor_interval.degree is only valid when analytic_func is set")
		}
		var err error
		_, terms, coeffs, err = parsePolyMap(c.Poly, c.NumVars, "taylor_interval.poly")
		if err != nil {
			return nil, nil, err
		}
	}

	acc := ratInterval{lo: new(big.Rat), hi: new(big.Rat)}
	for i, t := range terms {
		termIV := ratInterval{lo: new(big.Rat).Set(coeffs[i]), hi: new(big.Rat).Set(coeffs[i])}
		for v := 0; v < c.NumVars; v++ {
			if t.Exponents[v] > 0 {
				pw, err := ivPow(dom[v], t.Exponents[v])
				if err != nil {
					return nil, nil, err
				}
				termIV, err = ivMul(termIV, pw)
				if err != nil {
					return nil, nil, err
				}
			}
		}
		var err error
		acc, err = ivAdd(acc, termIV)
		if err != nil {
			return nil, nil, err
		}
	}
	acc.lo.Sub(acc.lo, rem)
	acc.hi.Add(acc.hi, rem)
	if err := checkRatBits(acc.lo, "taylor_interval.result"); err != nil {
		return nil, nil, err
	}
	if err := checkRatBits(acc.hi, "taylor_interval.result"); err != nil {
		return nil, nil, err
	}
	return acc.lo, acc.hi, nil
}

func permSign(perm []int) (int, error) {
	n := len(perm)
	seen := make([]bool, n)
	for i, p := range perm {
		if p < 0 || p >= n || seen[p] {
			return 0, fmt.Errorf("invalid permutation at index %d (value %d)", i, p)
		}
		seen[p] = true
	}
	inversions := 0
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if perm[i] > perm[j] {
				inversions++
			}
		}
	}
	if inversions%2 == 0 {
		return 1, nil
	}
	return -1, nil
}

func verifyExactAlgebra(c *ExactAlgebraCert) (*big.Rat, *big.Rat, error) {
	n := len(c.MatrixA)
	A, err := parseRatMat(c.MatrixA, n, n, "exact_algebra.matrix_a")
	if err != nil {
		return nil, nil, err
	}
	switch c.Mode {
	case "eigenpair":
		v, err := parseRatVec(c.VectorV, "exact_algebra.vector_v")
		if err != nil {
			return nil, nil, err
		}
		if len(v) != n {
			return nil, nil, fmt.Errorf("exact_algebra.vector_v length %d != %d", len(v), n)
		}
		nonZero := false
		for _, vi := range v {
			if vi.Sign() != 0 {
				nonZero = true
				break
			}
		}
		if !nonZero {
			return nil, nil, fmt.Errorf("exact_algebra.vector_v must be non-zero")
		}
		lam, err := parseExactRat(c.Eigenvalue, "exact_algebra.eigenvalue")
		if err != nil {
			return nil, nil, err
		}
		for i := 0; i < n; i++ {
			lhs := dotRat(A[i], v)
			rhs := new(big.Rat).Mul(lam, v[i])
			if lhs.Cmp(rhs) != 0 {
				return nil, nil, fmt.Errorf("exact_algebra eigenpair mismatch at row %d: (A v)[%d]=%s != lambda*v[%d]=%s",
					i, i, formatCanonicalRat(lhs), i, formatCanonicalRat(rhs))
			}
		}
		return new(big.Rat).Set(lam), new(big.Rat).Set(lam), nil

	case "lu_det":
		L, err := parseRatMat(c.MatrixL, n, n, "exact_algebra.matrix_l")
		if err != nil {
			return nil, nil, err
		}
		U, err := parseRatMat(c.MatrixU, n, n, "exact_algebra.matrix_u")
		if err != nil {
			return nil, nil, err
		}
		if len(c.Perm) != n {
			return nil, nil, fmt.Errorf("exact_algebra.perm length %d != %d", len(c.Perm), n)
		}
		sgn, err := permSign(c.Perm)
		if err != nil {
			return nil, nil, fmt.Errorf("exact_algebra.perm: %w", err)
		}
		detClaim, err := parseExactRat(c.DetValue, "exact_algebra.det_value")
		if err != nil {
			return nil, nil, err
		}
		one := big.NewRat(1, 1)
		for i := 0; i < n; i++ {
			if L[i][i].Cmp(one) != 0 {
				return nil, nil, fmt.Errorf("exact_algebra.matrix_l[%d][%d] must be 1 (got %s)", i, i, formatCanonicalRat(L[i][i]))
			}
			for j := i + 1; j < n; j++ {
				if L[i][j].Sign() != 0 {
					return nil, nil, fmt.Errorf("exact_algebra.matrix_l[%d][%d] must be 0 (not lower triangular)", i, j)
				}
			}
			for j := 0; j < i; j++ {
				if U[i][j].Sign() != 0 {
					return nil, nil, fmt.Errorf("exact_algebra.matrix_u[%d][%d] must be 0 (not upper triangular)", i, j)
				}
			}
		}
		// Check P A = L U where row i of P A is A[perm[i]].
		prod := new(big.Rat)
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				sum := new(big.Rat)
				for k := 0; k < n; k++ {
					prod.Mul(L[i][k], U[k][j])
					sum.Add(sum, prod)
				}
				if sum.Cmp(A[c.Perm[i]][j]) != 0 {
					return nil, nil, fmt.Errorf("exact_algebra PA=LU mismatch at (%d,%d): (LU)=%s != (PA)=%s",
						i, j, formatCanonicalRat(sum), formatCanonicalRat(A[c.Perm[i]][j]))
				}
			}
		}
		det := big.NewRat(int64(sgn), 1)
		for i := 0; i < n; i++ {
			det.Mul(det, U[i][i])
		}
		if det.Cmp(detClaim) != 0 {
			return nil, nil, fmt.Errorf("exact_algebra det_value %s != computed %s", formatCanonicalRat(detClaim), formatCanonicalRat(det))
		}
		return det, new(big.Rat).Set(det), nil

	default:
		return nil, nil, fmt.Errorf("unsupported exact_algebra.mode %q (expected eigenpair or lu_det)", c.Mode)
	}
}
