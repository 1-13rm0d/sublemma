package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

const (
	farkasMaxVars        = 16
	farkasMaxConstraints = 32
	farkasMaxPivots      = 500
	farkasMaxBitLen      = 4096
	farkasHelperNS       = "_sublemma_t0_farkas"
	farkasHelperThm      = "cert"
)

type farkasConstraintSpec struct {
	Label  string   `json:"label,omitempty"`
	Kind   string   `json:"kind"`
	Coeffs []string `json:"coeffs"`
	RHS    string   `json:"rhs"`
}

type farkasJSONSpec struct {
	Mode        string                 `json:"mode"`
	NumVars     int                    `json:"num_vars"`
	NonnegVars  bool                   `json:"nonneg_vars,omitempty"`
	Constraints []farkasConstraintSpec `json:"constraints"`
	Multipliers []string               `json:"multipliers"`
	Objective   []string               `json:"objective,omitempty"`
	Sense       string                 `json:"sense,omitempty"`
	Bound       string                 `json:"bound,omitempty"`
	Namespace   string                 `json:"namespace,omitempty"`
	Theorem     string                 `json:"theorem,omitempty"`
}

type linForm struct {
	coeffs   []*big.Rat
	constant *big.Rat
}

type parsedLinearConstraint struct {
	hypName string // binder or introduced intro name
	kind    string // "le", "ge", "eq"
	coeffs  []*big.Rat
	rhs     *big.Rat
}

type parsedFarkasGoal struct {
	vectorMode bool
	vectorName string
	varNames   []string
	numVars    int
	nonnegVars bool
	nonnegHyp  string

	constraints []parsedLinearConstraint
	mode        string // "infeasible" or "bound"
	sense       string // "ub" or "lb"
	objective   []*big.Rat
	bound       *big.Rat
	implNames   []string
}

func newLinForm(n int) linForm {
	c := make([]*big.Rat, n)
	for i := range c {
		c[i] = new(big.Rat)
	}
	return linForm{coeffs: c, constant: new(big.Rat)}
}

func cloneRat(r *big.Rat) *big.Rat {
	return new(big.Rat).Set(r)
}

func formatStrictRat(r *big.Rat) string {
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

// adaptFarkasCert extracts small exact rational linear infeasibility or
// linear-bound Lean goals into a farkas-cert JSON spec with computed exact
// math/big.Rat dual multipliers, verifies the emitted certificate against
// the extracted problem, and bridges it to the exact input theorem signature.
func adaptFarkasCert(stmt *parsedStmt) (*adaptedPlan, bool) {
	view, ok := matchingView(stmt)
	if !ok {
		return nil, false
	}
	for _, ns := range stmt.namespaces {
		if ns == farkasHelperNS {
			return nil, false
		}
	}
	for _, b := range view.binders {
		for _, name := range b.names {
			if strings.HasPrefix(name, "_sublemma_t0_") || strings.HasPrefix(name, "_farkas_") {
				return nil, false
			}
		}
	}
	var intros []string
	for _, b := range view.binders[len(stmt.binders):] {
		intros = append(intros, b.names...)
	}
	goal, ok := parseFarkasGoal(view)
	if !ok {
		return nil, false
	}
	goal.implNames = append(intros, goal.implNames...)
	mults, ok := solveFarkasDual(goal)
	if !ok {
		return nil, false
	}

	spec := farkasJSONSpec{
		Mode:        goal.mode,
		NumVars:     goal.numVars,
		NonnegVars:  goal.nonnegVars,
		Constraints: make([]farkasConstraintSpec, len(goal.constraints)),
		Multipliers: make([]string, len(mults)),
		Namespace:   farkasHelperNS,
		Theorem:     farkasHelperThm,
	}
	for i, c := range goal.constraints {
		cs := make([]string, goal.numVars)
		for j := 0; j < goal.numVars; j++ {
			cs[j] = formatStrictRat(c.coeffs[j])
		}
		spec.Constraints[i] = farkasConstraintSpec{
			Kind:   c.kind,
			Coeffs: cs,
			RHS:    formatStrictRat(c.rhs),
		}
		spec.Multipliers[i] = formatStrictRat(mults[i])
	}
	if goal.mode == "bound" {
		spec.Sense = goal.sense
		spec.Objective = make([]string, goal.numVars)
		for j := 0; j < goal.numVars; j++ {
			spec.Objective[j] = formatStrictRat(goal.objective[j])
		}
		spec.Bound = formatStrictRat(goal.bound)
	}

	rawJSON, err := json.Marshal(spec)
	if err != nil {
		return nil, false
	}

	return &adaptedPlan{
		toolName:    "farkas-cert",
		nativeQuery: "farkas-cert " + string(rawJSON),
		refute:      false,
		verifyAndBind: func(code string) (string, string, error) {
			if err := verifyFarkasEmittedCert(code, goal); err != nil {
				return "", "", err
			}
			bridged, err := bridgeFarkasCert(stmt, view, goal, code)
			if err != nil {
				return "", "", err
			}
			bridgedPol := artifactPolicy{
				allowMathlibImports: true,
				allowPrivateThmNS:   farkasHelperNS,
				allowPrivateThmName: farkasHelperThm,
			}
			if err := verifyExactTheoremMatch(stmt, bridged, bridgedPol); err != nil {
				return "", "", err
			}
			return bridged, stmt.fullName, nil
		},
	}, true
}

func isRatType(toks []lexTok) bool {
	toks = stripOuterParens(toks)
	return len(toks) == 1 && (toks[0].text == "ℚ" || toks[0].text == "Rat")
}

func matchFinRatFunType(toks []lexTok) (int, bool) {
	toks = stripOuterParens(toks)
	// Fin N → ℚ  or  Fin N -> Rat
	if len(toks) == 4 && toks[0].text == "Fin" && (toks[2].text == "→" || toks[2].text == "->") && (toks[3].text == "ℚ" || toks[3].text == "Rat") {
		n, ok := parsePosNat(toks[1])
		if ok && n <= farkasMaxVars {
			return n, true
		}
	}
	return 0, false
}

func parseFarkasGoal(stmt *parsedStmt) (*parsedFarkasGoal, bool) {
	if len(stmt.binders) == 0 {
		return nil, false
	}
	g := &parsedFarkasGoal{}
	var varIndex map[string]int

	// Phase 1: parse variable binders first, then hypothesis binders.
	bIdx := 0
	if len(stmt.binders[0].names) == 1 {
		if n, ok := matchFinRatFunType(stmt.binders[0].typeTokens); ok {
			g.vectorMode = true
			g.vectorName = stmt.binders[0].names[0]
			g.numVars = n
			bIdx = 1
		}
	}
	if !g.vectorMode {
		varIndex = map[string]int{}
		for bIdx < len(stmt.binders) && isRatType(stmt.binders[bIdx].typeTokens) {
			for _, name := range stmt.binders[bIdx].names {
				if _, dup := varIndex[name]; dup {
					return nil, false
				}
				varIndex[name] = len(g.varNames)
				g.varNames = append(g.varNames, name)
			}
			bIdx++
		}
		g.numVars = len(g.varNames)
	}
	if g.numVars < 1 || g.numVars > farkasMaxVars {
		return nil, false
	}

	// Each implication introduces one proof, even for nested conjunctions.
	chain := splitTopLevelImplies(stmt.typeTokens)
	conclToks := stripOuterParens(chain[len(chain)-1])
	hyps := stmt.binders[bIdx:]
	for idx, h := range chain[:len(chain)-1] {
		name := fmt.Sprintf("_farkas_ih%d", idx)
		g.implNames = append(g.implNames, name)
		hyps = append(hyps, stmtBinder{names: []string{name}, typeTokens: h})
	}
	for _, b := range hyps {
		if len(b.names) != 1 {
			return nil, false
		}
		leaves := conjuncts(b.typeTokens, b.names[0], 0)
		if len(leaves) == 0 {
			return nil, false
		}
		for _, leaf := range leaves {
			if g.vectorMode && matchVectorNonneg(leaf.typeTokens, g.vectorName, g.numVars) {
				if g.nonnegVars {
					return nil, false
				}
				g.nonnegVars = true
				g.nonnegHyp = leaf.names[0]
				continue
			}
			c, ok := parseLinearConstraintToks(leaf.typeTokens, g.vectorMode, g.vectorName, varIndex, g.numVars)
			if !ok {
				return nil, false
			}
			c.hypName = leaf.names[0]
			g.constraints = append(g.constraints, c)
		}
	}
	if len(g.constraints) == 0 || len(g.constraints) > farkasMaxConstraints {
		return nil, false
	}

	// Parse conclusion: False, or linear ≤ / ≥ bound.
	if len(conclToks) == 1 && conclToks[0].text == "False" {
		g.mode = "infeasible"
		return g, true
	}
	c, ok := parseLinearConstraintToks(conclToks, g.vectorMode, g.vectorName, varIndex, g.numVars)
	if !ok || (c.kind != "le" && c.kind != "ge") {
		return nil, false
	}
	g.mode = "bound"
	if c.kind == "le" {
		g.sense = "ub"
	} else {
		g.sense = "lb"
	}
	g.objective = c.coeffs
	g.bound = c.rhs
	return g, true
}

func matchVectorNonneg(toks []lexTok, vecName string, n int) bool {
	toks = stripOuterParens(toks)
	if len(toks) < 5 || toks[0].text != "∀" {
		return false
	}
	commaIdx := -1
	depth := 0
	for i := 1; i < len(toks); i++ {
		switch toks[i].text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case ",":
			if depth == 0 {
				commaIdx = i
			}
		}
		if commaIdx >= 0 {
			break
		}
	}
	if commaIdx <= 1 || commaIdx+1 >= len(toks) {
		return false
	}
	head := stripOuterParens(toks[1:commaIdx])
	var jName string
	if len(head) == 1 && isSimpleIdent(head[0].text) {
		jName = head[0].text
	} else if len(head) == 4 && isSimpleIdent(head[0].text) && head[1].text == ":" && head[2].text == "Fin" {
		gotN, ok := parsePosNat(head[3])
		if !ok || gotN != n {
			return false
		}
		jName = head[0].text
	} else {
		return false
	}
	body := stripOuterParens(toks[commaIdx+1:])
	// Expect `(0 : ℚ) ≤ x j` or `0 ≤ x j` or `x j ≥ 0` or `x j ≥ (0 : ℚ)`
	relIdx := -1
	depth = 0
	for i, t := range body {
		switch t.text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case "≤", "<=", "≥", ">=":
			if depth == 0 {
				if relIdx >= 0 {
					return false
				}
				relIdx = i
			}
		}
	}
	if relIdx <= 0 || relIdx+1 >= len(body) {
		return false
	}
	lhs := stripOuterParens(body[:relIdx])
	rhs := stripOuterParens(body[relIdx+1:])
	op := body[relIdx].text
	isZero := func(ts []lexTok) bool {
		ts = stripOuterParens(ts)
		if len(ts) == 1 && ts[0].text == "0" {
			return true
		}
		if len(ts) == 3 && ts[0].text == "0" && ts[1].text == ":" && (ts[2].text == "ℚ" || ts[2].text == "Rat") {
			return true
		}
		return false
	}
	isVecApp := func(ts []lexTok) bool {
		ts = stripOuterParens(ts)
		return len(ts) == 2 && ts[0].text == vecName && ts[1].text == jName
	}
	if (op == "≤" || op == "<=") && isZero(lhs) && isVecApp(rhs) {
		return true
	}
	if (op == "≥" || op == ">=") && isVecApp(lhs) && isZero(rhs) {
		return true
	}
	return false
}

func parseLinearConstraintToks(toks []lexTok, vectorMode bool, vectorName string, varIndex map[string]int, numVars int) (parsedLinearConstraint, bool) {
	toks = stripOuterParens(toks)
	relIdx := -1
	depth := 0
	for i, t := range toks {
		switch t.text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case "≤", "<=", "≥", ">=", "=":
			if depth == 0 {
				if relIdx >= 0 {
					return parsedLinearConstraint{}, false
				}
				relIdx = i
			}
		}
	}
	if relIdx <= 0 || relIdx+1 >= len(toks) {
		return parsedLinearConstraint{}, false
	}
	lhs, err := parseLinearRatExpr(toks[:relIdx], vectorMode, vectorName, varIndex, numVars)
	if err != nil {
		return parsedLinearConstraint{}, false
	}
	rhs, err := parseLinearRatExpr(toks[relIdx+1:], vectorMode, vectorName, varIndex, numVars)
	if err != nil {
		return parsedLinearConstraint{}, false
	}
	// Normalize lhs <op> rhs into (lhs.coeffs - rhs.coeffs) · x <op> (rhs.constant - lhs.constant).
	coeffs := make([]*big.Rat, numVars)
	for j := 0; j < numVars; j++ {
		coeffs[j] = new(big.Rat).Sub(lhs.coeffs[j], rhs.coeffs[j])
	}
	rhsVal := new(big.Rat).Sub(rhs.constant, lhs.constant)
	var kind string
	switch toks[relIdx].text {
	case "≤", "<=":
		kind = "le"
	case "≥", ">=":
		kind = "ge"
	case "=":
		kind = "eq"
	default:
		return parsedLinearConstraint{}, false
	}
	return parsedLinearConstraint{kind: kind, coeffs: coeffs, rhs: rhsVal}, true
}

type linRatParser struct {
	toks       []lexTok
	pos        int
	vectorMode bool
	vectorName string
	varIndex   map[string]int
	numVars    int
}

func parseLinearRatExpr(toks []lexTok, vectorMode bool, vectorName string, varIndex map[string]int, numVars int) (linForm, error) {
	p := &linRatParser{
		toks:       toks,
		vectorMode: vectorMode,
		vectorName: vectorName,
		varIndex:   varIndex,
		numVars:    numVars,
	}
	f, err := p.parseAdd()
	if err != nil {
		return linForm{}, err
	}
	if p.pos != len(p.toks) {
		return linForm{}, errors.New("unexpected trailing tokens in linear expression")
	}
	return f, nil
}

func (p *linRatParser) peek() string {
	if p.pos >= len(p.toks) {
		return ""
	}
	return p.toks[p.pos].text
}

func (p *linRatParser) next() string {
	if p.pos >= len(p.toks) {
		return ""
	}
	s := p.toks[p.pos].text
	p.pos++
	return s
}

func isScalarForm(f linForm) bool {
	for _, c := range f.coeffs {
		if c.Sign() != 0 {
			return false
		}
	}
	return true
}

func scaleForm(f linForm, s *big.Rat) linForm {
	out := newLinForm(len(f.coeffs))
	for i, c := range f.coeffs {
		out.coeffs[i].Mul(c, s)
	}
	out.constant.Mul(f.constant, s)
	return out
}

func (p *linRatParser) parseAdd() (linForm, error) {
	left, err := p.parseMul()
	if err != nil {
		return linForm{}, err
	}
	for p.peek() == "+" || p.peek() == "-" {
		op := p.next()
		right, err := p.parseMul()
		if err != nil {
			return linForm{}, err
		}
		if op == "+" {
			for i := range left.coeffs {
				left.coeffs[i].Add(left.coeffs[i], right.coeffs[i])
			}
			left.constant.Add(left.constant, right.constant)
		} else {
			for i := range left.coeffs {
				left.coeffs[i].Sub(left.coeffs[i], right.coeffs[i])
			}
			left.constant.Sub(left.constant, right.constant)
		}
	}
	return left, nil
}

func (p *linRatParser) parseMul() (linForm, error) {
	left, err := p.parseUnary()
	if err != nil {
		return linForm{}, err
	}
	for p.peek() == "*" || p.peek() == "/" {
		op := p.next()
		right, err := p.parseUnary()
		if err != nil {
			return linForm{}, err
		}
		if op == "*" {
			if isScalarForm(left) {
				left = scaleForm(right, left.constant)
			} else if isScalarForm(right) {
				left = scaleForm(left, right.constant)
			} else {
				return linForm{}, errors.New("nonlinear product of variables")
			}
		} else {
			if !isScalarForm(right) || right.constant.Sign() == 0 {
				return linForm{}, errors.New("division by variable or zero")
			}
			inv := new(big.Rat).Inv(right.constant)
			left = scaleForm(left, inv)
		}
	}
	return left, nil
}

func (p *linRatParser) parseUnary() (linForm, error) {
	if p.peek() == "-" {
		p.next()
		inner, err := p.parseUnary()
		if err != nil {
			return linForm{}, err
		}
		return scaleForm(inner, big.NewRat(-1, 1)), nil
	}
	return p.parseAtom()
}

func (p *linRatParser) parseAtom() (linForm, error) {
	tok := p.peek()
	if tok == "" {
		return linForm{}, errors.New("unexpected end of linear expression")
	}
	if tok == "(" {
		p.next()
		inner, err := p.parseAdd()
		if err != nil {
			return linForm{}, err
		}
		// Allow optional type ascription `: ℚ` or `: Rat` inside parens.
		if p.peek() == ":" {
			p.next()
			if p.peek() != "ℚ" && p.peek() != "Rat" {
				return linForm{}, errors.New("unsupported type ascription: " + p.peek())
			}
			p.next()
		}
		if p.peek() != ")" {
			return linForm{}, errors.New("expected closing parenthesis")
		}
		p.next()
		return inner, nil
	}
	// Non-negative integer literal.
	if strings.Trim(tok, "0123456789") == "" {
		p.next()
		z, ok := new(big.Int).SetString(tok, 10)
		if !ok || z.BitLen() > 256 {
			return linForm{}, errors.New("invalid integer literal")
		}
		f := newLinForm(p.numVars)
		f.constant.SetInt(z)
		return f, nil
	}
	// Vector variable indexing: `x <idx>`
	if p.vectorMode && tok == p.vectorName {
		p.next()
		idxTok := p.peek()
		if idxTok == "" || strings.Trim(idxTok, "0123456789") != "" {
			return linForm{}, errors.New("expected constant index for vector variable")
		}
		idx, err := strconv.Atoi(idxTok)
		if err != nil || idx < 0 || idx >= p.numVars {
			return linForm{}, errors.New("vector index out of bounds")
		}
		p.next()
		f := newLinForm(p.numVars)
		f.coeffs[idx] = big.NewRat(1, 1)
		return f, nil
	}
	// Scalar variable.
	if !p.vectorMode {
		if idx, ok := p.varIndex[tok]; ok {
			p.next()
			f := newLinForm(p.numVars)
			f.coeffs[idx] = big.NewRat(1, 1)
			return f, nil
		}
	}
	return linForm{}, errors.New("unsupported token in linear expression: " + tok)
}

// solveFarkasDual computes exact math/big.Rat dual multipliers for small
// rational linear systems using exact Phase-I / Phase-II Simplex (Bland's rule).
func solveFarkasDual(g *parsedFarkasGoal) ([]*big.Rat, bool) {
	// Normalize each constraint to a_i · x <= b_i (or = b_i for eq).
	// Dual variables u >= 0 map back to original multipliers.
	type colMeta struct {
		constraintIdx int
		sign          int // +1 or -1 in original multiplier space
	}
	var cols [][]*big.Rat
	var costs []*big.Rat
	var meta []colMeta

	n := g.numVars
	for i, c := range g.constraints {
		switch c.kind {
		case "le":
			col := make([]*big.Rat, n)
			for j := 0; j < n; j++ {
				col[j] = cloneRat(c.coeffs[j])
			}
			cols = append(cols, col)
			costs = append(costs, cloneRat(c.rhs))
			meta = append(meta, colMeta{i, +1})
		case "ge":
			// Flip -a·x <= -b; positive dual u corresponds to original multiplier -u <= 0.
			col := make([]*big.Rat, n)
			for j := 0; j < n; j++ {
				col[j] = new(big.Rat).Neg(c.coeffs[j])
			}
			cols = append(cols, col)
			costs = append(costs, new(big.Rat).Neg(c.rhs))
			meta = append(meta, colMeta{i, -1})
		case "eq":
			// Free dual y = u+ - u-.
			colPos := make([]*big.Rat, n)
			colNeg := make([]*big.Rat, n)
			for j := 0; j < n; j++ {
				colPos[j] = cloneRat(c.coeffs[j])
				colNeg[j] = new(big.Rat).Neg(c.coeffs[j])
			}
			cols = append(cols, colPos, colNeg)
			costs = append(costs, cloneRat(c.rhs), new(big.Rat).Neg(c.rhs))
			meta = append(meta, colMeta{i, +1}, colMeta{i, -1})
		}
	}
	numDualVars := len(cols)

	// Surplus variables s_j >= 0 when NonnegVars is true: (A^T y)_j - s_j = target_j.
	if g.nonnegVars {
		for j := 0; j < n; j++ {
			col := make([]*big.Rat, n)
			for k := 0; k < n; k++ {
				col[k] = new(big.Rat)
			}
			col[j] = big.NewRat(-1, 1)
			cols = append(cols, col)
			costs = append(costs, new(big.Rat))
		}
	}

	var u []*big.Rat
	var ok bool
	if g.mode == "infeasible" {
		// Equality system: A^T y (- s) = 0 (n rows) and b^T y = -1 (1 row).
		mRows := n + 1
		numCols := len(cols)
		A := make([][]*big.Rat, mRows)
		b := make([]*big.Rat, mRows)
		for j := 0; j < n; j++ {
			A[j] = make([]*big.Rat, numCols)
			for c := 0; c < numCols; c++ {
				A[j][c] = cloneRat(cols[c][j])
			}
			b[j] = new(big.Rat)
		}
		A[n] = make([]*big.Rat, numCols)
		for c := 0; c < numCols; c++ {
			A[n][c] = cloneRat(costs[c])
		}
		b[n] = big.NewRat(-1, 1)

		u, ok = solveLinearFeasibility(A, b)
		if !ok {
			return nil, false
		}
	} else {
		// mode == "bound": minimize costs·u subject to A^T y (- s) = target, u >= 0,
		// seeking costs·u <= thresh.
		target := make([]*big.Rat, n)
		var thresh *big.Rat
		if g.sense == "ub" {
			for j := 0; j < n; j++ {
				target[j] = cloneRat(g.objective[j])
			}
			thresh = cloneRat(g.bound)
		} else {
			for j := 0; j < n; j++ {
				target[j] = new(big.Rat).Neg(g.objective[j])
			}
			thresh = new(big.Rat).Neg(g.bound)
		}
		numCols := len(cols)
		A := make([][]*big.Rat, n)
		for j := 0; j < n; j++ {
			A[j] = make([]*big.Rat, numCols)
			for c := 0; c < numCols; c++ {
				A[j][c] = cloneRat(cols[c][j])
			}
		}
		u, ok = solveLinearMinBound(A, target, costs, thresh)
		if !ok {
			return nil, false
		}
	}

	// Reconstruct original multipliers per constraint.
	mults := make([]*big.Rat, len(g.constraints))
	for i := range mults {
		mults[i] = new(big.Rat)
	}
	for k := 0; k < numDualVars; k++ {
		if u[k].Sign() == 0 {
			continue
		}
		m := meta[k]
		if m.sign > 0 {
			mults[m.constraintIdx].Add(mults[m.constraintIdx], u[k])
		} else {
			mults[m.constraintIdx].Sub(mults[m.constraintIdx], u[k])
		}
	}
	if !selfVerifyFarkasDual(g, mults) {
		return nil, false
	}
	return mults, true
}

func ratExceedsBits(r *big.Rat) bool {
	return r.Num().BitLen() > farkasMaxBitLen || r.Denom().BitLen() > farkasMaxBitLen
}

// simplexTableau solves Phase-I / Phase-II exact rational LP in standard form:
// min c·x s.t. A x = b, x >= 0.
type simplexTableau struct {
	m, n  int
	tab   [][]*big.Rat // (m+1) x (n+1); last row is objective, last col is RHS
	basis []int
}

func (st *simplexTableau) pivot(row, col int) bool {
	piv := cloneRat(st.tab[row][col])
	if piv.Sign() == 0 {
		return false
	}
	inv := new(big.Rat).Inv(piv)
	for j := 0; j <= st.n; j++ {
		st.tab[row][j].Mul(st.tab[row][j], inv)
		if ratExceedsBits(st.tab[row][j]) {
			return false
		}
	}
	for i := 0; i <= st.m; i++ {
		if i == row {
			continue
		}
		factor := st.tab[i][col]
		if factor.Sign() == 0 {
			continue
		}
		f := cloneRat(factor)
		for j := 0; j <= st.n; j++ {
			if st.tab[row][j].Sign() == 0 {
				continue
			}
			tmp := new(big.Rat).Mul(f, st.tab[row][j])
			st.tab[i][j].Sub(st.tab[i][j], tmp)
			if ratExceedsBits(st.tab[i][j]) {
				return false
			}
		}
	}
	st.basis[row] = col
	return true
}

// runPhase1 finds a basic feasible solution for A x = b, x >= 0.
// Returns the tableau with artificial variables removed (or zero-valued) on success.
func buildPhase1(A [][]*big.Rat, b []*big.Rat) (*simplexTableau, bool) {
	m := len(A)
	origN := len(A[0])
	totalN := origN + m
	tab := make([][]*big.Rat, m+1)
	basis := make([]int, m)
	for i := 0; i < m; i++ {
		tab[i] = make([]*big.Rat, totalN+1)
		flip := b[i].Sign() < 0
		for j := 0; j < origN; j++ {
			v := cloneRat(A[i][j])
			if flip {
				v.Neg(v)
			}
			tab[i][j] = v
		}
		for k := 0; k < m; k++ {
			if k == i {
				tab[i][origN+k] = big.NewRat(1, 1)
			} else {
				tab[i][origN+k] = new(big.Rat)
			}
		}
		rhs := cloneRat(b[i])
		if flip {
			rhs.Neg(rhs)
		}
		tab[i][totalN] = rhs
		basis[i] = origN + i
	}
	// Phase-I objective: minimize sum of artificial vars.
	// Row m stores reduced costs (c_j - c_B^T B^-1 A_j) and -obj in RHS.
	tab[m] = make([]*big.Rat, totalN+1)
	for j := 0; j <= totalN; j++ {
		tab[m][j] = new(big.Rat)
	}
	for i := 0; i < m; i++ {
		for j := 0; j < origN; j++ {
			tab[m][j].Sub(tab[m][j], tab[i][j])
		}
		tab[m][totalN].Sub(tab[m][totalN], tab[i][totalN])
	}

	st := &simplexTableau{m: m, n: totalN, tab: tab, basis: basis}
	for iter := 0; iter < farkasMaxPivots; iter++ {
		// Bland's rule: smallest index with strictly negative reduced cost.
		enter := -1
		for j := 0; j < totalN; j++ {
			if st.tab[m][j].Sign() < 0 {
				enter = j
				break
			}
		}
		if enter < 0 {
			break
		}
		leave := -1
		var bestRatio *big.Rat
		for i := 0; i < m; i++ {
			if st.tab[i][enter].Sign() > 0 {
				ratio := new(big.Rat).Quo(st.tab[i][totalN], st.tab[i][enter])
				if leave < 0 || ratio.Cmp(bestRatio) < 0 || (ratio.Cmp(bestRatio) == 0 && st.basis[i] < st.basis[leave]) {
					leave = i
					bestRatio = ratio
				}
			}
		}
		if leave < 0 {
			return nil, false
		}
		if !st.pivot(leave, enter) {
			return nil, false
		}
	}

	// Phase-I optimal objective must be 0 (tab[m][totalN] == 0).
	if st.tab[m][totalN].Sign() != 0 {
		return nil, false
	}

	// Pivot out any zero-valued artificial variables remaining in basis.
	for i := 0; i < m; i++ {
		if st.basis[i] >= origN {
			if st.tab[i][totalN].Sign() != 0 {
				return nil, false
			}
			for j := 0; j < origN; j++ {
				if st.tab[i][j].Sign() != 0 {
					if !st.pivot(i, j) {
						return nil, false
					}
					break
				}
			}
		}
	}

	// Strip artificial columns (keeping only non-redundant rows with original basis vars).
	var keepRows []int
	for i := 0; i < m; i++ {
		if st.basis[i] < origN {
			keepRows = append(keepRows, i)
		}
	}
	newM := len(keepRows)
	reduced := make([][]*big.Rat, newM+1)
	newBasis := make([]int, newM)
	for ri, oldI := range keepRows {
		reduced[ri] = make([]*big.Rat, origN+1)
		for j := 0; j < origN; j++ {
			reduced[ri][j] = cloneRat(st.tab[oldI][j])
		}
		reduced[ri][origN] = cloneRat(st.tab[oldI][totalN])
		newBasis[ri] = st.basis[oldI]
	}
	reduced[newM] = make([]*big.Rat, origN+1)
	for j := 0; j <= origN; j++ {
		reduced[newM][j] = new(big.Rat)
	}
	return &simplexTableau{m: newM, n: origN, tab: reduced, basis: newBasis}, true
}

func (st *simplexTableau) extractSolution() []*big.Rat {
	x := make([]*big.Rat, st.n)
	for j := range x {
		x[j] = new(big.Rat)
	}
	for i := 0; i < st.m; i++ {
		x[st.basis[i]] = cloneRat(st.tab[i][st.n])
	}
	return x
}

func solveLinearFeasibility(A [][]*big.Rat, b []*big.Rat) ([]*big.Rat, bool) {
	st, ok := buildPhase1(A, b)
	if !ok {
		return nil, false
	}
	return st.extractSolution(), true
}

func solveLinearMinBound(A [][]*big.Rat, b, costs []*big.Rat, thresh *big.Rat) ([]*big.Rat, bool) {
	st, ok := buildPhase1(A, b)
	if !ok {
		return nil, false
	}
	// Set Phase-II objective row: reduced costs c_j - c_B^T B^-1 A_j, RHS = -obj.
	for j := 0; j < st.n; j++ {
		st.tab[st.m][j] = cloneRat(costs[j])
	}
	st.tab[st.m][st.n] = new(big.Rat)
	for i := 0; i < st.m; i++ {
		cb := costs[st.basis[i]]
		if cb.Sign() == 0 {
			continue
		}
		for j := 0; j <= st.n; j++ {
			if st.tab[i][j].Sign() == 0 {
				continue
			}
			tmp := new(big.Rat).Mul(cb, st.tab[i][j])
			st.tab[st.m][j].Sub(st.tab[st.m][j], tmp)
		}
	}

	for iter := 0; iter < farkasMaxPivots; iter++ {
		curObj := new(big.Rat).Neg(st.tab[st.m][st.n])
		if curObj.Cmp(thresh) <= 0 {
			x := st.extractSolution()
			if hasAnyNonZero(x) {
				return x, true
			}
		}
		enter := -1
		for j := 0; j < st.n; j++ {
			if st.tab[st.m][j].Sign() < 0 {
				enter = j
				break
			}
		}
		if enter < 0 {
			break
		}
		leave := -1
		var bestRatio *big.Rat
		for i := 0; i < st.m; i++ {
			if st.tab[i][enter].Sign() > 0 {
				ratio := new(big.Rat).Quo(st.tab[i][st.n], st.tab[i][enter])
				if leave < 0 || ratio.Cmp(bestRatio) < 0 || (ratio.Cmp(bestRatio) == 0 && st.basis[i] < st.basis[leave]) {
					leave = i
					bestRatio = ratio
				}
			}
		}
		if leave < 0 {
			// Unbounded below along ray d >= 0 with d[enter] = 1, d[basis[i]] = -tab[i][enter] >= 0.
			// Choose exact step t > 0 so curObj + t * tab[m][enter] <= thresh.
			rc := st.tab[st.m][enter] // < 0
			gap := new(big.Rat).Sub(curObj, thresh)
			t := big.NewRat(1, 1)
			if gap.Sign() > 0 {
				t = new(big.Rat).Quo(gap, new(big.Rat).Neg(rc))
			}
			x := st.extractSolution()
			x[enter].Add(x[enter], t)
			for i := 0; i < st.m; i++ {
				if st.tab[i][enter].Sign() < 0 {
					delta := new(big.Rat).Mul(t, new(big.Rat).Neg(st.tab[i][enter]))
					x[st.basis[i]].Add(x[st.basis[i]], delta)
				}
			}
			return x, true
		}
		if !st.pivot(leave, enter) {
			return nil, false
		}
	}

	curObj := new(big.Rat).Neg(st.tab[st.m][st.n])
	if curObj.Cmp(thresh) <= 0 {
		x := st.extractSolution()
		if hasAnyNonZero(x) {
			return x, true
		}
	}
	return nil, false
}

func hasAnyNonZero(xs []*big.Rat) bool {
	for _, x := range xs {
		if x.Sign() != 0 {
			return true
		}
	}
	return false
}

// selfVerifyFarkasDual independently checks the exact Farkas / weak-duality
// conditions matching tools/farkas-cert/cert.go.
func selfVerifyFarkasDual(g *parsedFarkasGoal, mults []*big.Rat) bool {
	if len(mults) != len(g.constraints) {
		return false
	}
	combCoeff := make([]*big.Rat, g.numVars)
	for j := range combCoeff {
		combCoeff[j] = new(big.Rat)
	}
	combRHS := new(big.Rat)
	active := 0
	for i, c := range g.constraints {
		y := mults[i]
		if y.Sign() == 0 {
			continue
		}
		active++
		switch c.kind {
		case "le":
			if y.Sign() < 0 {
				return false
			}
			for j := 0; j < g.numVars; j++ {
				combCoeff[j].Add(combCoeff[j], new(big.Rat).Mul(y, c.coeffs[j]))
			}
			combRHS.Add(combRHS, new(big.Rat).Mul(y, c.rhs))
		case "ge":
			if y.Sign() > 0 {
				return false
			}
			// -y >= 0 applied to (-a·x <= -b) gives y*a·x <= y*b.
			for j := 0; j < g.numVars; j++ {
				combCoeff[j].Add(combCoeff[j], new(big.Rat).Mul(y, c.coeffs[j]))
			}
			combRHS.Add(combRHS, new(big.Rat).Mul(y, c.rhs))
		case "eq":
			for j := 0; j < g.numVars; j++ {
				combCoeff[j].Add(combCoeff[j], new(big.Rat).Mul(y, c.coeffs[j]))
			}
			combRHS.Add(combRHS, new(big.Rat).Mul(y, c.rhs))
		default:
			return false
		}
	}
	if active == 0 {
		return false
	}
	if g.mode == "infeasible" {
		for j := 0; j < g.numVars; j++ {
			if g.nonnegVars {
				if combCoeff[j].Sign() < 0 {
					return false
				}
			} else if combCoeff[j].Sign() != 0 {
				return false
			}
		}
		return combRHS.Sign() < 0
	}
	if g.sense == "ub" {
		for j := 0; j < g.numVars; j++ {
			if g.nonnegVars {
				if combCoeff[j].Cmp(g.objective[j]) < 0 {
					return false
				}
			} else if combCoeff[j].Cmp(g.objective[j]) != 0 {
				return false
			}
		}
		return combRHS.Cmp(g.bound) <= 0
	}
	for j := 0; j < g.numVars; j++ {
		negC := new(big.Rat).Neg(combCoeff[j])
		if g.nonnegVars {
			if negC.Cmp(g.objective[j]) > 0 {
				return false
			}
		} else if negC.Cmp(g.objective[j]) != 0 {
			return false
		}
	}
	return new(big.Rat).Neg(combRHS).Cmp(g.bound) >= 0
}

// verifyFarkasEmittedCert parses the Lean file emitted by farkas-cert and
// verifies that its sole public theorem matches our exact extracted LP spec.
func verifyFarkasEmittedCert(code string, goal *parsedFarkasGoal) error {
	pub, err := extractPublicTheorem(code, artifactPolicy{allowMathlibImports: true})
	if err != nil {
		return err
	}
	wantDecl := farkasHelperNS + "." + farkasHelperThm
	if pub.fullName != wantDecl {
		return fmt.Errorf("farkas-cert theorem mismatch: got %s, want %s", pub.fullName, wantDecl)
	}
	emittedGoal, ok := parseFarkasGoal(pub)
	if !ok {
		return errors.New("farkas-cert emitted theorem does not match expected linear form")
	}
	if !emittedGoal.vectorMode || emittedGoal.numVars != goal.numVars || emittedGoal.nonnegVars != goal.nonnegVars {
		return errors.New("farkas-cert emitted theorem dimension or nonnegativity mismatch")
	}
	if emittedGoal.mode != goal.mode || emittedGoal.sense != goal.sense {
		return errors.New("farkas-cert emitted theorem mode or sense mismatch")
	}
	if len(emittedGoal.constraints) != len(goal.constraints) {
		return errors.New("farkas-cert emitted theorem constraint count mismatch")
	}
	for i := range goal.constraints {
		if emittedGoal.constraints[i].kind != goal.constraints[i].kind ||
			emittedGoal.constraints[i].rhs.Cmp(goal.constraints[i].rhs) != 0 {
			return fmt.Errorf("farkas-cert emitted constraint %d mismatch", i)
		}
		for j := 0; j < goal.numVars; j++ {
			if emittedGoal.constraints[i].coeffs[j].Cmp(goal.constraints[i].coeffs[j]) != 0 {
				return fmt.Errorf("farkas-cert emitted constraint %d coeff %d mismatch", i, j)
			}
		}
	}
	if goal.mode == "bound" {
		if emittedGoal.bound.Cmp(goal.bound) != 0 {
			return errors.New("farkas-cert emitted bound mismatch")
		}
		for j := 0; j < goal.numVars; j++ {
			if emittedGoal.objective[j].Cmp(goal.objective[j]) != 0 {
				return fmt.Errorf("farkas-cert emitted objective coeff %d mismatch", j)
			}
		}
	}
	return nil
}

// bridgeFarkasCert privatizes the verified farkas-cert helper theorem and wraps
// it with a single public theorem having the exact input statement signature.
func bridgeFarkasCert(stmt, view *parsedStmt, goal *parsedFarkasGoal, certCode string) (string, error) {
	toks, err := lexLeanTokens(certCode)
	if err != nil {
		return "", err
	}
	thmOffset := -1
	for i := 0; i+1 < len(toks); i++ {
		if toks[i].text == "theorem" && toks[i+1].text == farkasHelperThm {
			if i > 0 && toks[i-1].text == "private" {
				continue
			}
			if thmOffset >= 0 {
				return "", errors.New("multiple farkas-cert helper theorems")
			}
			thmOffset = toks[i].start
		}
	}
	if thmOffset < 0 {
		return "", errors.New("cannot locate unique farkas-cert helper theorem")
	}
	privatized := certCode[:thmOffset] + "private " + certCode[thmOffset:]

	var b strings.Builder
	b.WriteString(strings.TrimRight(privatized, "\n"))
	b.WriteString("\n\n")
	for _, ns := range stmt.namespaces {
		fmt.Fprintf(&b, "namespace %s\n", ns)
	}
	b.WriteString(stmt.rawHeader)
	b.WriteString(" := by\n")
	// Otherwise intro can consume a let definition instead of a binder.
	if mentions(stmt.typeTokens, "let") {
		fmt.Fprintf(&b, "  change %s\n", strings.Join(tokTexts(view.unfoldedType), " "))
	}
	if len(goal.implNames) > 0 {
		fmt.Fprintf(&b, "  intro %s\n", strings.Join(goal.implNames, " "))
	}

	// Make zeta reduction explicit before linarith inspects hypotheses.
	for i, h := range stmt.binders {
		if mentions(h.typeTokens, "let") {
			fmt.Fprintf(&b, "  change %s at %s\n", strings.Join(tokTexts(view.binders[i].typeTokens), " "), strings.Join(h.names, " "))
		}
	}
	var vecExpr string
	var simpLemmas []string
	if goal.vectorMode {
		vecExpr = goal.vectorName
	} else {
		var arms []string
		for j, name := range goal.varNames {
			arms = append(arms, fmt.Sprintf("| %d => %s", j, name))
		}
		arms = append(arms, "| _ => 0")
		fmt.Fprintf(&b, "  let _sublemma_t0_fk_x : Fin %d → ℚ := fun _sublemma_t0_fk_i => match _sublemma_t0_fk_i.1 with %s\n", goal.numVars, strings.Join(arms, " "))
		vecExpr = "_sublemma_t0_fk_x"
		for j, name := range goal.varNames {
			lname := fmt.Sprintf("_sublemma_t0_fk_v%d", j)
			fmt.Fprintf(&b, "  have %s : %s %d = %s := rfl\n", lname, vecExpr, j, name)
			simpLemmas = append(simpLemmas, lname)
		}
	}

	simpPrefix := ""
	if len(simpLemmas) > 0 {
		simpPrefix = fmt.Sprintf("simp only [%s]; ", strings.Join(simpLemmas, ", "))
	}

	var callArgs []string
	callArgs = append(callArgs, vecExpr)
	if goal.nonnegVars {
		callArgs = append(callArgs, fmt.Sprintf("(by intro _sublemma_t0_fk_j; linarith [%s _sublemma_t0_fk_j])", goal.nonnegHyp))
	}
	for _, c := range goal.constraints {
		if c.kind == "eq" {
			arg := fmt.Sprintf("(le_antisymm (by %slinarith [%s]) (by %slinarith [%s]))", simpPrefix, c.hypName, simpPrefix, c.hypName)
			callArgs = append(callArgs, arg)
		} else {
			arg := fmt.Sprintf("(by %slinarith [%s])", simpPrefix, c.hypName)
			callArgs = append(callArgs, arg)
		}
	}
	fmt.Fprintf(&b, "  have _sublemma_t0_fk_res := %s.%s %s\n", farkasHelperNS, farkasHelperThm, strings.Join(callArgs, " "))
	if goal.mode == "infeasible" {
		b.WriteString("  exact _sublemma_t0_fk_res\n")
	} else if goal.vectorMode {
		b.WriteString("  linarith [_sublemma_t0_fk_res]\n")
	} else {
		fmt.Fprintf(&b, "  simp only [%s] at _sublemma_t0_fk_res\n", strings.Join(simpLemmas, ", "))
		b.WriteString("  linarith [_sublemma_t0_fk_res]\n")
	}
	for i := len(stmt.namespaces) - 1; i >= 0; i-- {
		fmt.Fprintf(&b, "end %s\n", stmt.namespaces[i])
	}
	return b.String(), nil
}
