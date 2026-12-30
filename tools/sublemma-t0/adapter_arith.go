package main

import (
	"encoding/json"
	"errors"
	"math/big"
	"strings"
	"unicode"
)

const (
	arithMaxDomainSpan = 1_000_000
	arithMaxNodes      = 1_000_000
	arithMaxBits       = 256
)

type arithTargetTheorem struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

type arithVarSpec struct {
	Name   string `json:"name"`
	Domain string `json:"domain"`
	Min    string `json:"min"`
	Max    string `json:"max"`
}

type arithSpec struct {
	ID        string              `json:"id"`
	Mode      string              `json:"mode"`
	Target    *arithTargetTheorem `json:"target_theorem"`
	Imports   []string            `json:"imports,omitempty"`
	Vars      []arithVarSpec      `json:"vars"`
	Guards    []any               `json:"guards"`
	Predicate any                 `json:"predicate"`
	MaxNodes  uint64              `json:"max_nodes"`
	MaxBits   int                 `json:"max_bits"`
}

type arithVarInfo struct {
	name     string
	domain   string // "nat", "int", or "" (untyped; inferred as nat if nonneg)
	explicit bool
	lo       *big.Int
	hi       *big.Int
}

// adaptArithWitness extracts bounded integer existential (∃) or universal (∀)
// goals into an arith-witness JSON spec and binds verification to the exact
// input statement (or its exact negation for forall_refute).
func adaptArithWitness(stmt *parsedStmt) (*adaptedPlan, bool) {
	view, ok := matchingView(stmt)
	if !ok {
		return nil, false
	}
	toks, ok := universalTokens(view, func(ts []lexTok) bool { _, ok := parseArithDomain(ts); return ok })
	if !ok {
		return nil, false
	}
	original := *stmt
	if len(stmt.binders) > 0 {
		var groups []string
		for _, b := range stmt.binders {
			groups = append(groups, collapseWS(b.raw))
		}
		original.rawType = "∀ " + strings.Join(groups, " ") + ", " + stmt.rawType
		original.binders = nil
		var err error
		original.typeTokens, err = lexLeanTokens(original.rawType)
		if err != nil {
			return nil, false
		}
	}
	if !validArithLeanType(strings.ReplaceAll(original.rawType, ";", " ")) {
		return nil, false
	}
	target := original
	if len(stmt.binders) > 0 || mentions(original.typeTokens, "let") {
		target.typeTokens = toks
		target.rawType = strings.Join(tokTexts(toks), " ")
	}
	if !validArithLeanType(target.rawType) {
		return nil, false
	}
	if len(toks) < 4 {
		return nil, false
	}
	var mode string
	switch toks[0].text {
	case "∃":
		mode = "exists"
	case "∀":
		mode = "forall_refute"
	default:
		return nil, false
	}

	vars, bodyToks, ok := parseQuantifiedBinders(toks[1:])
	if !ok || len(vars) == 0 || len(vars) > 4 || len(bodyToks) == 0 {
		return nil, false
	}

	varMap := make(map[string]*arithVarInfo, len(vars))
	for i := range vars {
		if _, dup := varMap[vars[i].name]; dup {
			return nil, false
		}
		varMap[vars[i].name] = &vars[i]
	}

	// Determine arithmetic subtraction mode: int if any var is explicitly int.
	anyInt := false
	for _, v := range vars {
		if v.domain == "int" {
			anyInt = true
		}
	}

	var guardNodes []any
	var predNode any

	if mode == "exists" {
		conjuncts := conjuncts(bodyToks, "", 0)
		if len(conjuncts) < 2 {
			return nil, false
		}
		var predParts []any
		for _, leaf := range conjuncts {
			c := leaf.typeTokens
			node, err := parseArithBoolExpr(c, varMap, anyInt)
			if err != nil {
				return nil, false
			}
			if isBound := recordVarBound(c, varMap); isBound {
				guardNodes = append(guardNodes, node)
			} else {
				predParts = append(predParts, node)
			}
		}
		if len(predParts) == 0 {
			return nil, false
		}
		if len(predParts) == 1 {
			predNode = predParts[0]
		} else {
			predNode = append([]any{"and"}, predParts...)
		}
	} else {
		// forall_refute: h1 → h2 → ... → P (also accepts (h1 ∧ h2) → P).
		chain := splitTopLevelImplies(bodyToks)
		if len(chain) < 2 {
			return nil, false
		}
		hyps := chain[:len(chain)-1]
		concl := stripOuterParens(chain[len(chain)-1])
		for _, h := range hyps {
			leaves := conjuncts(h, "", 0)
			if len(leaves) == 0 {
				return nil, false
			}
			for _, leaf := range leaves {
				sub := leaf.typeTokens
				node, err := parseArithBoolExpr(sub, varMap, anyInt)
				if err != nil {
					return nil, false
				}
				recordVarBound(sub, varMap)
				guardNodes = append(guardNodes, node)
			}
		}
		var err error
		predNode, err = parseArithBoolExpr(concl, varMap, anyInt)
		if err != nil {
			return nil, false
		}
	}

	// Validate that every variable has a finite, bounded interval [lo, hi].
	totalSpan := big.NewInt(1)
	maxSpan := big.NewInt(arithMaxDomainSpan)
	varSpecs := make([]arithVarSpec, len(vars))
	for i := range vars {
		v := &vars[i]
		if v.lo == nil || v.hi == nil || v.lo.Cmp(v.hi) > 0 {
			return nil, false
		}
		if !v.explicit {
			if v.lo.Sign() < 0 {
				return nil, false
			}
			v.domain = "nat"
		}
		if v.domain == "nat" && v.lo.Sign() < 0 {
			return nil, false
		}
		span := new(big.Int).Sub(v.hi, v.lo)
		span.Add(span, big.NewInt(1))
		totalSpan.Mul(totalSpan, span)
		if totalSpan.Cmp(maxSpan) > 0 {
			return nil, false
		}
		varSpecs[i] = arithVarSpec{
			Name:   v.name,
			Domain: v.domain,
			Min:    v.lo.String(),
			Max:    v.hi.String(),
		}
	}

	if guardNodes == nil {
		guardNodes = []any{}
	}
	spec := arithSpec{
		ID:   "sublemma-t0-arith",
		Mode: mode,
		Target: &arithTargetTheorem{
			Name: stmt.fullName,
			Type: target.rawType,
		},
		Imports:   stmt.imports,
		Vars:      varSpecs,
		Guards:    guardNodes,
		Predicate: predNode,
		MaxNodes:  arithMaxNodes,
		MaxBits:   arithMaxBits,
	}
	rawJSON, err := json.Marshal(spec)
	if err != nil {
		return nil, false
	}

	refute := mode == "forall_refute"
	pol := artifactPolicy{allowMathlibImports: true, allowPrivateAwTable: true}
	return &adaptedPlan{
		toolName:    "arith-witness",
		nativeQuery: "arith-witness " + string(rawJSON),
		refute:      refute,
		verifyAndBind: func(code string) (string, string, error) {
			check := verifyExactTheoremMatch
			if refute {
				check = verifyNegatedTheoremMatch
			}
			if err := check(&target, code, pol); err != nil {
				return "", "", err
			}
			if target.rawType != original.rawType {
				// The CLI forbids semicolons. Restore the original (universally
				// closed) type and ask Lean to check definitional equality.
				got, err := extractPublicTheorem(code, pol)
				if err != nil || !strings.HasPrefix(code[got.proofStart:], "by\n") {
					return "", "", errors.New("expected arithmetic tactic proof")
				}
				public, normalized := original.rawType, target.rawType
				if refute {
					public = "¬ (" + public + ")"
					normalized = "¬ (" + normalized + ")"
				}
				code = code[:got.typeStart] + public + " := by\n  change " + normalized + code[got.proofStart+2:]
				if err := check(&original, code, pol); err != nil {
					return "", "", err
				}
			}
			return code, stmt.fullName, nil
		},
	}, true
}

func validArithLeanType(s string) bool {
	if strings.TrimSpace(s) == "" || strings.IndexFunc(s, func(r rune) bool {
		return unicode.IsControl(r) || unicode.Is(unicode.Cf, r) || r == '\u2028' || r == '\u2029'
	}) >= 0 {
		return false
	}
	for _, token := range []string{"/-", "-/", "--", "#", "`", ";", "\"", "\\", "«", "»"} {
		if strings.Contains(s, token) {
			return false
		}
	}
	for _, word := range strings.FieldsFunc(s, func(r rune) bool {
		return !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '\''
	}) {
		switch word {
		case "by", "sorry", "admit", "native_decide", "axiom", "run_tac", "unsafe":
			return false
		}
	}
	return true
}

func parseQuantifiedBinders(toks []lexTok) ([]arithVarInfo, []lexTok, bool) {
	commaIdx := -1
	depth := 0
	for i, t := range toks {
		switch t.text {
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
	if commaIdx <= 0 || commaIdx+1 >= len(toks) {
		return nil, nil, false
	}
	head := toks[:commaIdx]
	body := toks[commaIdx+1:]

	var vars []arithVarInfo
	i := 0
	for i < len(head) {
		if head[i].text == "(" {
			closeIdx := findMatchingDelim(head, i, "(", ")")
			if closeIdx < 0 {
				return nil, nil, false
			}
			inner := head[i+1 : closeIdx]
			colonIdx := -1
			for j, t := range inner {
				if t.text == ":" {
					colonIdx = j
					break
				}
			}
			if colonIdx <= 0 || colonIdx+1 >= len(inner) {
				return nil, nil, false
			}
			dom, ok := parseArithDomain(inner[colonIdx+1:])
			if !ok {
				return nil, nil, false
			}
			for _, nt := range inner[:colonIdx] {
				if !isSimpleIdent(nt.text) {
					return nil, nil, false
				}
				vars = append(vars, arithVarInfo{name: nt.text, domain: dom, explicit: true})
			}
			i = closeIdx + 1
			continue
		}
		// Unparenthesized: either `n : Nat` or `n m : Nat` or `n`
		colonIdx := -1
		for j := i; j < len(head); j++ {
			if head[j].text == ":" {
				colonIdx = j
				break
			}
		}
		if colonIdx >= 0 {
			if colonIdx == i || colonIdx+1 >= len(head) {
				return nil, nil, false
			}
			dom, ok := parseArithDomain(head[colonIdx+1:])
			if !ok {
				return nil, nil, false
			}
			for _, nt := range head[i:colonIdx] {
				if !isSimpleIdent(nt.text) {
					return nil, nil, false
				}
				vars = append(vars, arithVarInfo{name: nt.text, domain: dom, explicit: true})
			}
			break
		}
		for _, nt := range head[i:] {
			if !isSimpleIdent(nt.text) {
				return nil, nil, false
			}
			vars = append(vars, arithVarInfo{name: nt.text, domain: "", explicit: false})
		}
		break
	}
	return vars, body, len(vars) > 0
}

func parseArithDomain(toks []lexTok) (string, bool) {
	toks = stripOuterParens(toks)
	if len(toks) != 1 {
		return "", false
	}
	switch toks[0].text {
	case "Nat", "ℕ":
		return "nat", true
	case "Int", "ℤ":
		return "int", true
	default:
		return "", false
	}
}

func isSimpleIdent(s string) bool {
	return identifier.MatchString(s) && !strings.Contains(s, ".")
}

func splitTopLevelOp(toks []lexTok, op1, op2 string) [][]lexTok {
	var parts [][]lexTok
	depth := 0
	start := 0
	for i, t := range toks {
		switch t.text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		default:
			if depth == 0 && (t.text == op1 || t.text == op2) {
				parts = append(parts, toks[start:i])
				start = i + 1
			}
		}
	}
	parts = append(parts, toks[start:])
	return parts
}

func splitTopLevelImplies(toks []lexTok) [][]lexTok {
	return splitTopLevelOp(toks, "→", "->")
}

func parseIntLiteralToks(toks []lexTok) (*big.Int, bool) {
	toks = stripOuterParens(toks)
	neg := false
	if len(toks) == 2 && toks[0].text == "-" {
		neg = true
		toks = toks[1:]
	}
	if len(toks) != 1 {
		return nil, false
	}
	s := toks[0].text
	if len(s) == 0 || strings.Trim(s, "0123456789") != "" {
		return nil, false
	}
	z, ok := new(big.Int).SetString(s, 10)
	if !ok || z.BitLen() > arithMaxBits {
		return nil, false
	}
	if neg {
		z.Neg(z)
	}
	return z, true
}

func recordVarBound(toks []lexTok, vars map[string]*arithVarInfo) bool {
	toks = stripOuterParens(toks)
	relIdx := -1
	depth := 0
	for i, t := range toks {
		switch t.text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case "≤", "<=", "<", "≥", ">=", ">":
			if depth == 0 {
				if relIdx >= 0 {
					return false
				}
				relIdx = i
			}
		}
	}
	if relIdx <= 0 || relIdx+1 >= len(toks) {
		return false
	}
	lhs := stripOuterParens(toks[:relIdx])
	rhs := stripOuterParens(toks[relIdx+1:])
	op := toks[relIdx].text

	setLo := func(v *arithVarInfo, val *big.Int) {
		if v.lo == nil || val.Cmp(v.lo) > 0 {
			v.lo = new(big.Int).Set(val)
		}
	}
	setHi := func(v *arithVarInfo, val *big.Int) {
		if v.hi == nil || val.Cmp(v.hi) < 0 {
			v.hi = new(big.Int).Set(val)
		}
	}

	// Case 1: var op literal
	if len(lhs) == 1 {
		if v, ok := vars[lhs[0].text]; ok {
			if val, ok := parseIntLiteralToks(rhs); ok {
				switch op {
				case "≤", "<=":
					setHi(v, val)
				case "<":
					setHi(v, new(big.Int).Sub(val, big.NewInt(1)))
				case "≥", ">=":
					setLo(v, val)
				case ">":
					setLo(v, new(big.Int).Add(val, big.NewInt(1)))
				}
				return true
			}
		}
	}
	// Case 2: literal op var
	if len(rhs) == 1 {
		if v, ok := vars[rhs[0].text]; ok {
			if val, ok := parseIntLiteralToks(lhs); ok {
				switch op {
				case "≤", "<=":
					setLo(v, val)
				case "<":
					setLo(v, new(big.Int).Add(val, big.NewInt(1)))
				case "≥", ">=":
					setHi(v, val)
				case ">":
					setHi(v, new(big.Int).Sub(val, big.NewInt(1)))
				}
				return true
			}
		}
	}
	return false
}

type arithExprParser struct {
	toks   []lexTok
	pos    int
	vars   map[string]*arithVarInfo
	anyInt bool
}

func parseArithBoolExpr(toks []lexTok, vars map[string]*arithVarInfo, anyInt bool) (any, error) {
	p := &arithExprParser{toks: toks, vars: vars, anyInt: anyInt}
	node, err := p.parseImplies()
	if err != nil {
		return nil, err
	}
	if p.pos != len(p.toks) {
		return nil, errors.New("unexpected trailing tokens in arithmetic expression")
	}
	return node, nil
}

func (p *arithExprParser) peek() string {
	if p.pos >= len(p.toks) {
		return ""
	}
	return p.toks[p.pos].text
}

func (p *arithExprParser) next() string {
	if p.pos >= len(p.toks) {
		return ""
	}
	s := p.toks[p.pos].text
	p.pos++
	return s
}

func (p *arithExprParser) parseImplies() (any, error) {
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	if p.peek() == "→" || p.peek() == "->" {
		p.next()
		right, err := p.parseImplies()
		if err != nil {
			return nil, err
		}
		return []any{"implies", left, right}, nil
	}
	return left, nil
}

func (p *arithExprParser) parseOr() (any, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	parts := []any{left}
	for p.peek() == "∨" || p.peek() == "\\/" {
		p.next()
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		parts = append(parts, right)
	}
	if len(parts) == 1 {
		return left, nil
	}
	return append([]any{"or"}, parts...), nil
}

func (p *arithExprParser) parseAnd() (any, error) {
	left, err := p.parseNot()
	if err != nil {
		return nil, err
	}
	parts := []any{left}
	for p.peek() == "∧" || p.peek() == "/\\" {
		p.next()
		right, err := p.parseNot()
		if err != nil {
			return nil, err
		}
		parts = append(parts, right)
	}
	if len(parts) == 1 {
		return left, nil
	}
	return append([]any{"and"}, parts...), nil
}

func (p *arithExprParser) parseNot() (any, error) {
	if p.peek() == "¬" || p.peek() == "Not" {
		p.next()
		inner, err := p.parseNot()
		if err != nil {
			return nil, err
		}
		return []any{"not", inner}, nil
	}
	return p.parseBoolAtom()
}

func (p *arithExprParser) parseBoolAtom() (any, error) {
	switch p.peek() {
	case "True":
		p.next()
		return true, nil
	case "False":
		p.next()
		return false, nil
	case "Nat.Prime":
		p.next()
		arg, err := p.parseNumAtom()
		if err != nil {
			return nil, err
		}
		return []any{"prime", arg}, nil
	case "(":
		// Could be parenthesized boolean expression OR parenthesized numeric LHS of a comparison.
		saved := p.pos
		p.next()
		inner, err := p.parseImplies()
		if err == nil && p.peek() == ")" {
			p.next()
			return inner, nil
		}
		p.pos = saved
	}
	lhs, err := p.parseNumAdd()
	if err != nil {
		return nil, err
	}
	var op string
	switch p.peek() {
	case "=":
		op = "="
	case "≠", "!=":
		op = "!="
	case "<":
		op = "<"
	case "≤", "<=":
		op = "<="
	case ">":
		op = ">"
	case "≥", ">=":
		op = ">="
	case "∣":
		op = "dvd"
	default:
		return nil, errors.New("expected comparison operator")
	}
	p.next()
	rhs, err := p.parseNumAdd()
	if err != nil {
		return nil, err
	}
	return []any{op, lhs, rhs}, nil
}

func (p *arithExprParser) parseNumAdd() (any, error) {
	left, err := p.parseNumMul()
	if err != nil {
		return nil, err
	}
	for p.peek() == "+" || p.peek() == "-" {
		op := p.next()
		right, err := p.parseNumMul()
		if err != nil {
			return nil, err
		}
		if op == "-" {
			if p.anyInt {
				op = "int_sub"
			} else {
				op = "nat_sub"
			}
		}
		left = []any{op, left, right}
	}
	return left, nil
}

func (p *arithExprParser) parseNumMul() (any, error) {
	left, err := p.parseNumUnary()
	if err != nil {
		return nil, err
	}
	for p.peek() == "*" || p.peek() == "/" || p.peek() == "%" {
		tok := p.next()
		right, err := p.parseNumUnary()
		if err != nil {
			return nil, err
		}
		op := tok
		if tok == "/" {
			op = "div"
		} else if tok == "%" {
			op = "mod"
		}
		left = []any{op, left, right}
	}
	return left, nil
}

func (p *arithExprParser) parseNumUnary() (any, error) {
	if p.peek() == "-" {
		if !p.anyInt {
			return nil, errors.New("unary minus requires Int domain")
		}
		p.next()
		if p.pos < len(p.toks) && strings.Trim(p.peek(), "0123456789") == "" {
			lit := p.next()
			z, ok := new(big.Int).SetString("-"+lit, 10)
			if !ok || z.BitLen() > arithMaxBits {
				return nil, errors.New("invalid integer literal")
			}
			return z.String(), nil
		}
		inner, err := p.parseNumUnary()
		if err != nil {
			return nil, err
		}
		return []any{"int_sub", "0", inner}, nil
	}
	return p.parseNumPow()
}

func (p *arithExprParser) parseNumPow() (any, error) {
	base, err := p.parseNumAtom()
	if err != nil {
		return nil, err
	}
	if p.peek() == "^" {
		p.next()
		exp, err := p.parseNumPow()
		if err != nil {
			return nil, err
		}
		return []any{"pow", base, exp}, nil
	}
	return base, nil
}

func (p *arithExprParser) parseNumAtom() (any, error) {
	tok := p.peek()
	if tok == "" {
		return nil, errors.New("unexpected end of numeric expression")
	}
	if tok == "(" {
		p.next()
		inner, err := p.parseNumAdd()
		if err != nil {
			return nil, err
		}
		if p.peek() != ")" {
			return nil, errors.New("expected closing parenthesis")
		}
		p.next()
		return inner, nil
	}
	switch tok {
	case "Nat.gcd", "Int.gcd":
		p.next()
		a, err := p.parseNumAtom()
		if err != nil {
			return nil, err
		}
		b, err := p.parseNumAtom()
		if err != nil {
			return nil, err
		}
		return []any{"gcd", a, b}, nil
	case "Nat.lcm", "Int.lcm":
		p.next()
		a, err := p.parseNumAtom()
		if err != nil {
			return nil, err
		}
		b, err := p.parseNumAtom()
		if err != nil {
			return nil, err
		}
		return []any{"lcm", a, b}, nil
	case "Nat.factorial":
		p.next()
		a, err := p.parseNumAtom()
		if err != nil {
			return nil, err
		}
		return []any{"factorial", a}, nil
	case "Nat.sqrt":
		p.next()
		a, err := p.parseNumAtom()
		if err != nil {
			return nil, err
		}
		return []any{"isqrt", a}, nil
	}
	if strings.Trim(tok, "0123456789") == "" {
		p.next()
		z, ok := new(big.Int).SetString(tok, 10)
		if !ok || z.BitLen() > arithMaxBits {
			return nil, errors.New("invalid integer literal")
		}
		return z.String(), nil
	}
	if _, ok := p.vars[tok]; ok {
		p.next()
		return tok, nil
	}
	return nil, errors.New("unsupported numeric token: " + tok)
}
