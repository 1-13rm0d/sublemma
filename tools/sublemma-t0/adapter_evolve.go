package main

import (
	"errors"
	"fmt"
	"math"
	"strconv"
	"strings"
)

type evolveParams struct {
	mode         string // "cap-set", "ramsey", "sidon"
	args         []int
	expectedDecl string
	expectedDefs map[string]int
}

// adaptEvolveCex extracts finite combinatorial nonexistence parameters
// (cap-set dim target, ramsey n s t, sidon universe target) from canonical
// Lean goal shapes and verifies exact parameter & theorem equivalence on the
// emitted evolve-cex Lean witness.
func adaptEvolveCex(stmt *parsedStmt) (*adaptedPlan, bool) {
	view, ok := matchingView(stmt)
	if !ok {
		return nil, false
	}
	toks, ok := universalTokens(view, func(ts []lexTok) bool {
		return len(ts) > 0 && (ts[0].text == "Finset" || ts[0].text == "List")
	})
	if !ok {
		return nil, false
	}
	toks = stripOuterParens(toks)
	if len(toks) < 3 {
		return nil, false
	}

	params, ok := matchEvolveGoal(toks)
	if !ok {
		return nil, false
	}

	argStrs := make([]string, len(params.args))
	for i, v := range params.args {
		argStrs[i] = strconv.Itoa(v)
	}
	nativeQuery := "evolve-cex " + params.mode + " " + strings.Join(argStrs, " ")

	return &adaptedPlan{
		toolName:    "evolve-cex",
		nativeQuery: nativeQuery,
		refute:      true,
		verifyAndBind: func(code string) (string, string, error) {
			if err := verifyEvolveArtifact(code, params); err != nil {
				return "", "", err
			}
			return code, params.expectedDecl, nil
		},
	}, true
}

func parsePosNat(tok lexTok) (int, bool) {
	if len(tok.text) == 0 || strings.Trim(tok.text, "0123456789") != "" {
		return 0, false
	}
	v, err := strconv.Atoi(tok.text)
	if err != nil || v <= 0 {
		return 0, false
	}
	return v, true
}

func matchEvolveGoal(toks []lexTok) (evolveParams, bool) {
	texts := tokTexts(toks)

	// 1. Direct negated predicate forms:
	//    ¬ CapSetExists dim target | ¬ ExistsCapSet dim target
	//    ¬ RamseyWitnessExists n s t | ¬ ExistsRamseyColoring n s t
	//    ¬ SidonSetExists universe target | ¬ ExistsSidonSet universe target
	if texts[0] == "¬" || texts[0] == "Not" {
		inner := stripOuterParens(toks[1:])
		it := tokTexts(inner)
		if len(it) == 3 && (it[0] == "CapSetExists" || it[0] == "ExistsCapSet") {
			dim, ok1 := parsePosNat(inner[1])
			target, ok2 := parsePosNat(inner[2])
			if ok1 && ok2 {
				return makeCapSetParams(dim, target)
			}
		}
		if len(it) == 4 && (it[0] == "RamseyWitnessExists" || it[0] == "ExistsRamseyColoring") {
			n, ok1 := parsePosNat(inner[1])
			s, ok2 := parsePosNat(inner[2])
			t, ok3 := parsePosNat(inner[3])
			if ok1 && ok2 && ok3 {
				return makeRamseyParams(n, s, t)
			}
		}
		if len(it) == 3 && (it[0] == "SidonSetExists" || it[0] == "ExistsSidonSet") {
			u, ok1 := parsePosNat(inner[1])
			target, ok2 := parsePosNat(inner[2])
			if ok1 && ok2 {
				return makeSidonParams(u, target)
			}
		}
		// Negated existential forms:
		// ¬ ∃ S : Finset (Fin dim → ZMod 3), IsCapSet S ∧ S.card = target (or ≥ target)
		// ¬ ∃ G : SimpleGraph (Fin n), G.CliqueFree s ∧ Gᶜ.CliqueFree t
		// ¬ ∃ S : Finset (Fin u), IsSidon S ∧ S.card = target (or ≥ target)
		if len(inner) >= 4 && inner[0].text == "∃" {
			if p, ok := matchNegatedExistentialEvolve(inner[1:]); ok {
				return p, true
			}
		}
	}

	// 2. RamseyNumber s t ≤ n  or  n ≥ RamseyNumber s t
	if len(texts) == 5 && texts[0] == "RamseyNumber" && (texts[3] == "≤" || texts[3] == "<=") {
		s, ok1 := parsePosNat(toks[1])
		t, ok2 := parsePosNat(toks[2])
		n, ok3 := parsePosNat(toks[4])
		if ok1 && ok2 && ok3 {
			return makeRamseyParams(n, s, t)
		}
	}
	if len(texts) == 5 && (texts[1] == "≥" || texts[1] == ">=") && texts[2] == "RamseyNumber" {
		n, ok1 := parsePosNat(toks[0])
		s, ok2 := parsePosNat(toks[3])
		t, ok3 := parsePosNat(toks[4])
		if ok1 && ok2 && ok3 {
			return makeRamseyParams(n, s, t)
		}
	}

	// 3. Universal upper-bound forms:
	//    ∀ S : Finset (Fin dim → ZMod 3), IsCapSet S → S.card < target
	//    ∀ S : List (List Nat), IsCapSet dim S → S.length < target
	//    ∀ S : Finset (Fin u), IsSidon S → S.card < target
	if texts[0] == "∀" {
		if p, ok := matchForallEvolve(toks[1:]); ok {
			return p, true
		}
	}

	return evolveParams{}, false
}

func matchNegatedExistentialEvolve(toks []lexTok) (evolveParams, bool) {
	varName, varType, body, ok := splitSingleTypedBinder(toks)
	if !ok {
		return evolveParams{}, false
	}
	conj := splitTopLevelOp(stripOuterParens(body), "∧", "/\\")
	if len(conj) != 2 {
		return evolveParams{}, false
	}
	second := stripOuterParens(conj[1])
	_, clique := matchCliqueFree(second, varName)
	if clique || (len(second) > 0 && (second[0].text == "IsCapSet" || second[0].text == "IsSidon")) {
		conj[0], conj[1] = conj[1], conj[0]
	}
	c0 := tokTexts(stripOuterParens(conj[0]))

	// Cap-set: Finset (Fin dim → ZMod 3)
	if dim, ok := matchFinsetF3Type(varType); ok {
		if len(c0) == 2 && c0[0] == "IsCapSet" && c0[1] == varName {
			if target, ok := matchCardAtLeast(stripOuterParens(conj[1]), varName+".card"); ok {
				return makeCapSetParams(dim, target)
			}
		}
	}
	// Sidon: Finset (Fin u)
	if u, ok := matchFinsetFinType(varType); ok {
		if len(c0) == 2 && c0[0] == "IsSidon" && c0[1] == varName {
			if target, ok := matchCardAtLeast(stripOuterParens(conj[1]), varName+".card"); ok {
				return makeSidonParams(u, target)
			}
		}
	}
	// Ramsey: SimpleGraph (Fin n), G.CliqueFree s ∧ Gᶜ.CliqueFree t
	if n, ok := matchSimpleGraphFinType(varType); ok {
		if s, ok1 := matchCliqueFree(stripOuterParens(conj[0]), varName); ok1 {
			if t, ok2 := matchComplCliqueFree(stripOuterParens(conj[1]), varName); ok2 {
				return makeRamseyParams(n, s, t)
			}
		}
	}
	return evolveParams{}, false
}

func matchForallEvolve(toks []lexTok) (evolveParams, bool) {
	varName, varType, body, ok := splitSingleTypedBinder(toks)
	if !ok {
		return evolveParams{}, false
	}
	chain := splitTopLevelImplies(stripOuterParens(body))
	if len(chain) != 2 {
		return evolveParams{}, false
	}
	hyp := tokTexts(stripOuterParens(chain[0]))
	concl := stripOuterParens(chain[1])

	// ∀ S : Finset (Fin dim → ZMod 3), IsCapSet S → S.card < target (or ≤ target-1)
	if dim, ok := matchFinsetF3Type(varType); ok {
		if len(hyp) == 2 && hyp[0] == "IsCapSet" && hyp[1] == varName {
			if target, ok := matchCardUpperBound(concl, varName+".card"); ok {
				return makeCapSetParams(dim, target)
			}
		}
	}
	// ∀ S : List (List Nat), IsCapSet dim S → S.length < target
	if isListListNatType(varType) {
		if len(hyp) == 3 && hyp[0] == "IsCapSet" && hyp[2] == varName {
			dim, ok1 := parsePosNat(stripOuterParens(chain[0])[1])
			target, ok2 := matchCardUpperBound(concl, varName+".length")
			if ok1 && ok2 {
				return makeCapSetParams(dim, target)
			}
		}
	}
	// ∀ S : Finset (Fin u), IsSidon S → S.card < target
	if u, ok := matchFinsetFinType(varType); ok {
		if len(hyp) == 2 && hyp[0] == "IsSidon" && hyp[1] == varName {
			if target, ok := matchCardUpperBound(concl, varName+".card"); ok {
				return makeSidonParams(u, target)
			}
		}
	}
	return evolveParams{}, false
}

func splitSingleTypedBinder(toks []lexTok) (string, []lexTok, []lexTok, bool) {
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
		return "", nil, nil, false
	}
	head := stripOuterParens(toks[:commaIdx])
	if len(head) < 3 || !isSimpleIdent(head[0].text) || head[1].text != ":" {
		return "", nil, nil, false
	}
	return head[0].text, stripOuterParens(head[2:]), toks[commaIdx+1:], true
}

func matchFinsetF3Type(toks []lexTok) (int, bool) {
	toks = stripOuterParens(toks)
	if len(toks) < 2 || toks[0].text != "Finset" {
		return 0, false
	}
	inner := stripOuterParens(toks[1:])
	it := tokTexts(inner)
	// Fin dim → ZMod 3
	if len(it) == 5 && it[0] == "Fin" && (it[2] == "→" || it[2] == "->") && it[3] == "ZMod" && it[4] == "3" {
		return parsePosNat(inner[1])
	}
	return 0, false
}

func matchFinsetFinType(toks []lexTok) (int, bool) {
	toks = stripOuterParens(toks)
	if len(toks) < 2 || toks[0].text != "Finset" {
		return 0, false
	}
	inner := stripOuterParens(toks[1:])
	if len(inner) == 2 && inner[0].text == "Fin" {
		return parsePosNat(inner[1])
	}
	return 0, false
}

func matchSimpleGraphFinType(toks []lexTok) (int, bool) {
	toks = stripOuterParens(toks)
	if len(toks) < 2 || toks[0].text != "SimpleGraph" {
		return 0, false
	}
	inner := stripOuterParens(toks[1:])
	if len(inner) == 2 && inner[0].text == "Fin" {
		return parsePosNat(inner[1])
	}
	return 0, false
}

func isListListNatType(toks []lexTok) bool {
	toks = stripOuterParens(toks)
	if len(toks) < 2 || toks[0].text != "List" {
		return false
	}
	inner := stripOuterParens(toks[1:])
	return len(inner) == 2 && inner[0].text == "List" && (inner[1].text == "Nat" || inner[1].text == "ℕ")
}

func matchCardAtLeast(toks []lexTok, field string) (int, bool) {
	if len(toks) != 3 {
		return 0, false
	}
	if toks[0].text == field && (toks[1].text == "=" || toks[1].text == "≥" || toks[1].text == ">=") {
		return parsePosNat(toks[2])
	}
	if toks[2].text == field && (toks[1].text == "=" || toks[1].text == "≤" || toks[1].text == "<=") {
		return parsePosNat(toks[0])
	}
	return 0, false
}

func matchCardUpperBound(toks []lexTok, field string) (int, bool) {
	if len(toks) != 3 {
		return 0, false
	}
	if toks[0].text == field {
		if toks[1].text == "<" {
			return parsePosNat(toks[2])
		}
		if toks[1].text == "≤" || toks[1].text == "<=" {
			v, ok := parsePosNat(toks[2])
			if ok && v < math.MaxInt {
				return v + 1, true
			}
		}
	}
	if toks[2].text == field {
		if toks[1].text == ">" {
			return parsePosNat(toks[0])
		}
		if toks[1].text == "≥" || toks[1].text == ">=" {
			v, ok := parsePosNat(toks[0])
			if ok && v < math.MaxInt {
				return v + 1, true
			}
		}
	}
	return 0, false
}

func matchCliqueFree(toks []lexTok, varName string) (int, bool) {
	// `G.CliqueFree s` or `SimpleGraph.CliqueFree G s`
	if len(toks) == 2 && toks[0].text == varName+".CliqueFree" {
		return parsePosNat(toks[1])
	}
	if len(toks) == 3 && toks[0].text == "SimpleGraph.CliqueFree" && toks[1].text == varName {
		return parsePosNat(toks[2])
	}
	return 0, false
}

func matchComplCliqueFree(toks []lexTok, varName string) (int, bool) {
	// `Gᶜ.CliqueFree t` lexes as `G`, `ᶜ`, `.`, `CliqueFree`, `t`
	if len(toks) == 5 && toks[0].text == varName && toks[1].text == "ᶜ" && toks[2].text == "." && toks[3].text == "CliqueFree" {
		return parsePosNat(toks[4])
	}
	// `SimpleGraph.CliqueFree Gᶜ t`
	if len(toks) == 4 && toks[0].text == "SimpleGraph.CliqueFree" && toks[1].text == varName && toks[2].text == "ᶜ" {
		return parsePosNat(toks[3])
	}
	return 0, false
}

func makeCapSetParams(dim, target int) (evolveParams, bool) {
	if dim < 1 || dim > 12 || target < 1 {
		return evolveParams{}, false
	}
	return evolveParams{
		mode:         "cap-set",
		args:         []int{dim, target},
		expectedDecl: fmt.Sprintf("EvolveCex.cap_set_d%d_k%d", dim, target),
		expectedDefs: map[string]int{"capDim": dim, "capTarget": target},
	}, true
}

func makeRamseyParams(n, s, t int) (evolveParams, bool) {
	if n < 1 || n > 64 || s < 2 || t < 2 || s > n || t > n {
		return evolveParams{}, false
	}
	return evolveParams{
		mode:         "ramsey",
		args:         []int{n, s, t},
		expectedDecl: fmt.Sprintf("EvolveCex.ramsey_n%d_s%d_t%d", n, s, t),
		expectedDefs: map[string]int{"numVertices": n, "redClique": s, "blueClique": t},
	}, true
}

func makeSidonParams(universe, target int) (evolveParams, bool) {
	if universe < 1 || universe > 10000 || target < 1 || target > universe {
		return evolveParams{}, false
	}
	return evolveParams{
		mode:         "sidon",
		args:         []int{universe, target},
		expectedDecl: fmt.Sprintf("EvolveCex.sidon_u%d_k%d", universe, target),
		expectedDefs: map[string]int{"sidonUniverse": universe, "sidonTarget": target},
	}, true
}

// verifyEvolveArtifact checks that the emitted evolve-cex Lean file proves the
// exact expected theorem (`EvolveCex.<thm> : Internal.checkAll = true`) and
// defines the exact matching parameters inside `EvolveCex.Internal`.
func verifyEvolveArtifact(code string, params evolveParams) error {
	pol := artifactPolicy{allowInternalDefsNS: "EvolveCex.Internal"}
	pub, err := extractPublicTheorem(code, pol)
	if err != nil {
		return err
	}
	if pub.fullName != params.expectedDecl {
		return fmt.Errorf("evolve-cex theorem mismatch: got %s, want %s", pub.fullName, params.expectedDecl)
	}
	if len(pub.binders) != 0 {
		return errors.New("evolve-cex theorem has unexpected binders")
	}
	tt := tokTexts(stripOuterParens(pub.typeTokens))
	if len(tt) != 3 || tt[0] != "Internal.checkAll" || tt[1] != "=" || tt[2] != "true" {
		return errors.New("evolve-cex theorem type mismatch: expected Internal.checkAll = true")
	}

	// Verify exact parameter definitions inside EvolveCex.Internal.
	toks, err := lexLeanTokens(code)
	if err != nil {
		return err
	}
	seen := make(map[string]int, len(params.expectedDefs))
	var nsStack []string
	for i := 0; i < len(toks); i++ {
		switch toks[i].text {
		case "namespace":
			if i+1 < len(toks) {
				nsStack = append(nsStack, toks[i+1].text)
				i++
			}
		case "section":
			nsStack = append(nsStack, "")
		case "end":
			if len(nsStack) > 0 {
				top := nsStack[len(nsStack)-1]
				nsStack = nsStack[:len(nsStack)-1]
				if i+1 < len(toks) && top != "" && toks[i+1].text == top {
					i++
				}
			}
		case "def":
			if joinNonEmpty(nsStack) != "EvolveCex.Internal" {
				continue
			}
			// Expect exact: def <name> : Nat := <value> (immediately followed by EOF or top-level keyword).
			if i+5 < len(toks) && toks[i+2].text == ":" && toks[i+3].text == "Nat" && toks[i+4].text == ":=" {
				name := toks[i+1].text
				if wantVal, expected := params.expectedDefs[name]; expected {
					if i+6 < len(toks) && !isTopLevelKeyword(toks[i+6].text) {
						return fmt.Errorf("evolve-cex parameter %s has unexpected trailing tokens: %s", name, toks[i+6].text)
					}
					gotVal, ok := parsePosNat(toks[i+5])
					if !ok || gotVal != wantVal {
						return fmt.Errorf("evolve-cex parameter %s mismatch: got %s, want %d", name, toks[i+5].text, wantVal)
					}
					seen[name]++
				}
			}
		}
	}
	for name := range params.expectedDefs {
		if seen[name] != 1 {
			return fmt.Errorf("evolve-cex missing or duplicate parameter def %s (count=%d)", name, seen[name])
		}
	}
	return nil
}
