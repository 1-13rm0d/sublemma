package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"regexp"
	"strconv"
	"strings"
)

const cartLimit = 100_000

type cartVar struct {
	Name       string `json:"name"`
	Kind       string `json:"kind"`
	Size       int    `json:"size,omitempty"`
	Lo         *int64 `json:"lo,omitempty"`
	Hi         *int64 `json:"hi,omitempty"`
	source     string
	length     int
	guard      string
	splitGuard bool
}

var cartName = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z0-9_₀-₉']{0,63}$`)

// Keep Lean names separate from the more restrictive native identifiers.
func cartBinders(ts []lexTok, quant string, vars *[]cartVar) ([]lexTok, bool) {
	ts = stripOuterParens(ts)
	start := len(*vars)
	for len(ts) > 0 && ts[0].text == quant {
		head := splitTopLevelOp(ts, ",", ",")[0]
		if len(head) < 2 || len(head) == len(ts) {
			return nil, false
		}
		ts = stripOuterParens(ts[len(head)+1:])
		groups := head[1:]
		for len(groups) > 0 {
			group := groups
			groups = nil
			if group[0].text == "(" {
				end := findMatchingDelim(group, 0, "(", ")")
				if end < 1 {
					return nil, false
				}
				groups = group[end+1:]
				group = group[1:end]
			}
			parts := splitTopLevelOp(group, ":", ":")
			if len(parts) != 2 || len(parts[0]) == 0 {
				return nil, false
			}
			typ := stripOuterParens(parts[1])
			var v cartVar
			switch strings.Join(tokTexts(typ), " ") {
			case "Bool":
				v.Kind = "bool"
				v.length = 2
			case "Int", "ℤ":
				v.Kind = "icc"
			default:
				if len(typ) != 2 || (typ[0].text != "Fin" && typ[0].text != "ZMod") {
					return nil, false
				}
				n, err := strconv.ParseUint(typ[1].text, 10, 32)
				if err != nil || n == 0 || n > cartLimit {
					return nil, false
				}
				v.Kind = strings.ToLower(typ[0].text)
				v.Size = int(n)
				v.length = int(n)
			}
			for _, t := range parts[0] {
				if len(*vars) >= 16 || !cartName.MatchString(t.text) || isTopLevelKeyword(t.text) || strings.HasPrefix(t.text, "_t0") {
					return nil, false
				}
				switch t.text {
				case "_", "Int", "Fin", "ZMod", "Nat", "Bool", "Finset", "Set", "true", "false", "True", "False", "orderOf", "let", "by", "sorry", "admit", "native_decide", "FiniteEnum", "ResidueCert", "List", "Eq", "congrArg", "Option", "Prod":
					return nil, false
				}
				for _, old := range *vars {
					if old.source == t.text {
						return nil, false
					}
				}
				v.source = t.text
				v.Name = t.text
				if !isSimpleIdent(t.text) || strings.Contains(t.text, "'") || strings.HasPrefix(t.text, "_") || len(t.text) > 32 {
					v.Name = fmt.Sprintf("t0v%d", len(*vars))
				}
				for _, old := range *vars {
					if old.Name == v.Name {
						return nil, false
					}
				}
				*vars = append(*vars, v)
			}
		}
	}
	return ts, len(*vars) > start && len(ts) > 0
}

func cartGoal(s *parsedStmt) ([]lexTok, bool) {
	if s == nil || !s.hasSorry || len(s.typeTokens) > 2048 || len(s.binders) > 16 {
		return nil, false
	}
	for _, ns := range s.namespaces {
		if ns == "FiniteEnum" || ns == "ResidueCert" {
			return nil, false
		}
	}
	if strings.HasPrefix(s.shortName, "_t0") || strings.HasPrefix(s.shortName, "orderPow") {
		return nil, false
	}
	switch s.shortName {
	case "powerStep", "modPower", "finiteObstruction", "emod_eq_of_zmod_eq", "zmodReduce", "modPower_eq":
		return nil, false
	}
	var ts []lexTok
	for _, b := range s.binders {
		ts = append(ts, lexTok{text: "∀"})
		for _, n := range b.names {
			ts = append(ts, lexTok{text: n})
		}
		ts = append(ts, lexTok{text: ":"})
		ts = append(ts, b.typeTokens...)
		ts = append(ts, lexTok{text: ","})
	}
	return stripOuterParens(append(ts, s.typeTokens...)), true
}

func cartPlan(s *parsedStmt, tool string, spec any, bind func(string) (string, string, bool, error)) (*adaptedPlan, bool) {
	data, err := json.Marshal(spec)
	if err != nil {
		return nil, false
	}
	plan := &adaptedPlan{toolName: tool, nativeQuery: tool + " " + string(data)}
	plan.verifyAndBind = func(code string) (string, string, error) {
		helpers, proof, refute, err := bind(code)
		if err != nil {
			return "", "", err
		}
		var b strings.Builder
		b.WriteString(helpers + "\n")
		for _, ns := range s.namespaces {
			fmt.Fprintf(&b, "namespace %s\n", ns)
		}
		header := s.rawHeader
		if refute {
			original, ok := universallyClosed(s)
			if !ok {
				return "", "", errors.New("cannot close statement")
			}
			header = fmt.Sprintf("theorem %s : ¬ (%s)", s.shortName, original.rawType)
		}
		fmt.Fprintf(&b, "%s := by\n%s\n", header, proof)
		for i := len(s.namespaces) - 1; i >= 0; i-- {
			fmt.Fprintf(&b, "end %s\n", s.namespaces[i])
		}
		if a, err := audit(b.String(), true); err != nil || a.decl != s.fullName {
			return "", "", errors.New("invalid bound certificate")
		}
		plan.refute = refute
		return b.String(), s.fullName, nil
	}
	return plan, true
}

type cartExpr struct {
	op          string
	num         *big.Int
	slot        int
	left, right *cartExpr
}

var cartPrec = map[string]int{"→": 1, "∨": 2, "∧": 3, "=": 5, "≠": 5, "<": 5, "≤": 5, ">": 5, "≥": 5, "∣": 5, "+": 6, "-": 6, "*": 7, "/": 7, "%": 7, "^": 9}

// Split at the weakest top-level operator, respecting Lean associativity.
// Unary minus is restricted to signed numerals.
func cartParse(ts []lexTok, vs []cartVar, depth int) *cartExpr {
	ts = stripOuterParens(ts)
	if len(ts) == 0 || depth > 60 {
		return nil
	}
	if n, ok := parseIntLiteralToks(ts); ok {
		return &cartExpr{op: "const", num: n}
	}
	if len(ts) == 1 {
		w := ts[0].text
		if w == "true" || w == "false" {
			return &cartExpr{op: w}
		}
		for i, v := range vs {
			if w == v.source {
				return &cartExpr{op: "var", slot: i}
			}
			if (v.Kind == "fin" || v.Kind == "zmod") && w == v.source+".val" {
				return &cartExpr{op: "val", slot: i}
			}
		}
		return nil
	}
	pos, prec, level := -1, 10, 0
	for i, t := range ts {
		switch t.text {
		case "(":
			level++
			continue
		case ")":
			level--
			continue
		}
		p := cartPrec[t.text]
		if level != 0 || p == 0 || p > prec || i == 0 {
			continue
		}
		if t.text == "-" && cartPrec[ts[i-1].text] != 0 {
			continue
		}
		if p == prec && (p <= 3 || p == 9) {
			continue
		}
		pos, prec = i, p
	}
	if ts[0].text == "¬" && prec > 4 {
		a := cartParse(ts[1:], vs, depth+1)
		if a == nil {
			return nil
		}
		return &cartExpr{op: "¬", left: a}
	}
	if pos < 1 || ts[0].text == "-" && prec == 9 {
		return nil
	}
	a, b := cartParse(ts[:pos], vs, depth+1), cartParse(ts[pos+1:], vs, depth+1)
	if a == nil || b == nil {
		return nil
	}
	if prec == 9 && (b.num == nil || b.num.Sign() < 0 || !b.num.IsUint64()) {
		return nil
	}
	return &cartExpr{op: ts[pos].text, left: a, right: b}
}
