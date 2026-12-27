package main

import (
	"errors"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

type lexTok struct {
	text  string
	kind  leanlex.TokenKind
	start int
	end   int
}

type stmtBinder struct {
	names      []string
	typeTokens []lexTok
	rawType    string
	raw        string
}

type parsedStmt struct {
	imports    []string
	namespaces []string
	keyword    string // "theorem" or "lemma"
	shortName  string
	fullName   string
	binders    []stmtBinder
	typeTokens []lexTok
	rawType    string
	rawHeader  string
	hasSorry   bool
}

type adaptedPlan struct {
	toolName      string
	nativeQuery   string
	refute        bool
	verifyAndBind func(code string) (boundCode string, expectedDecl string, err error)
}

func lexLeanTokens(src string) ([]lexTok, error) {
	raw := leanlex.Lex(src)
	out := make([]lexTok, 0, len(raw))
	for _, t := range raw {
		if t.Unclosed {
			return nil, errors.New("unclosed Lean token")
		}
		if t.Kind == leanlex.TokenLineComment || t.Kind == leanlex.TokenBlockComment {
			continue
		}
		tok := lexTok{
			text:  src[t.Start:t.End],
			kind:  t.Kind,
			start: t.Start,
			end:   t.End,
		}
		// Merge contiguous two-character ASCII operators.
		if len(out) > 0 && out[len(out)-1].kind == leanlex.TokenOther && tok.kind == leanlex.TokenOther && out[len(out)-1].end == tok.start {
			pair := out[len(out)-1].text + tok.text
			switch pair {
			case ":=", "<=", ">=", "!=", "->", "/\\", "\\/":
				out[len(out)-1].text = pair
				out[len(out)-1].end = tok.end
				continue
			}
		}
		out = append(out, tok)
	}
	return out, nil
}

func collapseWS(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

func tokTexts(toks []lexTok) []string {
	out := make([]string, len(toks))
	for i, t := range toks {
		out[i] = t.text
	}
	return out
}

func stripOuterParens(toks []lexTok) []lexTok {
	for len(toks) >= 2 && toks[0].text == "(" && toks[len(toks)-1].text == ")" {
		depth := 0
		wrapsAll := true
		for i := 0; i < len(toks); i++ {
			switch toks[i].text {
			case "(", "[", "{":
				depth++
			case ")", "]", "}":
				depth--
				if depth == 0 && i < len(toks)-1 {
					wrapsAll = false
				}
			}
		}
		if !wrapsAll || depth != 0 {
			break
		}
		toks = toks[1 : len(toks)-1]
	}
	return toks
}

func tokensExactEqual(a, b []lexTok) bool {
	a = stripOuterParens(a)
	b = stripOuterParens(b)
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].text != b[i].text {
			return false
		}
	}
	return true
}

// parseStatement strictly parses a self-contained Lean file containing optional
// imports, balanced namespace/section blocks, and a single public theorem or lemma.
// Any extra context declarations (axiom, def, variable, open, etc.) fail closed.
func parseStatement(src string, requireSorry bool) (*parsedStmt, error) {
	toks, err := lexLeanTokens(src)
	if err != nil {
		return nil, err
	}
	if len(toks) == 0 {
		return nil, errors.New("empty statement")
	}

	var stmt *parsedStmt
	var imports []string
	var nsStack []string

	i := 0
	for i < len(toks) {
		switch toks[i].text {
		case "import":
			if stmt != nil {
				return nil, errors.New("import after declaration")
			}
			if i+1 >= len(toks) || !identifier.MatchString(toks[i+1].text) {
				return nil, errors.New("invalid import target")
			}
			imp := toks[i+1].text
			if imp != "Mathlib" && !strings.HasPrefix(imp, "Mathlib.") {
				return nil, errors.New("unsupported non-Mathlib import: " + imp)
			}
			imports = append(imports, imp)
			i += 2
		case "namespace":
			if i+1 >= len(toks) || !identifier.MatchString(toks[i+1].text) {
				return nil, errors.New("invalid namespace name")
			}
			nsStack = append(nsStack, toks[i+1].text)
			i += 2
		case "section":
			if i+1 < len(toks) && identifier.MatchString(toks[i+1].text) && !isTopLevelKeyword(toks[i+1].text) {
				nsStack = append(nsStack, "")
				i += 2
			} else {
				nsStack = append(nsStack, "")
				i++
			}
		case "end":
			if len(nsStack) == 0 {
				return nil, errors.New("unmatched end")
			}
			top := nsStack[len(nsStack)-1]
			nsStack = nsStack[:len(nsStack)-1]
			i++
			if i < len(toks) && identifier.MatchString(toks[i].text) && !isTopLevelKeyword(toks[i].text) {
				if top != "" && toks[i].text != top {
					return nil, errors.New("mismatched end namespace")
				}
				i++
			}
		case "theorem", "lemma":
			if stmt != nil {
				return nil, errors.New("multiple declarations in statement")
			}
			parsed, nextIdx, err := parseDecl(src, toks, i, nsStack, imports, requireSorry)
			if err != nil {
				return nil, err
			}
			stmt = parsed
			i = nextIdx
		default:
			return nil, errors.New("unsupported top-level construct: " + toks[i].text)
		}
	}
	if len(nsStack) != 0 {
		return nil, errors.New("unclosed namespace or section")
	}
	if stmt == nil {
		return nil, errors.New("no target theorem or lemma found")
	}
	return stmt, nil
}

func isTopLevelKeyword(w string) bool {
	switch w {
	case "import", "namespace", "section", "end", "theorem", "lemma",
		"def", "abbrev", "axiom", "opaque", "example", "variable", "universe",
		"open", "private", "protected", "structure", "class", "inductive", "instance":
		return true
	}
	return false
}

func parseDecl(src string, toks []lexTok, start int, nsStack, imports []string, requireSorry bool) (*parsedStmt, int, error) {
	kw := toks[start].text
	if start+1 >= len(toks) || !identifier.MatchString(toks[start+1].text) {
		return nil, 0, errors.New("invalid declaration name")
	}
	shortName := toks[start+1].text
	var ns []string
	for _, seg := range nsStack {
		if seg != "" {
			ns = append(ns, seg)
		}
	}
	fullParts := append(append([]string{}, ns...), shortName)
	fullName := strings.Join(fullParts, ".")

	// Parse binders up to top-level ":".
	i := start + 2
	var binders []stmtBinder
	for i < len(toks) && toks[i].text != ":" {
		if toks[i].text != "(" {
			return nil, 0, errors.New("unsupported binder syntax: " + toks[i].text)
		}
		closeIdx := findMatchingDelim(toks, i, "(", ")")
		if closeIdx < 0 {
			return nil, 0, errors.New("unclosed binder parenthesis")
		}
		b, err := parseParenBinder(src, toks[i:closeIdx+1])
		if err != nil {
			return nil, 0, err
		}
		binders = append(binders, b)
		i = closeIdx + 1
	}
	if i >= len(toks) || toks[i].text != ":" {
		return nil, 0, errors.New("missing return type colon")
	}
	colonIdx := i
	i++

	// Scan return type until top-level ":=".
	depth := 0
	assignIdx := -1
	for j := i; j < len(toks); j++ {
		switch toks[j].text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
			if depth < 0 {
				return nil, 0, errors.New("unbalanced delimiter in type")
			}
		case ":=":
			if depth == 0 {
				assignIdx = j
			}
		}
		if assignIdx >= 0 {
			break
		}
	}
	if assignIdx <= colonIdx+1 {
		return nil, 0, errors.New("missing return type or :=")
	}
	typeToks := toks[colonIdx+1 : assignIdx]
	rawType := collapseWS(src[typeToks[0].start:typeToks[len(typeToks)-1].end])
	rawHeader := strings.TrimSpace(src[toks[start].start:toks[assignIdx].start])

	// Scan proof body until trailing "end" tokens or EOF.
	bodyStart := assignIdx + 1
	bodyEnd := len(toks)
	// Strip trailing `end` / `end <ident>` tokens that belong to enclosing namespaces.
	remEnd := len(toks)
	for k := 0; k < len(nsStack) && remEnd > bodyStart; k++ {
		if remEnd-2 >= bodyStart && toks[remEnd-2].text == "end" && identifier.MatchString(toks[remEnd-1].text) {
			remEnd -= 2
		} else if toks[remEnd-1].text == "end" {
			remEnd--
		} else {
			break
		}
	}
	bodyEnd = remEnd
	bodyToks := toks[bodyStart:bodyEnd]
	hasSorry := len(bodyToks) == 2 && bodyToks[0].text == "by" && bodyToks[1].text == "sorry"
	if requireSorry && !hasSorry {
		return nil, 0, errors.New("statement must end with := by sorry")
	}
	if len(bodyToks) == 0 {
		return nil, 0, errors.New("empty proof body")
	}

	return &parsedStmt{
		imports:    append([]string(nil), imports...),
		namespaces: ns,
		keyword:    kw,
		shortName:  shortName,
		fullName:   fullName,
		binders:    binders,
		typeTokens: typeToks,
		rawType:    rawType,
		rawHeader:  rawHeader,
		hasSorry:   hasSorry,
	}, bodyEnd, nil
}

func findMatchingDelim(toks []lexTok, openIdx int, openStr, closeStr string) int {
	depth := 0
	for i := openIdx; i < len(toks); i++ {
		if toks[i].text == openStr {
			depth++
		} else if toks[i].text == closeStr {
			depth--
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

func parseParenBinder(src string, toks []lexTok) (stmtBinder, error) {
	if len(toks) < 5 || toks[0].text != "(" || toks[len(toks)-1].text != ")" {
		return stmtBinder{}, errors.New("malformed binder")
	}
	inner := toks[1 : len(toks)-1]
	colonIdx := -1
	depth := 0
	for i, t := range inner {
		switch t.text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case ":":
			if depth == 0 {
				colonIdx = i
			}
		}
		if colonIdx >= 0 {
			break
		}
	}
	if colonIdx <= 0 || colonIdx+1 >= len(inner) {
		return stmtBinder{}, errors.New("binder missing names or type")
	}
	var names []string
	for _, t := range inner[:colonIdx] {
		if !identifier.MatchString(t.text) || strings.Contains(t.text, ".") {
			return stmtBinder{}, errors.New("invalid binder variable name: " + t.text)
		}
		names = append(names, t.text)
	}
	typeToks := inner[colonIdx+1:]
	rawType := collapseWS(src[typeToks[0].start:typeToks[len(typeToks)-1].end])
	raw := strings.TrimSpace(src[toks[0].start:toks[len(toks)-1].end])
	return stmtBinder{
		names:      names,
		typeTokens: typeToks,
		rawType:    rawType,
		raw:        raw,
	}, nil
}

type artifactPolicy struct {
	allowMathlibImports bool
	allowPrivateAwTable bool
	allowInternalDefsNS string
	allowPrivateThmNS   string
	allowPrivateThmName string
}

var forbiddenArtifactKeywords = map[string]bool{
	"variable": true, "variables": true, "open": true, "export": true,
	"notation": true, "infix": true, "infixl": true, "infixr": true, "prefix": true, "postfix": true,
	"macro": true, "macro_rules": true, "syntax": true, "declare_syntax_cat": true,
	"elab": true, "elab_rules": true, "run_cmd": true, "run_tac": true,
	"axiom": true, "opaque": true, "abbrev": true, "constant": true, "constants": true,
	"structure": true, "class": true, "inductive": true, "coinductive": true, "instance": true, "deriving": true,
	"mutual": true, "prelude": true, "initialize": true, "builtin_initialize": true,
	"register_simp_attr": true, "register_option": true, "set_option": true,
	"universe": true, "universes": true, "attribute": true, "example": true,
	"local": true, "scoped": true, "noncomputable": true, "partial": true, "unsafe": true, "meta": true,
}

// extractPublicTheorem parses an emitted Lean artifact under a strict top-level
// allowlist (blocking context smuggling, constant shadowing, and unexpected
// declarations) and extracts the unique public theorem/lemma signature.
func extractPublicTheorem(src string, pol artifactPolicy) (*parsedStmt, error) {
	toks, err := lexLeanTokens(src)
	if err != nil {
		return nil, err
	}
	var nsStack []string
	var found *parsedStmt
	for i := 0; i < len(toks); i++ {
		w := toks[i].text
		if forbiddenArtifactKeywords[w] || strings.HasPrefix(w, "#") || (w == "@" && i+1 < len(toks) && toks[i+1].text == "[") {
			return nil, errors.New("forbidden artifact construct: " + w)
		}
		switch w {
		case "import":
			if !pol.allowMathlibImports {
				return nil, errors.New("imports forbidden in artifact")
			}
			if i+1 >= len(toks) || !identifier.MatchString(toks[i+1].text) {
				return nil, errors.New("invalid artifact import")
			}
			imp := toks[i+1].text
			if imp != "Mathlib" && !strings.HasPrefix(imp, "Mathlib.") {
				return nil, errors.New("unsupported non-Mathlib import in artifact: " + imp)
			}
			i++
		case "namespace":
			if i+1 >= len(toks) || !identifier.MatchString(toks[i+1].text) {
				return nil, errors.New("invalid artifact namespace")
			}
			nsStack = append(nsStack, toks[i+1].text)
			i++
		case "section":
			nsStack = append(nsStack, "")
		case "end":
			if len(nsStack) == 0 {
				return nil, errors.New("unmatched end in artifact")
			}
			top := nsStack[len(nsStack)-1]
			nsStack = nsStack[:len(nsStack)-1]
			if i+1 < len(toks) && top != "" && toks[i+1].text == top {
				i++
			}
		case "def":
			curNS := joinNonEmpty(nsStack)
			isPrivate := i > 0 && toks[i-1].text == "private"
			if pol.allowPrivateAwTable && isPrivate && curNS == "" && i+1 < len(toks) && strings.HasPrefix(toks[i+1].text, "aw_") {
				continue
			}
			if pol.allowInternalDefsNS != "" && curNS == pol.allowInternalDefsNS {
				continue
			}
			return nil, errors.New("unexpected def in artifact")
		case "theorem", "lemma":
			if i > 0 && toks[i-1].text == "private" {
				curNS := joinNonEmpty(nsStack)
				if pol.allowPrivateThmName != "" && curNS == pol.allowPrivateThmNS && i+1 < len(toks) && toks[i+1].text == pol.allowPrivateThmName {
					continue
				}
				return nil, errors.New("unexpected private theorem in artifact")
			}
			if found != nil {
				return nil, errors.New("artifact contains multiple public theorems")
			}
			parsed, _, err := parseDecl(src, toks, i, nsStack, nil, false)
			if err != nil {
				return nil, err
			}
			found = parsed
		}
	}
	if len(nsStack) != 0 {
		return nil, errors.New("unclosed namespace or section in artifact")
	}
	if found == nil {
		return nil, errors.New("artifact contains no public theorem")
	}
	return found, nil
}

func joinNonEmpty(parts []string) string {
	var out []string
	for _, p := range parts {
		if p != "" {
			out = append(out, p)
		}
	}
	return strings.Join(out, ".")
}

// verifyExactTheoremMatch checks that an emitted artifact's sole public theorem
// has the exact same qualified name, binders, and return type as the input statement.
func verifyExactTheoremMatch(input *parsedStmt, artifactCode string, pol artifactPolicy) error {
	got, err := extractPublicTheorem(artifactCode, pol)
	if err != nil {
		return err
	}
	if got.fullName != input.fullName {
		return errors.New("theorem name mismatch: got " + got.fullName + ", want " + input.fullName)
	}
	if len(got.binders) != len(input.binders) {
		return errors.New("binder count mismatch")
	}
	for i := range input.binders {
		if len(got.binders[i].names) != len(input.binders[i].names) {
			return errors.New("binder variable count mismatch")
		}
		for j := range input.binders[i].names {
			if got.binders[i].names[j] != input.binders[i].names[j] {
				return errors.New("binder variable name mismatch")
			}
		}
		if !tokensExactEqual(got.binders[i].typeTokens, input.binders[i].typeTokens) {
			return errors.New("binder type mismatch")
		}
	}
	if !tokensExactEqual(got.typeTokens, input.typeTokens) {
		return errors.New("theorem type mismatch")
	}
	return nil
}

// verifyNegatedTheoremMatch checks that an emitted artifact's sole public theorem
// has the exact same qualified name, empty binders, and type equal to ¬ (<inputType>).
func verifyNegatedTheoremMatch(input *parsedStmt, artifactCode string, pol artifactPolicy) error {
	if len(input.binders) != 0 {
		return errors.New("negated theorem match requires zero outer binders")
	}
	got, err := extractPublicTheorem(artifactCode, pol)
	if err != nil {
		return err
	}
	if got.fullName != input.fullName {
		return errors.New("theorem name mismatch: got " + got.fullName + ", want " + input.fullName)
	}
	if len(got.binders) != 0 {
		return errors.New("emitted artifact has unexpected binders")
	}
	typeToks := stripOuterParens(got.typeTokens)
	if len(typeToks) < 2 || (typeToks[0].text != "¬" && typeToks[0].text != "Not") {
		return errors.New("emitted artifact is not a negation of input statement")
	}
	rest := typeToks[1:]
	if len(rest) > 1 {
		if rest[0].text != "(" || findMatchingDelim(rest, 0, "(", ")") != len(rest)-1 {
			return errors.New("negated theorem inner type must be parenthesized")
		}
		rest = rest[1 : len(rest)-1]
	}
	if !tokensExactEqual(rest, input.typeTokens) {
		return errors.New("negated theorem inner type mismatch")
	}
	return nil
}
