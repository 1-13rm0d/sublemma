package main

import (
	"fmt"
	"sort"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

// ParseMeta carries source-level metadata attached to each parsed declaration.
type ParseMeta struct {
	Module         string
	Origin         string
	LeanToolchain  string
	SourcePath     string
	SourceSHA256   string
	Axioms         []string
	AxiomsVerified bool
	ProblemID      string
	ArtifactKind   string
}

type scopeFrame struct {
	kind     string // "namespace" | "section" | "mutual"
	name     string
	segments []string
}

type rawDecl struct {
	declName     string
	declKind     string
	visibility   string
	docstring    string
	startByte    int
	sigStartByte int
	startLine    int
	bodyTokStart int
	nameTokenIdx int
}

var declKeywords = map[string]bool{
	"theorem":   true,
	"lemma":     true,
	"def":       true,
	"abbrev":    true,
	"structure": true,
	"inductive": true,
	"class":     true,
	"instance":  true,
	"axiom":     true,
	"opaque":    true,
}

// Keep these separate from leanStopWords, which also includes tactic names
// that can be valid declaration names.
var structuralAndTermKeywords = map[string]bool{
	"where": true, "by": true, "with": true, "let": true, "have": true,
	"show": true, "from": true, "fun": true, "match": true, "if": true,
	"then": true, "else": true, "do": true, "return": true, "for": true,
	"in": true, "unless": true, "try": true, "catch": true, "finally": true,
	"deriving": true, "extends": true, "nomatch": true, "forall": true, "exists": true,
}

var declModifiers = map[string]bool{
	"private":       true,
	"protected":     true,
	"public":        true,
	"noncomputable": true,
	"partial":       true,
	"unsafe":        true,
	"nonrec":        true,
	"scoped":        true,
	"local":         true,
	"meta":          true,
}

var importModifiers = map[string]bool{
	"public":  true,
	"private": true,
	"meta":    true,
	"all":     true,
}

var boundaryCommands = map[string]bool{
	"example":                      true,
	"infix":                        true,
	"infixl":                       true,
	"infixr":                       true,
	"prefix":                       true,
	"postfix":                      true,
	"declare_syntax_cat":           true,
	"run_cmd":                      true,
	"run_elab":                     true,
	"syntax_cat":                   true,
	"macro_rules":                  true,
	"elab_rules":                   true,
	"universes":                    true,
	"variables":                    true,
	"include":                      true,
	"omit":                         true,
	"register_option":              true,
	"builtin_initialize":           true,
	"alias":                        true,
	"notation3":                    true,
	"initialize_simps_projections": true,
	"namespace":                    true,
	"section":                      true,
	"end":                          true,
	"open":                         true,
	"variable":                     true,
	"universe":                     true,
	"set_option":                   true,
	"attribute":                    true,
	"notation":                     true,
	"macro":                        true,
	"syntax":                       true,
	"elab":                         true,
	"initialize":                   true,
	"export":                       true,
	"mutual":                       true,
	"module":                       true,
	"import":                       true,
}

// leanStopWords filters Lean keywords and common tactic names from constants_used
// so downstream retrieval and consolidation focus on mathematical constants.
var leanStopWords = map[string]bool{
	"theorem": true, "lemma": true, "def": true, "abbrev": true, "structure": true,
	"inductive": true, "class": true, "instance": true, "axiom": true, "opaque": true,
	"private": true, "protected": true, "public": true, "noncomputable": true,
	"partial": true, "unsafe": true, "nonrec": true, "scoped": true, "local": true,
	"meta": true, "by": true, "where": true, "with": true, "let": true, "have": true,
	"show": true, "from": true, "fun": true, "match": true, "if": true, "then": true,
	"else": true, "do": true, "return": true, "for": true, "in": true, "unless": true,
	"try": true, "catch": true, "finally": true, "import": true, "namespace": true,
	"section": true, "end": true, "open": true, "variable": true, "universe": true,
	"set_option": true, "attribute": true, "deriving": true, "extends": true,
	"at": true, "as": true, "using": true, "only": true, "sorry": true, "admit": true,
	"Prop": true, "Type": true, "Sort": true, "true": true, "false": true,
	"rfl": true, "simp": true, "simp_all": true, "dsimp": true, "rw": true, "rwa": true,
	"erw": true, "exact": true, "apply": true, "intro": true, "intros": true,
	"rintro": true, "rcases": true, "obtain": true, "cases": true, "induction": true,
	"constructor": true, "refine": true, "calc": true, "omega": true, "ring": true,
	"ring_nf": true, "linarith": true, "nlinarith": true, "positivity": true,
	"norm_num": true, "decide": true, "native_decide": true, "trivial": true,
	"assumption": true, "contradiction": true, "exfalso": true, "unfold": true,
	"push_neg": true, "push_cast": true, "norm_cast": true, "exact_mod_cast": true,
	"field_simp": true, "ext": true, "funext": true, "congr": true, "aesop": true,
	"tauto": true, "grind": true, "bv_decide": true, "lia": true, "gcongr": true,
	"fin_cases": true, "interval_cases": true, "use": true, "exists": true,
	"left": true, "right": true, "split": true, "clear": true, "rename_i": true,
	"subst": true, "revert": true, "generalize": true, "specialize": true,
	"change": true, "conv": true, "all_goals": true, "any_goals": true,
	"first": true, "repeat": true, "done": true, "suffices": true, "by_cases": true,
	"by_contra": true, "simpa": true, "aesop_cat": true, "abel": true, "group": true,
	"module": true, "expose": true, "nomatch": true, "_": true,
}

type codeTok struct {
	tok     leanlex.Token
	origIdx int
	line    int
	col     int
	text    string
}

func lexSource(src string) ([]leanlex.Token, []codeTok, []string, []int) {
	tokens := leanlex.Lex(src)
	lineStarts := computeLineStarts(src)

	// Build a slice of non-comment code tokens alongside their original indices
	// so we can easily look up doc comments immediately preceding declarations.
	code := make([]codeTok, 0, len(tokens))
	for i, tok := range tokens {
		if tok.Kind == leanlex.TokenLineComment || tok.Kind == leanlex.TokenBlockComment {
			continue
		}
		line, col := byteToLineCol(lineStarts, tok.Start)
		code = append(code, codeTok{
			tok:     tok,
			origIdx: i,
			line:    line,
			col:     col,
			text:    src[tok.Start:tok.End],
		})
	}

	// Pass 1: Extract imports.
	var imports []string
	for i := 0; i < len(code); i++ {
		if i > 0 && code[i-1].line == code[i].line {
			continue
		}
		idx := i
		for idx < len(code) && code[idx].line == code[i].line &&
			code[idx].tok.Kind == leanlex.TokenIdent && importModifiers[code[idx].text] {
			idx++
		}
		if idx < len(code) && code[idx].line == code[i].line &&
			code[idx].tok.Kind == leanlex.TokenIdent && code[idx].text == "import" {
			impLine := code[idx].line
			j := idx + 1
			for j < len(code) && code[j].line == impLine {
				if code[j].tok.Kind == leanlex.TokenIdent && !importModifiers[code[j].text] {
					imports = append(imports, code[j].text)
				}
				j++
			}
		}
	}
	imports = uniqueSorted(imports)

	return tokens, code, imports, lineStarts
}

// ParseLeanSource extracts top-level declarations from Lean 4 source text using
// sublemma's internal/leanlex tokenizer.
func ParseLeanSource(src string, meta ParseMeta) []CatalogEntry {
	tokens, code, imports, lineStarts := lexSource(src)
	var scopes []scopeFrame
	var decls []rawDecl

	// Track line-start positions of all top-level commands/attributes/declarations
	// so we know where each declaration ends.
	type topMarker struct {
		startByte int
		codeIdx   int
	}
	var markers []topMarker

	indent := -1
	depth := 0
	for i := 0; i < len(code); i++ {
		ct := code[i]
		// Consider the first token on a command line. Deeper lines continue
		// the current command until a scope opens a fresh layout.
		if depth != 0 || i > 0 && code[i-1].line == ct.line || indent >= 0 && ct.col > indent && ct.text != "end" {
			depth = adjustDepth(depth, ct.text)
			continue
		}
		// Skip leading @[...] attribute blocks and declaration modifiers to see
		// what top-level form begins at this line.
		stmtStartIdx := i
		stmtStartByte := ct.tok.Start
		stmtStartLine := ct.line
		visibility := "public"
		j := i
		sawAttrOrMod := false
		for j < len(code) {
			if code[j].text == "@" && j+1 < len(code) && code[j+1].text == "[" {
				sawAttrOrMod = true
				j = skipBracketed(code, j+1, "[", "]")
				continue
			}
			if code[j].tok.Kind == leanlex.TokenIdent && declModifiers[code[j].text] {
				sawAttrOrMod = true
				if code[j].text == "private" {
					visibility = "private"
				} else if code[j].text == "protected" {
					visibility = "protected"
				}
				j++
				continue
			}
			break
		}

		if j == len(code) {
			break
		}
		kw := code[j].text
		if !boundaryCommands[kw] && !declKeywords[kw] && kw != "#" && !sawAttrOrMod {
			depth = adjustDepth(depth, ct.text)
			continue
		}
		markers = append(markers, topMarker{startByte: stmtStartByte, codeIdx: stmtStartIdx})
		indent = ct.col
		i = j
		switch kw {
		case "namespace", "section", "mutual", "end":
			name := ""
			if kw != "mutual" && j+1 < len(code) && code[j+1].line == code[j].line && code[j+1].tok.Kind == leanlex.TokenIdent {
				name = code[j+1].text
			}
			if kw == "end" {
				scopes = popScope(scopes, name)
			} else {
				scopes = append(scopes, scopeFrame{kind: kw, name: name, segments: splitNamespace(name)})
			}
			indent = -1
		default:
			if !declKeywords[kw] {
				depth = adjustDepth(depth, kw)
				continue
			}
			declName, nameIdx, sigStartByte := parseDeclName(code, j, kw, stmtStartLine, scopes)
			doc := findPrecedingDocstring(src, tokens, code[stmtStartIdx].origIdx)
			decls = append(decls, rawDecl{
				declName:     declName,
				declKind:     kw,
				visibility:   visibility,
				docstring:    doc,
				startByte:    stmtStartByte,
				sigStartByte: sigStartByte,
				startLine:    stmtStartLine,
				bodyTokStart: stmtStartIdx,
				nameTokenIdx: nameIdx,
			})
		}
	}

	// Pass 3: Resolve exact endByte / endLine / bodyTokEnd for each declaration
	// using the next top-level marker (trimmed of preceding doc comments & blank lines).
	markerIdx := 0
	out := make([]CatalogEntry, 0, len(decls))
	for di := range decls {
		d := decls[di]
		for markerIdx < len(markers) && markers[markerIdx].startByte <= d.startByte {
			markerIdx++
		}

		endByte := len(src)
		bodyTokEnd := len(code)
		if markerIdx < len(markers) {
			nextM := markers[markerIdx]
			endByte = trimBeforeNextMarker(src, tokens, d.startByte, nextM.startByte, code[nextM.codeIdx].origIdx)
			bodyTokEnd = nextM.codeIdx
		} else {
			endByte = trimTrailingBlankBytes(src, d.startByte, len(src))
		}
		if endByte < d.startByte {
			endByte = d.startByte
		}

		endLine := d.startLine
		if endByte > 0 {
			endLine, _ = byteToLineCol(lineStarts, endByte-1)
		}
		if endLine < d.startLine {
			endLine = d.startLine
		}
		lineCount := endLine - d.startLine + 1

		sigEndByte := findSignatureEnd(code, d.bodyTokStart, bodyTokEnd, d.declKind, d.sigStartByte, endByte)
		sigText := normalizeSignature(src, d.sigStartByte, sigEndByte)

		tokStart := min(d.nameTokenIdx+1, bodyTokEnd)
		binderVars := extractBinderVars(code, tokStart, bodyTokEnd, sigEndByte)
		consts, hasSorry := extractConstantsAndSorry(code[tokStart:bodyTokEnd], endByte, d.declName, binderVars)

		out = append(out, CatalogEntry{
			SchemaVersion:  CatalogSchemaVersion,
			DeclName:       d.declName,
			DeclKind:       d.declKind,
			Visibility:     d.visibility,
			Module:         meta.Module,
			Origin:         meta.Origin,
			TypeSignature:  sigText,
			ConstantsUsed:  consts,
			Imports:        append([]string(nil), imports...),
			LineCount:      lineCount,
			StartLine:      d.startLine,
			EndLine:        endLine,
			LeanToolchain:  meta.LeanToolchain,
			Axioms:         append([]string(nil), meta.Axioms...),
			AxiomsVerified: meta.AxiomsVerified,
			HasSorry:       hasSorry,
			SourcePath:     meta.SourcePath,
			SourceSHA256:   meta.SourceSHA256,
			Docstring:      d.docstring,
			ProblemID:      meta.ProblemID,
			ArtifactKind:   meta.ArtifactKind,
		})
	}
	return out
}

func computeLineStarts(src string) []int {
	starts := []int{0}
	for i := 0; i < len(src); i++ {
		if src[i] == '\n' && i+1 < len(src) {
			starts = append(starts, i+1)
		}
	}
	return starts
}

func byteToLineCol(lineStarts []int, pos int) (int, int) {
	if pos < 0 {
		pos = 0
	}
	idx := sort.Search(len(lineStarts), func(i int) bool {
		return lineStarts[i] > pos
	}) - 1
	if idx < 0 {
		idx = 0
	}
	return idx + 1, pos - lineStarts[idx]
}

func adjustDepth(depth int, tok string) int {
	switch tok {
	case "(", "{", "[", "⟨", "⦃":
		return depth + 1
	case ")", "}", "]", "⟩", "⦄":
		if depth > 0 {
			return depth - 1
		}
	}
	return depth
}

func skipBracketed(code []codeTok, openIdx int, openTok, closeTok string) int {
	if openIdx >= len(code) || code[openIdx].text != openTok {
		return openIdx
	}
	d := 0
	for k := openIdx; k < len(code); k++ {
		if code[k].text == openTok {
			d++
		} else if code[k].text == closeTok {
			d--
			if d == 0 {
				return k + 1
			}
		}
	}
	return len(code)
}

func splitNamespace(ns string) []string {
	raw := strings.Split(ns, ".")
	out := make([]string, 0, len(raw))
	for _, s := range raw {
		if s != "" && s != "_root_" {
			out = append(out, s)
		}
	}
	return out
}

func popScope(scopes []scopeFrame, endName string) []scopeFrame {
	if len(scopes) == 0 {
		return scopes
	}
	if endName == "" {
		return scopes[:len(scopes)-1]
	}
	// Consume only exact components at the top of the stack.
	original := scopes
	for len(scopes) > 0 {
		n := len(scopes) - 1
		frame := scopes[n]
		if frame.name == endName {
			return scopes[:n]
		}
		if frame.kind != "namespace" {
			break
		}
		if strings.HasSuffix(frame.name, "."+endName) {
			frame.name = strings.TrimSuffix(frame.name, "."+endName)
			frame.segments = splitNamespace(frame.name)
			scopes[n] = frame
			return scopes
		}
		if !strings.HasSuffix(endName, "."+frame.name) {
			break
		}
		endName = strings.TrimSuffix(endName, "."+frame.name)
		scopes = scopes[:n]
	}
	return original
}

func qualifyName(scopes []scopeFrame, rawName string) string {
	if strings.HasPrefix(rawName, "_root_.") {
		return strings.TrimPrefix(rawName, "_root_.")
	}
	var prefix []string
	for _, sc := range scopes {
		if sc.kind == "namespace" {
			prefix = append(prefix, sc.segments...)
		}
	}
	if len(prefix) == 0 {
		return rawName
	}
	return strings.Join(prefix, ".") + "." + rawName
}

func parseDeclName(code []codeTok, kwIdx int, kw string, startLine int, scopes []scopeFrame) (string, int, int) {
	next := kwIdx + 1
	if kw == "instance" && next+3 < len(code) && code[next].text == "(" && code[next+1].text == "priority" && code[next+2].text == ":" && code[next+3].text == "=" {
		next = skipBracketed(code, next, "(", ")")
	}
	if next < len(code) && code[next].tok.Kind == leanlex.TokenIdent {
		name := code[next].text
		if !declKeywords[name] && !boundaryCommands[name] && !declModifiers[name] && !structuralAndTermKeywords[name] {
			return qualifyName(scopes, name), next, code[next].tok.End
		}
	}
	return qualifyName(scopes, fmt.Sprintf("<anonymous_%s@L%d>", kw, startLine)), next - 1, code[next-1].tok.End
}

func findPrecedingDocstring(src string, tokens []leanlex.Token, stmtOrigIdx int) string {
	if stmtOrigIdx <= 0 {
		return ""
	}
	prev := tokens[stmtOrigIdx-1]
	if prev.Kind != leanlex.TokenBlockComment {
		return ""
	}
	raw := src[prev.Start:prev.End]
	if prev.Unclosed || len(raw) < 5 || !strings.HasPrefix(raw, "/--") || !strings.HasSuffix(raw, "-/") {
		return ""
	}
	// Only attach if no blank line separates the docstring from the declaration.
	between := src[prev.End:tokens[stmtOrigIdx].Start]
	if strings.Count(between, "\n") > 1 {
		return ""
	}
	inner := strings.TrimSpace(raw[3 : len(raw)-2])
	return collapseSpaces(inner)
}

func trimBeforeNextMarker(src string, tokens []leanlex.Token, declStart, nextStart, nextOrigIdx int) int {
	cut := nextStart
	// Exclude any doc comment or line comments immediately attached to the next declaration.
	k := nextOrigIdx - 1
	for k >= 0 {
		t := tokens[k]
		if t.Start <= declStart {
			break
		}
		if t.Kind != leanlex.TokenBlockComment && t.Kind != leanlex.TokenLineComment {
			break
		}
		between := src[t.End:cut]
		if strings.Count(between, "\n") > 1 {
			break
		}
		// Only pull back doc comments (`/--`) or column-0 header comments directly above the next decl.
		raw := src[t.Start:t.End]
		if strings.HasPrefix(raw, "/--") || (t.Start == 0 || src[t.Start-1] == '\n') {
			cut = t.Start
			k--
			continue
		}
		break
	}
	return trimTrailingBlankBytes(src, declStart, cut)
}

func trimTrailingBlankBytes(src string, minPos, endPos int) int {
	if endPos > len(src) {
		endPos = len(src)
	}
	for endPos > minPos {
		c := src[endPos-1]
		if c == ' ' || c == '\t' || c == '\r' || c == '\n' {
			endPos--
			continue
		}
		break
	}
	return endPos
}

func findSignatureEnd(code []codeTok, tokStart, tokEnd int, declKind string, sigStartByte, declEndByte int) int {
	depth, pending := 0, 0
	// Match alternatives belong to the result type. A later dedented
	// pattern starts the declaration's own equations.
	inMatch := false
	armIndent := -1
	for k := tokStart; k < tokEnd; k++ {
		ct := code[k]
		if ct.tok.Start < sigStartByte {
			continue
		}
		if ct.tok.Start >= declEndByte {
			break
		}
		if depth == 0 {
			switch ct.text {
			case "let", "have", "letI", "haveI":
				pending++
			case "match":
				inMatch = true
			}
			// Lean lexes `:=` as two `TokenOther` tokens (`:` and `=`) with adjacent byte spans.
			if ct.text == ":" && k+1 < tokEnd && code[k+1].text == "=" && code[k+1].tok.Start == ct.tok.End {
				if pending == 0 {
					return ct.tok.Start
				}
				pending--
			}
			if ct.tok.Kind == leanlex.TokenIdent && ct.text == "where" {
				return ct.tok.Start
			}
			if ct.text == "|" {
				atStart := k == 0 || code[k-1].line < ct.line
				if inMatch && (armIndent < 0 || !atStart || ct.col >= armIndent) {
					if armIndent < 0 {
						armIndent = ct.col
					}
				} else if declKind == "inductive" || equationHead(code[k:tokEnd]) {
					return ct.tok.Start
				}
			}
		}
		depth = adjustDepth(depth, ct.text)
	}
	return declEndByte
}

// A clause has a pattern followed by a top-level =>. A second bar
// (as in |x|) or a declaration assignment rules it out.
func equationHead(code []codeTok) bool {
	depth := 0
	for i := 1; i+1 < len(code); i++ {
		t := code[i]
		if depth == 0 {
			if t.text == "|" || t.text == "fun" || t.text == "match" || t.text == ":" && code[i+1].text == "=" {
				return false
			}
			if t.text == "=" && code[i+1].text == ">" && t.tok.End == code[i+1].tok.Start {
				return true
			}
		}
		depth = adjustDepth(depth, t.text)
	}
	return false
}

func normalizeSignature(src string, start, end int) string {
	if end <= start {
		return ""
	}
	chunk := src[start:end]
	var b strings.Builder
	last := 0
	for _, t := range leanlex.Lex(chunk) {
		if t.Kind == leanlex.TokenBlockComment || t.Kind == leanlex.TokenLineComment {
			continue
		}
		if b.Len() > 0 && t.Start > last {
			b.WriteByte(' ')
		}
		b.WriteString(chunk[t.Start:t.End])
		last = t.End
	}
	return b.String()
}

func collapseSpaces(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

// extractBinderVars captures parameter names bound in `(x y : T)`, `{x : T}`,
// or `⦃x : T⦄` binders inside a declaration's signature so they do not pollute
// constants_used.
func extractBinderVars(code []codeTok, start, end, sigEnd int) map[string]bool {
	vars := map[string]bool{}
	depth := 0
	for i := start; i < end && code[i].tok.Start < sigEnd; i++ {
		t := code[i].text
		if depth == 0 {
			if t == ":" {
				break
			}
			if t == "(" || t == "{" || t == "[" || t == "⦃" {
				j := i + 1
				for j < end && code[j].tok.Kind == leanlex.TokenIdent && !strings.Contains(code[j].text, ".") {
					j++
				}
				if j < end && code[j].text == ":" {
					for _, v := range code[i+1 : j] {
						vars[v.text] = true
					}
				}
			}
		}
		depth = adjustDepth(depth, t)
	}
	return vars
}

func extractConstantsAndSorry(toks []codeTok, declEndByte int, selfDeclName string, binderVars map[string]bool) ([]string, bool) {
	selfShort := selfDeclName
	if idx := strings.LastIndexByte(selfDeclName, '.'); idx >= 0 {
		selfShort = selfDeclName[idx+1:]
	}
	seen := make(map[string]struct{})
	out := make([]string, 0)
	hasSorry := false
	for _, ct := range toks {
		if ct.tok.Start >= declEndByte {
			break
		}
		if ct.tok.Kind != leanlex.TokenIdent {
			continue
		}
		id := ct.text
		if id == "sorry" || id == "admit" || strings.TrimPrefix(id, "_root_.") == "sorryAx" {
			hasSorry = true
		}
		if bare := strings.TrimPrefix(id, "_root_."); bare == selfDeclName || bare == selfShort {
			continue
		}
		if leanStopWords[id] || binderVars[id] {
			continue
		}
		if _, ok := seen[id]; ok {
			continue
		}
		seen[id] = struct{}{}
		out = append(out, id)
	}
	sort.Strings(out)
	return out, hasSorry
}
