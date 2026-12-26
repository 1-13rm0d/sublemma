package main

import (
	"sort"
	"strings"
	"unicode"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

var leanKeywords = map[string]bool{
	"abbrev": true, "axiom": true, "by": true, "calc": true, "class": true,
	"def": true, "deriving": true, "do": true, "else": true, "end": true,
	"exact": true, "exists": true, "extends": true, "forall": true, "from": true,
	"fun": true, "have": true, "if": true, "import": true, "in": true,
	"inductive": true, "instance": true, "lemma": true, "let": true, "match": true,
	"module": true, "namespace": true, "noncomputable": true, "open": true,
	"private": true, "protected": true, "public": true, "rcases": true,
	"refine": true, "return": true, "rw": true, "section": true, "set_option": true,
	"show": true, "simp": true, "sorry": true, "structure": true, "suffices": true,
	"then": true, "theorem": true, "variable": true, "where": true, "with": true,
	"Prop": true, "Type": true, "Sort": true, "True": true, "False": true,
}

var proseStopWords = map[string]bool{
	"a": true, "an": true, "and": true, "are": true, "as": true, "at": true,
	"be": true, "by": true, "for": true, "from": true, "if": true, "in": true,
	"is": true, "it": true, "of": true, "on": true, "or": true, "that": true,
	"the": true, "this": true, "to": true, "we": true, "with": true,
}

// splitIdentSubtokens breaks a Lean identifier like `Nat.Prime.dvd_mul` or
// `isPrimePow_nat_iff` into normalized lowercase tokens including the full
// qualified name, dot segments, and snake/camel sub-tokens.
func splitIdentSubtokens(ident string, out *[]string) {
	clean := strings.Trim(ident, "«»")
	if clean == "" {
		return
	}
	lower := strings.ToLower(clean)
	*out = append(*out, lower)

	dotParts := strings.Split(clean, ".")
	if len(dotParts) > 1 {
		for _, dp := range dotParts {
			if dp != "" {
				*out = append(*out, strings.ToLower(dp))
			}
		}
	}
	for _, dp := range dotParts {
		for _, sp := range strings.Split(dp, "_") {
			if sp == "" {
				continue
			}
			// Split camelCase segments (e.g., isPrimePow -> is, prime, pow).
			runes := []rune(sp)
			start := 0
			for i := 1; i < len(runes); i++ {
				prevLower := unicode.IsLower(runes[i-1]) || unicode.IsDigit(runes[i-1])
				currUpper := unicode.IsUpper(runes[i])
				if prevLower && currUpper {
					seg := strings.ToLower(string(runes[start:i]))
					if len(seg) >= 2 {
						*out = append(*out, seg)
					}
					start = i
				}
			}
			seg := strings.ToLower(string(runes[start:]))
			if len(seg) >= 2 && seg != lower {
				*out = append(*out, seg)
			}
		}
	}
}

// tokenizeLeanText uses tools/internal/leanlex to tokenize Lean declarations,
// signatures, and queries into BM25 term frequencies and Lean constant names.
func tokenizeLeanText(src string) (terms []string, constants []string) {
	if strings.TrimSpace(src) == "" {
		return nil, nil
	}
	toks := leanlex.Lex(src)
	constSeen := make(map[string]bool)
	for _, tk := range toks {
		if tk.Kind != leanlex.TokenIdent {
			continue
		}
		raw := strings.TrimSpace(src[tk.Start:tk.End])
		if raw == "" || leanKeywords[raw] {
			continue
		}
		splitIdentSubtokens(raw, &terms)
		// Treat multi-char or qualified identifiers as candidate Lean constants.
		clean := strings.Trim(raw, "«»")
		if len(clean) >= 2 && !constSeen[clean] {
			constSeen[clean] = true
			constants = append(constants, clean)
		}
	}
	sort.Strings(constants)
	return terms, constants
}

// tokenizeProse tokenizes docstrings and Markdown templates into lowercase word terms.
func tokenizeProse(src string) []string {
	if strings.TrimSpace(src) == "" {
		return nil
	}
	var out []string
	var cur strings.Builder
	flush := func() {
		if cur.Len() == 0 {
			return
		}
		w := cur.String()
		cur.Reset()
		if len(w) >= 2 && !proseStopWords[w] {
			out = append(out, w)
		}
	}
	for _, r := range src {
		if unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_' || r == '.' {
			cur.WriteRune(unicode.ToLower(r))
		} else {
			flush()
		}
	}
	flush()
	return out
}

func termFreqs(tokens []string) map[string]uint16 {
	tf := make(map[string]uint16, len(tokens))
	for _, tok := range tokens {
		if tf[tok] < ^uint16(0) {
			tf[tok]++
		}
	}
	return tf
}
