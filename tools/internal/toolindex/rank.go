package toolindex

import (
	"fmt"
	"sort"
	"strings"
	"unicode"
)

type Query struct {
	Text                   string
	LeanConstants          []string
	Domain                 string
	IncludeNonDispatchable bool
}

type ScoredTool struct {
	Tool             ToolEntry
	Score            float64
	MatchedKeywords  []string
	MatchedConstants []string
}

func normalize(s string) string {
	return strings.Join(strings.FieldsFunc(strings.ToLower(s), func(r rune) bool { return !unicode.IsLetter(r) && !unicode.IsNumber(r) }), " ")
}

// Rank counts each shared word once across name, domain and keywords.
// Whole keywords add two points (five for phrases), a domain adds six,
// and each constant adds four for equality or two for a namespace suffix.
func Rank(idx *Index, q Query, topK int) ([]ScoredTool, error) {
	if idx == nil || topK < 1 {
		return nil, fmt.Errorf("expected index and positive topK")
	}
	text := " " + normalize(q.Text) + " "
	domain := normalize(q.Domain)
	words := map[string]bool{}
	for _, w := range strings.Fields(text) {
		words[w] = true
	}
	var out []ScoredTool
	for _, t := range idx.Tools {
		if !q.IncludeNonDispatchable && !IsDispatchable(t.Role) {
			continue
		}
		r := ScoredTool{Tool: t}
		if domain != "" && domain == normalize(t.Domain) {
			r.Score += 6
		}
		seen := map[string]bool{}
		addWords := func(s string) {
			for _, w := range strings.Fields(s) {
				if words[w] && !seen[w] {
					seen[w] = true
					r.Score++
				}
			}
		}
		addWords(normalize(t.Name))
		addWords(normalize(t.Domain))
		for _, k := range t.Keywords {
			phrase := normalize(k)
			addWords(phrase)
			if phrase != "" && strings.Contains(text, " "+phrase+" ") {
				r.MatchedKeywords = append(r.MatchedKeywords, k)
				r.Score += 2
				if strings.Contains(phrase, " ") {
					r.Score += 3
				}
			}
		}
		for _, c := range t.LeanConstants {
			best := 0
			for _, v := range q.LeanConstants {
				v = strings.TrimSpace(v)
				if v == c {
					best = 4
					break
				}
				if v != "" && (strings.HasSuffix(v, "."+c) || strings.HasSuffix(c, "."+v)) {
					best = 2
				}
			}
			if best > 0 {
				r.MatchedConstants = append(r.MatchedConstants, c)
				r.Score += float64(best)
			}
		}
		if r.Score > 0 {
			out = append(out, r)
		}
	}
	sort.Slice(out, func(i, j int) bool {
		a, b := out[i], out[j]
		if a.Score != b.Score {
			return a.Score > b.Score
		}
		x, y := len(a.MatchedKeywords)+len(a.MatchedConstants), len(b.MatchedKeywords)+len(b.MatchedConstants)
		if x != y {
			return x > y
		}
		return a.Tool.Name < b.Tool.Name
	})
	return out[:min(topK, len(out))], nil
}
