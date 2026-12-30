package main

import (
	"fmt"
	"maps"
	"slices"
	"strings"
)

// Only the matching view is unfolded. The parsed source remains the contract
// for the public declaration. Reject ambiguous scope instead of capturing names.
type aliases map[string][]lexTok

func mentions(ts []lexTok, name string) bool {
	for _, t := range ts {
		if t.text == name || strings.HasPrefix(t.text, name+".") {
			return true
		}
	}
	return false
}

const maxUnfoldTokens = 4096

func unfold(ts []lexTok, env aliases, depth int) ([]lexTok, bool) {
	if depth > 48 || len(ts) == 0 || len(ts) > maxUnfoldTokens {
		return nil, false
	}
	var out []lexTok
	for len(ts) > 0 {
		t := ts[0]
		switch t.text {
		case "(":
			end := findMatchingDelim(ts, 0, "(", ")")
			if end < 2 {
				return nil, false
			}
			inner, ok := unfold(ts[1:end], env, depth+1)
			if !ok {
				return nil, false
			}
			out = append(out, t)
			out = append(out, inner...)
			out = append(out, ts[end])
			ts = ts[end+1:]
		case "let":
			if len(ts) < 6 || !isSimpleIdent(ts[1].text) {
				return nil, false
			}
			name := ts[1].text
			start := 2
			if ts[start].text == ":" {
				if !isSimpleIdent(ts[3].text) && ts[3].text != "ℚ" && ts[3].text != "ℕ" && ts[3].text != "ℤ" {
					return nil, false
				}
				start = 4
			}
			if ts[start].text != ":=" {
				return nil, false
			}
			start++
			end := start
			nested := 0
			for ; end < len(ts); end++ {
				switch ts[end].text {
				case "(":
					end = findMatchingDelim(ts, end, "(", ")")
					if end < 0 {
						return nil, false
					}
				case "let":
					nested++
				case ";", "in":
					nested--
				}
				if nested < 0 {
					break
				}
			}
			if end >= len(ts)-1 || mentions(ts[start:end], name) {
				return nil, false
			}
			val, ok := unfold(ts[start:end], env, depth+1)
			if !ok || mentions(val, name) {
				return nil, false
			}
			for _, v := range env {
				if mentions(v, name) {
					return nil, false
				}
			}
			next := maps.Clone(env)
			next[name] = stripOuterParens(val)
			body, ok := unfold(ts[end+1:], next, depth+1)
			if !ok {
				return nil, false
			}
			// An inline let owns the rest of the expression, including weaker operators.
			if len(out) > 0 && out[len(out)-1].text != "," && len(body) > 1 {
				out = append(out, lexTok{text: "("})
				out = append(out, body...)
				out = append(out, lexTok{text: ")"})
			} else {
				out = append(out, body...)
			}
			ts = nil
		case "∀", "∃", "forall", "exists":
			parts := splitTopLevelOp(ts, ",", ",")
			if len(parts) < 2 {
				return nil, false
			}
			head := parts[0]
			// Scope starts after each binder type. Expand aliases there too
			// (for example Fin u), never in the binder name itself.
			next := maps.Clone(env)
			out = append(out, t)
			for group := head[1:]; len(group) > 0; {
				paren := group[0].text == "("
				inner := group
				if paren {
					end := findMatchingDelim(group, 0, "(", ")")
					if end < 2 {
						return nil, false
					}
					out = append(out, group[0])
					inner = group[1:end]
					group = group[end+1:]
				} else {
					group = nil
				}
				names := inner
				for i, tok := range inner {
					if tok.text == ":" {
						names = inner[:i]
						typ, ok := unfold(inner[i+1:], next, depth+1)
						if !ok {
							return nil, false
						}
						out = append(out, inner[:i+1]...)
						out = append(out, typ...)
						break
					}
				}
				if len(names) == len(inner) {
					out = append(out, names...)
				}
				if paren {
					out = append(out, lexTok{text: ")"})
				}
				for _, n := range names {
					if !isSimpleIdent(n.text) {
						return nil, false
					}
					delete(next, n.text)
					for _, v := range next {
						if mentions(v, n.text) {
							return nil, false
						}
					}
				}
			}
			out = append(out, ts[len(head)])
			env = next
			ts = ts[len(head)+1:]
		case "fun", "λ":
			if len(env) > 0 {
				return nil, false
			}
			out = append(out, t)
			ts = ts[1:]
		default:
			// A projection is a single token. Leaving it intact could expose an outer binding.
			if head, _, hasDot := strings.Cut(t.text, "."); hasDot {
				if _, bound := env[head]; bound {
					return nil, false
				}
			}
			if val, ok := env[t.text]; ok {
				if len(val) == 1 {
					out = append(out, val...)
				} else {
					out = append(out, lexTok{text: "("})
					out = append(out, val...)
					out = append(out, lexTok{text: ")"})
				}
			} else {
				out = append(out, t)
			}
			ts = ts[1:]
		}
		if len(out) > maxUnfoldTokens {
			return nil, false
		}
	}
	return out, true
}

// Peel leading typed universals into the same view as declaration binders.
// Keep their order for intro in proofs against the original header.
func matchingView(stmt *parsedStmt) (*parsedStmt, bool) {
	if stmt == nil {
		return nil, false
	}
	v := *stmt
	v.binders = append([]stmtBinder(nil), stmt.binders...)
	var ok bool
	for i, b := range v.binders {
		v.binders[i].typeTokens, ok = unfold(b.typeTokens, aliases{}, 0)
		if !ok {
			return nil, false
		}
	}
	ts, ok := unfold(stmt.typeTokens, aliases{}, 0)
	if !ok {
		return nil, false
	}
	ts = stripOuterParens(ts)
	v.unfoldedType = ts
	for len(ts) > 0 && ts[0].text == "∀" {
		head := splitTopLevelOp(ts, ",", ",")[0]
		if len(head) < 2 || len(head) >= len(ts) || !mentions(head, ":") {
			break
		}
		raw := strings.Join(tokTexts(head[1:]), " ")
		if head[1].text != "(" {
			raw = "(" + raw + ")"
		}
		toks, err := lexLeanTokens(raw)
		if err != nil {
			return nil, false
		}
		for len(toks) > 0 {
			end := findMatchingDelim(toks, 0, "(", ")")
			if end < 0 {
				return nil, false
			}
			b, err := parseParenBinder(raw, toks[:end+1])
			if err != nil {
				return nil, false
			}
			v.binders = append(v.binders, b)
			toks = toks[end+1:]
		}
		ts = stripOuterParens(ts[len(head)+1:])
	}
	seen := map[string]bool{}
	for _, b := range v.binders {
		for _, name := range b.names {
			if seen[name] {
				return nil, false
			}
			seen[name] = true
		}
	}
	v.typeTokens = ts
	return &v, len(ts) > 0
}

// Reconstitute a closed universal for adapters that search for a counterexample.
func universalTokens(v *parsedStmt, variable func([]lexTok) bool) ([]lexTok, bool) {
	if len(v.binders) == 0 {
		return v.typeTokens, true
	}
	var vars, hyps []string
	for _, b := range v.binders {
		typ := strings.Join(tokTexts(b.typeTokens), " ")
		if variable(b.typeTokens) && len(hyps) == 0 {
			vars = append(vars, fmt.Sprintf("(%s : %s)", strings.Join(b.names, " "), typ))
		} else if len(b.names) == 1 {
			hyps = append(hyps, "("+typ+") → ")
		} else {
			return nil, false
		}
	}
	if len(vars) == 0 {
		return nil, false
	}
	ts, err := lexLeanTokens("∀ " + strings.Join(vars, " ") + ", " + strings.Join(hyps, "") + strings.Join(tokTexts(v.typeTokens), " "))
	return ts, err == nil
}

// Lean conjunctions associate to the right. Carry the actual projection
// path through explicit parentheses so a bridge can cite each leaf.
func conjuncts(ts []lexTok, name string, depth int) []stmtBinder {
	if depth > 64 {
		return nil
	}
	ts = stripOuterParens(ts)
	// A leading binder scopes over the entire conjunction.
	if len(ts) == 0 || slices.Contains([]string{"∀", "forall", "∃", "exists", "fun", "λ", "let"}, ts[0].text) {
		return []stmtBinder{{names: []string{name}, typeTokens: ts}}
	}
	parts := splitTopLevelOp(ts, "∧", "/\\")
	// A weaker connective at this depth owns the conjunction.
	if len(parts) == 1 || len(splitTopLevelOp(ts, "∨", "\\/")) > 1 ||
		len(splitTopLevelImplies(ts)) > 1 || len(splitTopLevelOp(ts, "↔", "<->")) > 1 {
		return []stmtBinder{{names: []string{name}, typeTokens: ts}}
	}
	var leaves []stmtBinder
	for i, part := range parts {
		path := name
		if i < len(parts)-1 {
			path += ".1"
			name += ".2"
		}
		sub := conjuncts(part, path, depth+1)
		if len(sub) == 0 || len(sub) > 128-len(leaves) {
			return nil
		}
		leaves = append(leaves, sub...)
	}
	return leaves
}
