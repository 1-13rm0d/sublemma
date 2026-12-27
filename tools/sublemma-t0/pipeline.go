package main

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"regexp"
	"strings"
	"time"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

type ToolRunner interface {
	Run(context.Context, toolindex.ToolEntry, string) (string, error)
}
type Verifier interface {
	Verify(context.Context, string, string) ([]string, error)
}
type ProbeChecker interface {
	CheckProbe(context.Context, string, string) (bool, error)
}
type stage struct {
	Name   string `json:"name"`
	Status string `json:"status"`
	Detail string `json:"detail,omitempty"`
}
type result struct {
	Version int      `json:"schema_version"`
	Verdict string   `json:"verdict"`
	Reason  string   `json:"reason"`
	Matched []string `json:"matched_tools"`
	Stages  []stage  `json:"stages"`
	Wall    int64    `json:"wall_ms"`
	Hash    string   `json:"artifact_sha256,omitempty"`
	Axioms  []string `json:"verified_axioms,omitempty"`
}

func (r *result) record(name, status, detail string) {
	r.Stages = append(r.Stages, stage{name, status, detail})
}

type analysis struct {
	text, decl string
	constants  []string
	hole       int
}

var forbidden = regexp.MustCompile(`\b(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler)\b`)
var identifier = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)

type declInfo struct {
	name    string
	wordIdx int
}

func audit(src string, artifact bool) (analysis, error) {
	return auditTarget(src, artifact, "")
}

func declSorryHole(words []string, wordStarts []int, start, end int) (int, bool) {
	trimmedEnd := end
	for trimmedEnd > start {
		if words[trimmedEnd-1] == "end" {
			trimmedEnd--
			continue
		}
		if trimmedEnd-2 >= start && words[trimmedEnd-2] == "end" && identifier.MatchString(words[trimmedEnd-1]) {
			trimmedEnd -= 2
			continue
		}
		break
	}
	// Minimum valid form: theorem <name> : <type> : = by sorry (>= 6 tokens, or >= 6 with type token).
	if trimmedEnd-start < 6 {
		return -1, false
	}
	if words[trimmedEnd-4] != ":" || words[trimmedEnd-3] != "=" || words[trimmedEnd-2] != "by" || words[trimmedEnd-1] != "sorry" {
		return -1, false
	}
	for _, w := range words[start+2 : trimmedEnd-4] {
		switch w {
		case "theorem", "lemma", "example", "def", "abbrev", "instance", "axiom", "opaque",
			"structure", "class", "inductive", "private", "protected", "namespace", "section", "end":
			return -1, false
		}
	}
	if strings.Count(strings.Join(words[start:trimmedEnd], " "), ": =") != 1 {
		return -1, false
	}
	return wordStarts[trimmedEnd-1], true
}

func auditTarget(src string, artifact bool, expectedDecl string) (analysis, error) {
	a := analysis{hole: -1}
	if !utf8.ValidString(src) {
		return a, errors.New("invalid UTF-8")
	}
	var stack []byte
	var words, ns []string
	var wordStarts []int
	for _, t := range leanlex.Lex(src) {
		if t.Unclosed {
			return a, errors.New("unclosed Lean token")
		}
		if t.Kind == leanlex.TokenBlockComment || t.Kind == leanlex.TokenLineComment {
			continue
		}
		w := src[t.Start:t.End]
		if len(w) == 1 {
			if strings.Contains("([{", w) {
				stack = append(stack, w[0])
			} else if i := strings.Index(")]}", w); i >= 0 {
				if len(stack) == 0 || stack[len(stack)-1] != "([{"[i] {
					return a, errors.New("unbalanced delimiter")
				}
				stack = stack[:len(stack)-1]
			}
		}
		if t.Kind == leanlex.TokenIdent {
			a.constants = append(a.constants, w)
		}
		words = append(words, w)
		wordStarts = append(wordStarts, t.Start)
	}
	if len(stack) > 0 {
		return a, errors.New("unbalanced delimiter")
	}
	if len(words) == 0 {
		return a, errors.New("empty or comment-only input")
	}
	a.text = strings.Join(words, " ")
	if artifact && forbidden.MatchString(a.text) {
		return a, errors.New("forbidden Lean primitive")
	}
	var decls []declInfo
	nameCount := map[string]int{}
	sorryCount := 0
	for i, w := range words {
		if w == "sorry" {
			sorryCount++
		}
		switch w {
		case "namespace":
			if i+1 < len(words) {
				ns = append(ns, words[i+1])
			}
		case "section":
			ns = append(ns, "")
		case "end":
			if len(ns) > 0 {
				ns = ns[:len(ns)-1]
			}
		case "theorem", "lemma":
			if i > 0 && words[i-1] == "private" {
				continue
			}
			if i+1 >= len(words) {
				return a, errors.New("ambiguous target declaration")
			}
			parts := make([]string, 0, len(ns)+1)
			for _, seg := range ns {
				if seg != "" {
					parts = append(parts, seg)
				}
			}
			parts = append(parts, words[i+1])
			name := strings.Join(parts, ".")
			decls = append(decls, declInfo{name: name, wordIdx: i})
			nameCount[name]++
		}
	}
	switch len(decls) {
	case 0:
	case 1:
		a.decl = decls[0].name
		if !artifact && sorryCount == 1 {
			if hole, ok := declSorryHole(words, wordStarts, decls[0].wordIdx, len(words)); ok {
				a.hole = hole
			}
		}
	default:
		if artifact {
			if expectedDecl == "" || nameCount[expectedDecl] != 1 {
				return a, errors.New("ambiguous target declaration")
			}
			a.decl = expectedDecl
		} else {
			if sorryCount != 1 {
				return a, errors.New("ambiguous target declaration")
			}
			type candidate struct {
				name string
				hole int
			}
			var matched []candidate
			for k, d := range decls {
				end := len(words)
				if k+1 < len(decls) {
					end = decls[k+1].wordIdx
				}
				if hole, ok := declSorryHole(words, wordStarts, d.wordIdx, end); ok {
					matched = append(matched, candidate{name: d.name, hole: hole})
				}
			}
			if len(matched) != 1 || nameCount[matched[0].name] != 1 {
				return a, errors.New("ambiguous target declaration")
			}
			a.decl = matched[0].name
			a.hole = matched[0].hole
		}
	}
	if artifact && (!identifier.MatchString(a.decl) || (expectedDecl != "" && a.decl != expectedDecl)) {
		return a, errors.New("missing or unsupported target declaration")
	}
	if a.hole >= 0 && !identifier.MatchString(a.decl) {
		a.hole = -1
	}
	return a, nil
}

var evolve = regexp.MustCompile(`(?i)\b(cap[-_ ]*set|ramsey|sidon|combinatorial counterexample)\b`)
var spoof = regexp.MustCompile(`(?i)\b(opn|odd perfect number|spoof|divisor[-_ ]+sum|sum of divisors)\b`)

func family(name, text string) bool {
	switch name {
	case "evolve-cex":
		return evolve.MatchString(text)
	case "spoof-opn-check":
		return spoof.MatchString(text)
	}
	return false
}

type pipeline struct {
	index    *toolindex.Index
	minScore float64
	runner   ToolRunner
	verifier Verifier
}

func (p pipeline) lookupTool(name, role string) (toolindex.ToolEntry, bool) {
	if p.index == nil {
		return toolindex.ToolEntry{}, false
	}
	for _, t := range p.index.Tools {
		if t.Name == name && t.Role == role {
			return t, true
		}
	}
	return toolindex.ToolEntry{}, false
}

func adaptStatementForStage(stmt *parsedStmt, falsify bool) (*adaptedPlan, bool) {
	if stmt == nil {
		return nil, false
	}
	if falsify {
		return adaptEvolveCex(stmt)
	}
	if plan, ok := adaptFarkasCert(stmt); ok {
		return plan, true
	}
	return adaptArithWitness(stmt)
}

func (p pipeline) run(ctx context.Context, statement *string, query, domain string) (r result) {
	start := time.Now()
	defer func() { r.Wall = time.Since(start).Milliseconds() }()
	r = result{Version: 1, Verdict: "escalate_probabilistic", Reason: "no matching tool or probe", Matched: []string{}, Stages: []stage{}}
	src := query
	if statement != nil {
		src = *statement
	}
	a, err := audit(src, false)
	if err != nil || !utf8.ValidString(query) {
		r.Reason = "invalid UTF-8 query"
		if err != nil {
			r.Reason = err.Error()
		}
		r.record("statement_audit", "failed", r.Reason)
		return
	}
	r.record("statement_audit", "passed", "")
	var parsed *parsedStmt
	if statement != nil {
		if st, err := parseStatement(*statement, true); err == nil {
			parsed = st
		}
	}
	text := a.text
	if statement != nil {
		text += " " + query
	}
	ranked, err := toolindex.Rank(p.index, toolindex.Query{Text: text, LeanConstants: a.constants, Domain: domain}, len(p.index.Tools))
	if err != nil {
		r.Reason = err.Error()
		return
	}
	for _, name := range []string{"falsifier_prepass", "certifier_dispatch"} {
		falsify := name == "falsifier_prepass"
		if plan, ok := adaptStatementForStage(parsed, falsify); ok {
			role := "certifier"
			if falsify {
				role = "falsifier"
			}
			if tool, found := p.lookupTool(plan.toolName, role); found {
				if ctx.Err() != nil {
					r.Reason = ctx.Err().Error()
					return
				}
				r.Matched = append(r.Matched, tool.Name)
				code, err := p.runner.Run(ctx, tool, plan.nativeQuery)
				if err != nil || code == "" {
					r.Reason = tool.Name + " produced no Lean artifact"
					if err != nil {
						r.Reason += ": " + err.Error()
					}
					r.record(name, "unresolved", r.Reason)
					continue
				}
				r.record(name, "candidate", tool.Name)
				boundCode, expectedDecl, err := plan.verifyAndBind(code)
				if err != nil {
					r.Reason = "statement equivalence rejected: " + err.Error()
					r.record("kernel_verify", "rejected", r.Reason)
					return
				}
				r.verifyTarget(ctx, p.verifier, boundCode, expectedDecl, plan.refute)
				return
			}
		}
		matched := false
		for _, m := range ranked {
			t := m.Tool
			if !(m.Score >= p.minScore) {
				continue
			}
			if falsify {
				if t.Role != "falsifier" || !family(t.Name, text) {
					continue
				}
			} else if t.Role != "certifier" && t.Role != "screen" {
				continue
			}
			if ctx.Err() != nil {
				r.Reason = ctx.Err().Error()
				return
			}
			matched = true
			r.Matched = append(r.Matched, t.Name)
			code, err := p.runner.Run(ctx, t, query)
			if err != nil || code == "" {
				r.Reason = t.Name + " produced no Lean artifact"
				if err != nil {
					r.Reason += ": " + err.Error()
				}
				r.record(name, "unresolved", r.Reason)
				break
			}
			r.record(name, "candidate", t.Name)
			// A standalone tool certificate cannot establish a separately supplied goal
			// without an adapter verifying exact theorem-statement equivalence.
			if statement != nil {
				r.Reason = "tool artifact not bound to input statement"
				r.record("kernel_verify", "rejected", r.Reason)
				return
			}
			r.verify(ctx, p.verifier, code, falsify)
			return
		}
		if !matched {
			r.record(name, "skipped_no_match", "")
		}
	}
	if statement != nil && a.hole >= 0 {
		if p.verifier == nil {
			r.Reason = "no verifier configured"
			r.record("lean_probe", "skipped", r.Reason)
			return
		}
		checker, hasChecker := p.verifier.(ProbeChecker)
		checkUnavailable := false
		for _, tactic := range []string{"omega", "decide", "bv_decide", "grind"} {
			if ctx.Err() != nil {
				r.Reason = ctx.Err().Error()
				return
			}
			r.record("lean_probe", "attempt", tactic)
			candidate := src[:a.hole] + tactic + src[a.hole+5:]
			if hasChecker && !checkUnavailable {
				if _, err := auditTarget(candidate, true, a.decl); err != nil {
					r.Reason = "verification failed: " + err.Error()
					r.record("kernel_verify", "failed", r.Reason)
					continue
				}
				passed, err := checker.CheckProbe(ctx, candidate, a.decl)
				if ctx.Err() != nil {
					r.Reason = ctx.Err().Error()
					return
				}
				if err == nil {
					if !passed {
						r.Reason = "probe check rejected " + tactic
						r.record("lean_probe", "rejected", tactic)
						continue
					}
					r.verifyTarget(ctx, p.verifier, candidate, a.decl, false)
					if r.Hash != "" {
						return
					}
					continue
				}
				if errors.Is(err, errProbeCheckUnavailable) {
					checkUnavailable = true
					r.record("lean_probe", "fallback", "check unavailable; using certify")
				} else {
					r.Reason = "probe check failed: " + err.Error()
					r.record("lean_probe", "failed", r.Reason)
					continue
				}
			}
			r.verifyTarget(ctx, p.verifier, candidate, a.decl, false)
			if r.Hash != "" {
				return
			}
		}
	}
	return
}

func (r *result) verify(ctx context.Context, v Verifier, code string, refute bool) {
	r.verifyTarget(ctx, v, code, "", refute)
}

func (r *result) verifyTarget(ctx context.Context, v Verifier, code, expectedDecl string, refute bool) {
	a, err := auditTarget(code, true, expectedDecl)
	var axioms []string
	if err == nil {
		if v == nil {
			err = errors.New("no verifier configured")
		} else {
			axioms, err = v.Verify(ctx, code, a.decl)
		}
	}
	if err == nil && axioms == nil {
		err = errors.New("missing axiom report")
	}
	for _, ax := range axioms {
		switch ax {
		case "propext", "Classical.choice", "Quot.sound":
		default:
			err = errors.New("nonstandard axiom")
		}
	}
	if ctx.Err() != nil {
		err = ctx.Err()
	}
	if err != nil {
		r.Reason = "verification failed: " + err.Error()
		r.record("kernel_verify", "failed", r.Reason)
		return
	}
	r.record("kernel_verify", "passed", a.decl)
	r.Verdict = "proved_t0"
	if refute {
		r.Verdict = "refuted_t0"
	}
	r.Reason = "verified " + a.decl
	r.Hash = fmt.Sprintf("%x", sha256.Sum256([]byte(code)))
	r.Axioms = axioms
}
