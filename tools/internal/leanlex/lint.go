package leanlex

import (
	"errors"
	"fmt"
	"strings"
	"unicode/utf8"
)

// LintOptions selects the artifact policy. The zero value forbids all
// optional command groups. Encoding and primitive checks always apply.
type LintOptions struct {
	RequireASCII         bool
	AllowImports         bool
	AllowDataDecls       bool
	AllowContextCommands bool
	PrimitivesOnly       bool // Skip command and attribute checks.
}

// SplitIdentSegments returns unescaped name components, preserving dots
// inside Lean's guillemet-escaped identifiers.
func SplitIdentSegments(ident string) []string {
	if !strings.Contains(ident, "«") {
		return strings.Split(ident, ".")
	}
	var parts []string
	quoted := false
	start := 0
	for i, r := range ident {
		switch r {
		case '«':
			quoted = true
		case '»':
			quoted = false
		case '.':
			if !quoted {
				parts = append(parts, unquoteSegment(ident[start:i]))
				start = i + 1
			}
		}
	}
	return append(parts, unquoteSegment(ident[start:]))
}

func unquoteSegment(s string) string {
	if strings.HasPrefix(s, "«") && strings.HasSuffix(s, "»") {
		return s[len("«") : len(s)-len("»")]
	}
	return s
}

// LintArtifact performs lexical checks on Lean source before structural
// validation by the caller.
func LintArtifact(src string, opts LintOptions) error {
	return LintTokens(src, Lex(src), opts)
}

// LintTokens checks src using the complete, unmodified result of Lex(src).
func LintTokens(src string, toks []Token, opts LintOptions) error {
	if !utf8.ValidString(src) {
		return errors.New("invalid UTF-8")
	}
	if opts.RequireASCII {
		for i := 0; i < len(src); i++ {
			if src[i] > 127 {
				return fmt.Errorf("non-ASCII byte 0x%02x at offset %d", src[i], i)
			}
		}
	}
	return lintCode(src, toks, opts)
}

func lintCode(src string, toks []Token, opts LintOptions) error {
	var stack []byte
	afterAt := false
	for _, t := range toks {
		if t.Unclosed {
			return errors.New("unclosed Lean token")
		}
		if t.Start < 0 || t.End < t.Start || t.End > len(src) {
			return errors.New("invalid token span")
		}
		if t.Kind == TokenLineComment || t.Kind == TokenBlockComment {
			continue
		}
		w := src[t.Start:t.End]
		if !opts.PrimitivesOnly {
			if strings.HasPrefix(w, "#") || afterAt && startsAttribute(src[t.Start:]) {
				return errors.New("forbidden artifact construct: " + w)
			}
			afterAt = w == "@"
		}
		switch t.Kind {
		case TokenInterpString:
			var holes []Token
			if scanInterpolation(w, 0, &holes) != len(w) {
				return errors.New("unclosed Lean token")
			}
			if err := lintCode(w, holes, opts); err != nil {
				return err
			}
		case TokenIdent:
			for _, seg := range SplitIdentSegments(w) {
				switch seg {
				case "sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler":
					return errors.New("forbidden Lean primitive")
				}
			}
			if !opts.PrimitivesOnly && opts.forbidsCommand(w) {
				if w == "import" {
					return errors.New("imports forbidden in artifact")
				}
				return errors.New("forbidden artifact construct: " + w)
			}
		case TokenOther, TokenPunct:
			switch w {
			case "(", "[", "{":
				stack = append(stack, w[0])
			case ")", "]", "}":
				if len(stack) == 0 || stack[len(stack)-1] != "([{"[strings.IndexByte(")]}", w[0])] {
					return errors.New("unbalanced delimiter")
				}
				stack = stack[:len(stack)-1]
			}
		}
	}
	if len(stack) != 0 {
		return errors.New("unbalanced delimiter")
	}
	return nil
}

// Also screen C-style comment separators here without treating them as
// Lean comments elsewhere (which could hide executable tokens).
func startsAttribute(rest string) bool {
	for strings.HasPrefix(rest, "/*") {
		_, tail, ok := strings.Cut(rest[2:], "*/")
		if !ok {
			return false
		}
		rest = strings.TrimLeftFunc(tail, pySpace)
	}
	return strings.HasPrefix(rest, "[")
}

func (o LintOptions) forbidsCommand(w string) bool {
	switch w {
	case "axiom", "opaque", "constant", "constants", "partial", "unsafe", "meta", "noncomputable",
		"prelude", "initialize", "builtin_initialize", "notation", "infix", "infixl", "infixr",
		"prefix", "postfix", "macro", "macro_rules", "syntax", "declare_syntax_cat", "elab",
		"elab_rules", "run_cmd", "run_tac", "export", "attribute", "register_simp_attr",
		"register_option", "set_option", "local", "scoped":
		return true
	case "import":
		return !o.AllowImports
	case "structure", "class", "inductive", "coinductive", "instance", "deriving", "mutual", "abbrev":
		return !o.AllowDataDecls
	case "variable", "variables", "open", "universe", "universes", "example":
		return !o.AllowContextCommands
	}
	return false
}
