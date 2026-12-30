// Package leanlex provides shared Lean 4 lexical scanning and comment-stripping
// primitives used by the Go certificate tools.
package leanlex

import (
	"regexp"
	"strings"
	"unicode"
	"unicode/utf8"
)

// TokenKind classifies a Lean 4 lexical token returned by Lex.
type TokenKind int

const (
	TokenIdent TokenKind = iota
	TokenString
	TokenRawString
	TokenInterpString
	TokenChar
	TokenLineComment
	TokenBlockComment
	TokenPunct
	TokenOther
)

// Token is a single lexical span in Lean 4 source text.
type Token struct {
	Kind     TokenKind
	Start    int
	End      int
	Unclosed bool
}

// BlankOptions controls comment-blanking behavior in BlankComments.
type BlankOptions struct {
	// MultilineStrings allows ordinary "..." strings to span newlines.
	MultilineStrings bool
	// FullCharLiterals skips general Lean char literals ('a', '\n', etc.);
	// when false, only '"' is skipped to preserve legacy single-line scanning.
	FullCharLiterals bool
}

var charLiteralRE = regexp.MustCompile(`^'(?:[^'\\\r\n]|\\(?:[\\'"nrt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'`)

func pySpace(r rune) bool {
	return unicode.IsSpace(r) || (r >= 0x1C && r <= 0x1F)
}

func asciiWord(ch byte) bool {
	return ch == '\'' || ch == '_' || (ch >= 'a' && ch <= 'z') ||
		(ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9')
}

func runeAt(s string, i int) (rune, int) {
	if s[i] < utf8.RuneSelf {
		return rune(s[i]), 1
	}
	return utf8.DecodeRuneInString(s[i:])
}

// StringEnd returns the byte index immediately after an ordinary Lean string
// literal starting at s[i] == '"', or -1 if unclosed (or spanning a newline
// when multiline is false).
func StringEnd(s string, i int, multiline bool) int {
	if i < 0 || i >= len(s) || s[i] != '"' {
		return -1
	}
	j := i + 1
	for j < len(s) {
		switch s[j] {
		case '"':
			return j + 1
		case '\n':
			if !multiline {
				return -1
			}
			j++
		case '\\':
			if j+1 >= len(s) || (!multiline && s[j+1] == '\n') {
				return -1
			}
			_, w := runeAt(s, j+1)
			j += 1 + w
		default:
			_, w := runeAt(s, j)
			j += w
		}
	}
	return -1
}

func isWordBeforeLiteral(r rune) bool {
	return isIdentCont(r) && r != '!' && r != '?'
}

func lastRuneBefore(s string, i int) rune {
	r, _ := utf8.DecodeLastRuneInString(s[:i])
	return r
}

func hasLiteralPrefixBoundary(s string, i int) bool {
	if i == 0 {
		return true
	}
	prev := lastRuneBefore(s, i)
	if isWordBeforeLiteral(prev) || prev == '`' {
		return false
	}
	if prev == '.' && i >= 2 {
		prev2 := lastRuneBefore(s, i-1)
		if isIdentCont(prev2) || prev2 == '»' {
			return false
		}
	}
	return true
}

func hasRawStringOpener(s string, i int) bool {
	if i < 0 || i >= len(s) || s[i] != 'r' {
		return false
	}
	j := i + 1
	for j < len(s) && s[j] == '#' {
		j++
	}
	return j < len(s) && s[j] == '"'
}

// RawStringEnd returns the byte index immediately after a Lean 4 raw string
// literal starting at s[i], or -1. Lean allows zero or more '#' delimiters.
func RawStringEnd(s string, i int) int {
	if i < 0 || i >= len(s) || s[i] != 'r' {
		return -1
	}
	if !hasLiteralPrefixBoundary(s, i) {
		return -1
	}
	j := i + 1
	for j < len(s) && s[j] == '#' {
		j++
	}
	hashes := j - (i + 1)
	if j >= len(s) || s[j] != '"' {
		return -1
	}
	closing := `"` + strings.Repeat("#", hashes)
	if idx := strings.Index(s[j+1:], closing); idx >= 0 {
		return j + 1 + idx + len(closing)
	}
	return -1
}

// scanInterpolatedStringEnd scans a Lean 4 interpolated string literal starting
// at s[i:i+3] (s!", m!", or f!") using an explicit stack to track nested
// interpolated strings and brace depth inside { ... } interpolation holes.
// Returns the byte index immediately after the closing quote, or -1 if the
// literal, any hole, or any nested literal/comment/escaped identifier is unclosed.
func scanInterpolatedStringEnd(s string, i int) int {
	return scanInterpolation(s, i, nil)
}

// InterpHoleTokens returns tokens from all holes, including nested holes and
// enclosing braces, with byte offsets relative to lit. It reports false unless
// lit is a single complete interpolated string.
func InterpHoleTokens(lit string) ([]Token, bool) {
	var holes []Token
	if scanInterpolation(lit, 0, &holes) != len(lit) {
		return nil, false
	}
	return holes, true
}

// scanInterpolation optionally collects hole tokens in source order, including
// their enclosing braces. Nested strings share the same iterative scan.
func scanInterpolation(s string, i int, holes *[]Token) int {
	n := len(s)
	if i < 0 || i+2 >= n || s[i+1] != '!' || s[i+2] != '"' {
		return -1
	}
	if s[i] != 's' && s[i] != 'm' && s[i] != 'f' {
		return -1
	}
	// Each stack entry tracks an active interpolated string's brace nesting
	// depth inside its current { ... } hole (0 means scanning literal text).
	stack := make([]int, 1, 8)
	j := i + 3
	for j < n {
		top := len(stack) - 1
		if stack[top] == 0 {
			switch s[j] {
			case '"':
				stack = stack[:top]
				if len(stack) == 0 {
					return j + 1
				}
				j++
			case '\\':
				if j+1 >= n {
					return -1
				}
				_, w := runeAt(s, j+1)
				j += 1 + w
			case '{':
				if holes != nil {
					*holes = append(*holes, Token{Kind: TokenOther, Start: j, End: j + 1})
				}
				stack[top] = 1
				j++
			default:
				_, w := runeAt(s, j)
				j += w
			}
			continue
		}

		// Inside a { ... } interpolation hole: scan Lean term tokens until the
		// matching '}' returns stack[top] to 0.
		r, w := runeAt(s, j)
		if pySpace(r) {
			j += w
			continue
		}
		start, kind := j, TokenOther
		switch {
		case s[j] == '}':
			stack[top]--
			j++
		case s[j] == '{':
			stack[top]++
			j++
		case strings.HasPrefix(s[j:], "--"):
			if nextNL := strings.IndexByte(s[j:], '\n'); nextNL >= 0 {
				j += nextNL
			} else {
				j = n
			}
			continue
		case strings.HasPrefix(s[j:], "/-"):
			end, unclosed := BlockCommentEnd(s, j)
			if unclosed {
				return -1
			}
			j = end
			continue
		case s[j] == 'r' && j+1 < n && (s[j+1] == '#' || s[j+1] == '"') &&
			(j == 0 || s[j-1] != '`'):
			if size := RawStringEnd(s[j:], 0); size >= 0 {
				kind = TokenRawString
				j += size
			} else if hasRawStringOpener(s, j) {
				return -1
			} else {
				kind = TokenIdent
				j = scanIdentPart(s, j)
			}
		case (s[j] == 's' || s[j] == 'm' || s[j] == 'f') && j+2 < n && s[j+1] == '!' && s[j+2] == '"' &&
			(j == 0 || s[j-1] != '`'):
			stack = append(stack, 0)
			kind = TokenString // Mark the literal boundary before its own holes.
			j += 3
		case s[j] == '"':
			kind = TokenString
			end := StringEnd(s, j, true)
			if end < 0 {
				return -1
			}
			j = end
		case s[j] == '\'':
			if end := CharLiteralEnd(s, j); end >= 0 {
				kind = TokenChar
				j = end
			} else {
				j++
			}
		case '0' <= s[j] && s[j] <= '9':
			j = numeralEnd(s, j)
		case strings.HasPrefix(s[j:], "«") || isIdentStart(r):
			kind = TokenIdent
			end := scanIdentPart(s, j)
			if end < 0 {
				return -1
			}
			for end < n && s[end] == '.' && end+1 < n {
				next := scanIdentPart(s, end+1)
				if next < 0 {
					break
				}
				end = next
			}
			j = end
		default:
			j += w
		}
		if holes != nil {
			*holes = append(*holes, Token{Kind: kind, Start: start, End: j})
		}
	}
	return -1
}

// InterpolatedStringEnd returns the byte index immediately after an adjacent
// Lean 4 interpolated string literal (s!"...", m!"...", f!"...") starting at s[i],
// scanning { ... } interpolation holes with Lean lexical rules, or -1 if unclosed.
func InterpolatedStringEnd(s string, i int) int {
	if i < 0 || i+2 >= len(s) || s[i+1] != '!' || s[i+2] != '"' {
		return -1
	}
	if s[i] != 's' && s[i] != 'm' && s[i] != 'f' {
		return -1
	}
	if !hasLiteralPrefixBoundary(s, i) {
		return -1
	}
	return scanInterpolatedStringEnd(s, i)
}

// CharLiteralEnd returns the byte index immediately after a Lean 4 character
// literal starting at s[i] == '\”, or -1 if not a valid char literal.
func CharLiteralEnd(s string, i int) int {
	if i < 0 || i >= len(s) || s[i] != '\'' {
		return -1
	}
	if m := charLiteralRE.FindString(s[i:]); m != "" {
		return i + len(m)
	}
	return -1
}

// EscapedIdentEnd returns the byte index immediately after a guillemet-escaped
// Lean identifier «...» starting at s[i], or -1 if unclosed.
func EscapedIdentEnd(s string, i int) int {
	if i < 0 || i >= len(s) || !strings.HasPrefix(s[i:], "«") {
		return -1
	}
	if end := strings.Index(s[i+len("«"):], "»"); end >= 0 {
		return i + len("«") + end + len("»")
	}
	return -1
}

// BlockCommentEnd returns the byte index immediately after a nested Lean block
// comment starting at s[i:] == "/-", and whether the comment was unclosed.
func BlockCommentEnd(s string, i int) (int, bool) {
	if i < 0 || i >= len(s) || !strings.HasPrefix(s[i:], "/-") {
		return i, false
	}
	depth, j := 1, i+2
	for j < len(s) && depth > 0 {
		switch {
		case strings.HasPrefix(s[j:], "/-"):
			depth++
			j += 2
		case strings.HasPrefix(s[j:], "-/"):
			depth--
			j += 2
		default:
			j++
		}
	}
	return j, depth != 0
}

// IsDeclHeaderLine reports whether a comment-stripped Lean line begins with a
// declaration, attribute, or scope keyword.
func IsDeclHeaderLine(line string) bool {
	line = strings.TrimLeftFunc(line, pySpace)
	if strings.HasPrefix(line, "@") || strings.HasPrefix(line, "scoped[") {
		return true
	}
	word := line
	if end := strings.IndexFunc(line, pySpace); end != -1 {
		word = line[:end]
	}
	switch word {
	case "namespace", "section", "mutual", "end", "private", "public", "protected",
		"meta", "noncomputable", "unsafe", "partial", "nonrec", "local", "scoped",
		"theorem", "lemma", "def", "abbrev", "instance", "structure", "class",
		"inductive", "opaque", "axiom":
		return true
	}
	return false
}

// StripLine strips Lean line and nested block comments from a single line while
// updating the caller's block-comment nesting depth. Returns (cleaned, compatible),
// where compatible is false when a Unicode char-literal word-boundary requires
// fallback to Python's Unicode word-boundary table.
func StripLine(line string, depth *int) (string, bool) {
	if *depth == 0 && !strings.Contains(line, "--") && !strings.Contains(line, "/-") {
		return line, true
	}
	var cleaned strings.Builder
	inString := false
	for i := 0; i < len(line); {
		rest := line[i:]
		if *depth != 0 {
			switch {
			case strings.HasPrefix(rest, "/-"):
				*depth++
				i += 2
			case strings.HasPrefix(rest, "-/"):
				*depth--
				cleaned.WriteByte(' ')
				i += 2
			default:
				i++
			}
			continue
		}
		if inString {
			if line[i] == '\\' && i+1 < len(line) {
				_, width := utf8.DecodeRuneInString(line[i+1:])
				cleaned.WriteString(line[i : i+1+width])
				i += 1 + width
				continue
			}
			if line[i] == '"' {
				inString = false
			}
		} else {
			switch {
			case strings.HasPrefix(rest, "--"):
				return cleaned.String(), true
			case strings.HasPrefix(rest, "/-"):
				*depth++
				i += 2
				continue
			case line[i] == '"':
				inString = true
			case line[i] == '\'':
				if end := CharLiteralEnd(line, i); end >= 0 {
					if i > 0 && line[i-1] >= utf8.RuneSelf {
						// Python's Unicode word-boundary table governs this case.
						return "", false
					}
					if i > 0 && asciiWord(line[i-1]) {
						break
					}
					cleaned.WriteString(line[i:end])
					i = end
					continue
				}
			case strings.HasPrefix(rest, "«"):
				if end := EscapedIdentEnd(line, i); end >= 0 {
					cleaned.WriteString(line[i:end])
					i = end
					continue
				}
			}
		}
		cleaned.WriteByte(line[i])
		i++
	}
	return cleaned.String(), true
}

// StripCommentsWithDocs removes Lean line and nested block comments from src,
// preserving line structure in code and returning concatenated block comment
// bodies in docs.
func StripCommentsWithDocs(src string) (code, docs string) {
	if !utf8.ValidString(src) {
		src = string([]rune(src))
	}
	var out, docBuf strings.Builder
	start := 0
	for _, tok := range Lex(src) {
		switch tok.Kind {
		case TokenLineComment:
			out.WriteString(src[start:tok.Start])
			start = tok.End
		case TokenBlockComment:
			out.WriteString(src[start:tok.Start])
			end := tok.End - 2
			if tok.Unclosed {
				end = tok.End
				for dropped := 0; dropped < 2 && end > tok.Start+2; dropped++ {
					_, size := utf8.DecodeLastRuneInString(src[tok.Start+2 : end])
					end -= size
				}
			}
			body := src[tok.Start+2 : end]
			docBuf.WriteString(body)
			docBuf.WriteByte('\n')
			for newlines := strings.Count(body, "\n"); newlines > 0; newlines-- {
				out.WriteByte('\n')
			}
			out.WriteByte(' ')
			start = tok.End
		}
	}
	out.WriteString(src[start:])
	return out.String(), docBuf.String()
}

func spacesKeepingNewlines(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for _, r := range s {
		if r == '\n' {
			b.WriteByte('\n')
		} else {
			b.WriteByte(' ')
		}
	}
	return b.String()
}

// BlankCommentsFromTokens replaces Lean line and nested block comments
// (including docstrings) using a pre-lexed token stream from Lex(text),
// preserving newlines and string/char literals without re-lexing text.
// Returns text directly when tokens contain no comment spans.
func BlankCommentsFromTokens(text string, tokens []Token) string {
	hasComment := false
	for _, tok := range tokens {
		if tok.Kind == TokenLineComment || tok.Kind == TokenBlockComment {
			hasComment = true
			break
		}
	}
	if !hasComment {
		return text
	}
	var out strings.Builder
	out.Grow(len(text))
	last := 0
	for _, tok := range tokens {
		if tok.Kind != TokenLineComment && tok.Kind != TokenBlockComment {
			continue
		}
		if tok.Start < last || tok.End < tok.Start || tok.End > len(text) {
			continue
		}
		out.WriteString(text[last:tok.Start])
		out.WriteString(spacesKeepingNewlines(text[tok.Start:tok.End]))
		last = tok.End
	}
	out.WriteString(text[last:])
	return out.String()
}

// BlankComments replaces Lean line and nested block comments (including
// docstrings) with spaces (one space per rune), preserving newlines and
// string/char literals.
func BlankComments(text string, opts BlankOptions) string {
	if opts.MultilineStrings && opts.FullCharLiterals {
		return BlankCommentsFromTokens(text, Lex(text))
	}
	var out strings.Builder
	out.Grow(len(text))
	n := len(text)
	last := 0
	i := 0
	for i < n {
		c := text[i]
		switch {
		case c == 'r' && i+1 < n && (text[i+1] == '#' || text[i+1] == '"') && hasLiteralPrefixBoundary(text, i):
			if e := RawStringEnd(text, i); e >= 0 {
				i = e
				continue
			}
			if hasRawStringOpener(text, i) {
				i = n
				continue
			}
		case (c == 's' || c == 'm' || c == 'f') && i+2 < n && text[i+1] == '!' && text[i+2] == '"' && hasLiteralPrefixBoundary(text, i):
			if e := scanInterpolatedStringEnd(text, i); e >= 0 {
				i = e
				continue
			}
			// Unclosed interpolated string extends to EOF.
			i = n
			continue
		case strings.HasPrefix(text[i:], "«"):
			if e := EscapedIdentEnd(text, i); e >= 0 {
				i = e
				continue
			}
			i = n
			continue
		case c == '"':
			if e := StringEnd(text, i, opts.MultilineStrings); e >= 0 {
				i = e
				continue
			}
			if opts.MultilineStrings {
				// Unclosed multiline string extends to EOF.
				i = n
				continue
			}
		case c == '\'':
			if opts.FullCharLiterals {
				if i == 0 || !isWordBeforeLiteral(lastRuneBefore(text, i)) {
					if e := CharLiteralEnd(text, i); e >= 0 {
						i = e
						continue
					}
				}
			} else if i+2 < n && text[i+1] == '"' && text[i+2] == '\'' &&
				(i == 0 || !isWordBeforeLiteral(lastRuneBefore(text, i))) {
				i += 3
				continue
			}
		case c == '-' && i+1 < n && text[i+1] == '-':
			e := strings.IndexByte(text[i:], '\n')
			if e < 0 {
				e = n
			} else {
				e += i
			}
			out.WriteString(text[last:i])
			out.WriteString(spacesKeepingNewlines(text[i:e]))
			i, last = e, e
			continue
		case c == '/' && i+1 < n && text[i+1] == '-':
			j, _ := BlockCommentEnd(text, i)
			out.WriteString(text[last:i])
			out.WriteString(spacesKeepingNewlines(text[i:j]))
			i, last = j, j
			continue
		}
		_, w := runeAt(text, i)
		i += w
	}
	out.WriteString(text[last:])
	return out.String()
}

func isIdentStart(r rune) bool {
	// Lean's Init.Meta.Defs.isIdFirst, including the isLetterLike ranges.
	return 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' || r == '_' ||
		0x3b1 <= r && r <= 0x3c9 && r != 'λ' ||
		0x391 <= r && r <= 0x3a9 && r != 'Π' && r != 'Σ' ||
		0x3ca <= r && r <= 0x3fb || 0x1f00 <= r && r <= 0x1ffe ||
		0x2100 <= r && r <= 0x214f || 0x1d49c <= r && r <= 0x1d59f ||
		0xc0 <= r && r <= 0xff && r != '×' && r != '÷' || 0x100 <= r && r <= 0x17f
}

func isIdentCont(r rune) bool {
	return isIdentStart(r) || '0' <= r && r <= '9' || r == '\'' || r == '!' || r == '?' ||
		0x2080 <= r && r <= 0x2089 || 0x2090 <= r && r <= 0x209c ||
		0x1d62 <= r && r <= 0x1d6a || r == 0x2c7c
}

// Numerals can abut a raw string. Keep base prefixes, digit separators, and
// exponents with the numeral so their letters cannot swallow the next token.
const decimalDigits = `[0-9](?:_*[0-9])*`

var numeralRE = regexp.MustCompile(`^(?:0[bB](?:_*[01])+|0[oO](?:_*[0-7])+|0[xX](?:_*[0-9a-fA-F])+|` +
	decimalDigits + `(?:\.(?:` + decimalDigits + `)?)?(?:[eE][+-]?` + decimalDigits + `)?)`)

func numeralEnd(src string, i int) int {
	// Generated proof certificates contain long runs of plain decimal digits.
	end := i + 1
	for end < len(src) && '0' <= src[end] && src[end] <= '9' {
		end++
	}
	if end == len(src) {
		return end
	}
	based := src[i] == '0' && end == i+1 && strings.IndexByte("bBoOxX", src[end]) >= 0
	if based || strings.IndexByte("_.eE", src[end]) >= 0 {
		end = i + len(numeralRE.FindString(src[i:]))
		if end < len(src) && src[end-1] == '.' && src[end] == '.' {
			end-- // Both dots belong to the range token.
		}
	}
	return end
}

func scanIdentPart(s string, i int) int {
	if strings.HasPrefix(s[i:], "«") {
		return EscapedIdentEnd(s, i)
	}
	r, w := runeAt(s, i)
	if !isIdentStart(r) {
		return -1
	}
	j := i + w
	for j < len(s) {
		r2, w2 := runeAt(s, j)
		if !isIdentCont(r2) {
			break
		}
		j += w2
	}
	return j
}

// Lex tokenizes Lean 4 source text into non-whitespace tokens with exact byte
// spans, covering comments, ordinary/raw/interpolated strings, char literals,
// guillemet-escaped identifiers, and qualified names (including _root_.).
func Lex(src string) []Token {
	var tokens []Token
	n := len(src)
	for i := 0; i < n; {
		r, w := runeAt(src, i)
		if pySpace(r) {
			i += w
			continue
		}
		switch {
		case strings.HasPrefix(src[i:], "--"):
			end := strings.IndexByte(src[i:], '\n')
			if end < 0 {
				end = n
			} else {
				end += i
			}
			tokens = append(tokens, Token{Kind: TokenLineComment, Start: i, End: end})
			i = end
		case strings.HasPrefix(src[i:], "/-"):
			end, unclosed := BlockCommentEnd(src, i)
			tokens = append(tokens, Token{Kind: TokenBlockComment, Start: i, End: end, Unclosed: unclosed})
			i = end
		case src[i] == 'r' && i+1 < n && (src[i+1] == '#' || src[i+1] == '"') &&
			(i == 0 || src[i-1] != '`'): // a backtick introduces a name literal
			if size := RawStringEnd(src[i:], 0); size >= 0 {
				end := i + size
				tokens = append(tokens, Token{Kind: TokenRawString, Start: i, End: end})
				i = end
				continue
			}
			// An opening quote after the optional hashes starts a raw literal.
			if hasRawStringOpener(src, i) {
				tokens = append(tokens, Token{Kind: TokenRawString, Start: i, End: n, Unclosed: true})
				i = n
				continue
			}
			end := scanIdentPart(src, i)
			tokens = append(tokens, Token{Kind: TokenIdent, Start: i, End: end})
			i = end
		case (src[i] == 's' || src[i] == 'm' || src[i] == 'f') && i+2 < n && src[i+1] == '!' && src[i+2] == '"' &&
			(i == 0 || src[i-1] != '`'):
			if end := scanInterpolatedStringEnd(src, i); end >= 0 {
				tokens = append(tokens, Token{Kind: TokenInterpString, Start: i, End: end})
				i = end
			} else {
				tokens = append(tokens, Token{Kind: TokenInterpString, Start: i, End: n, Unclosed: true})
				i = n
			}
		case src[i] == '"':
			if end := StringEnd(src, i, true); end >= 0 {
				tokens = append(tokens, Token{Kind: TokenString, Start: i, End: end})
				i = end
			} else {
				tokens = append(tokens, Token{Kind: TokenString, Start: i, End: n, Unclosed: true})
				i = n
			}
		case src[i] == '\'':
			if end := CharLiteralEnd(src, i); end >= 0 {
				tokens = append(tokens, Token{Kind: TokenChar, Start: i, End: end})
				i = end
			} else {
				tokens = append(tokens, Token{Kind: TokenPunct, Start: i, End: i + 1})
				i++
			}
		case '0' <= src[i] && src[i] <= '9':
			end := numeralEnd(src, i)
			tokens = append(tokens, Token{Kind: TokenOther, Start: i, End: end})
			i = end
		case strings.HasPrefix(src[i:], "«") || isIdentStart(r):
			end := scanIdentPart(src, i)
			if end < 0 {
				tokens = append(tokens, Token{Kind: TokenIdent, Start: i, End: n, Unclosed: true})
				i = n
				continue
			}
			for end < n && src[end] == '.' && end+1 < n {
				next := scanIdentPart(src, end+1)
				if next < 0 {
					break
				}
				end = next
			}
			tokens = append(tokens, Token{Kind: TokenIdent, Start: i, End: end})
			i = end
		default:
			tokens = append(tokens, Token{Kind: TokenOther, Start: i, End: i + w})
			i += w
		}
	}
	return tokens
}
