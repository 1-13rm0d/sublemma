package certkit

import (
	"errors"
	"fmt"
	"strings"
	"unicode/utf8"
)

// Standard CLI exit codes shared by certificate engines.
const (
	ExitOK      = 0
	ExitInvalid = 1
	ExitUsage   = 2
)

const maxLeanIdentLen = 128

// leanReservedNames is a curated denylist of Lean 4.36 keywords, declaration
// modifiers (including nonrec, public, meta, coinductive), and common
// Init.Prelude core names (including id, Nat, Int, Rat, Prop, Type, Eq) that
// must not be shadowed by emitted theorem or variable identifiers.
var leanReservedNames = map[string]struct{}{
	// Keywords, commands & declaration modifiers
	"_": {}, "_root_": {}, "abbrev": {}, "admit": {}, "attribute": {}, "axiom": {}, "by": {},
	"catch": {}, "class": {}, "coinductive": {}, "def": {}, "deriving": {}, "do": {}, "else": {},
	"end": {}, "example": {}, "export": {}, "extends": {}, "finally": {},
	"for": {}, "from": {}, "fun": {}, "have": {}, "hiding": {}, "if": {},
	"import": {}, "in": {}, "inductive": {}, "infix": {}, "infixl": {},
	"infixr": {}, "instance": {}, "lemma": {}, "let": {}, "local": {},
	"macro": {}, "macro_rules": {}, "match": {}, "meta": {}, "mut": {}, "mutual": {},
	"namespace": {}, "nomatch": {}, "noncomputable": {}, "nonrec": {},
	"notation": {}, "opaque": {}, "open": {}, "partial": {}, "postfix": {},
	"prefix": {}, "private": {}, "protected": {}, "public": {}, "rec": {}, "renaming": {},
	"return": {}, "scoped": {}, "section": {}, "set_option": {}, "show": {},
	"sorry": {}, "structure": {}, "suffices": {}, "syntax": {}, "then": {}, "theorem": {},
	"try": {}, "universe": {}, "unless": {}, "unsafe": {}, "variable": {},
	"where": {}, "with": {}, "native_decide": {},
	// Common Init.Prelude types & constants
	"Add": {}, "And": {}, "Array": {}, "BEq": {}, "BitVec": {}, "Bool": {},
	"ByteArray": {}, "Char": {}, "Classical": {}, "Coe": {}, "Decidable": {},
	"DecidableEq": {}, "Div": {}, "Empty": {}, "Eq": {}, "Exists": {},
	"False": {}, "Fin": {}, "Float": {}, "Function": {}, "HEq": {}, "IO": {},
	"Iff": {}, "Inhabited": {}, "Init": {}, "Int": {}, "LE": {}, "LT": {},
	"Lean": {}, "List": {}, "Mod": {}, "Mul": {}, "Nat": {}, "Neg": {},
	"Nonempty": {}, "Not": {}, "OfNat": {}, "Option": {}, "Or": {}, "Ord": {},
	"PEmpty": {}, "PSigma": {}, "PUnit": {}, "Pow": {}, "Prod": {}, "Prop": {},
	"Quot": {}, "Quotient": {}, "Rat": {}, "Sigma": {}, "Sort": {}, "Std": {},
	"String": {}, "Sub": {}, "Subtype": {}, "Sum": {}, "True": {}, "Type": {},
	"UInt16": {}, "UInt32": {}, "UInt64": {}, "UInt8": {}, "USize": {},
	"Unit": {}, "false": {}, "id": {}, "rfl": {}, "true": {},
}

// ValidateLeanIdent verifies that name is a 1..128-byte ASCII identifier
// matching [A-Za-z_][A-Za-z0-9_]* that does not appear in the package's
// curated denylist (leanReservedNames and forbiddenLeanTokens). It is a
// conservative lexical guard, not a full Lean grammar parser.
func ValidateLeanIdent(name, field string) error {
	if name == "" {
		return fmt.Errorf("%s: empty Lean identifier", field)
	}
	if len(name) > maxLeanIdentLen {
		return fmt.Errorf("%s: Lean identifier length %d exceeds limit %d", field, len(name), maxLeanIdentLen)
	}
	if _, reserved := leanReservedNames[name]; reserved {
		return fmt.Errorf("%s: %q is a reserved Lean keyword or core name", field, name)
	}
	if _, forbidden := forbiddenLeanTokens[name]; forbidden {
		return fmt.Errorf("%s: %q is a forbidden Lean trust-boundary token", field, name)
	}
	for i := 0; i < len(name); i++ {
		c := name[i]
		isAlpha := (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_'
		isDigit := c >= '0' && c <= '9'
		if i == 0 && !isAlpha {
			return fmt.Errorf("%s: Lean identifier %q must start with ASCII letter or '_'", field, name)
		}
		if !isAlpha && !isDigit {
			return fmt.Errorf("%s: Lean identifier %q contains invalid byte %q", field, name, c)
		}
	}
	return nil
}

// theoremNameExtraKeywords lists additional Lean 4 keyword tokens rejected by
// ValidateTheoremName on top of ValidateLeanIdent's denylist. Over-rejection
// is harmless for an emitted declaration name, so the set is conservative.
var theoremNameExtraKeywords = map[string]struct{}{
	"at": {}, "binder_predicate": {}, "builtin_initialize": {}, "calc": {},
	"constant": {}, "decreasing_by": {}, "declare_syntax_cat": {}, "elab": {},
	"elab_rules": {}, "exists": {}, "forall": {}, "include": {}, "initialize": {},
	"nofun": {}, "omit": {}, "termination_by": {}, "this": {}, "throw": {},
}

// ValidateTheoremName validates a caller-supplied theorem name for emitted
// Lean source. It applies ValidateLeanIdent, additionally rejects the Lean
// keyword tokens in theoremNameExtraKeywords, and rejects any exact
// (case-sensitive) collision with a generated declaration name in reserved.
func ValidateTheoremName(name, field string, reserved []string) error {
	if err := ValidateLeanIdent(name, field); err != nil {
		return err
	}
	if _, keyword := theoremNameExtraKeywords[name]; keyword {
		return fmt.Errorf("%s: %q is a reserved Lean keyword", field, name)
	}
	for _, generated := range reserved {
		if name == generated {
			return fmt.Errorf("%s: %q collides with a generated Lean declaration name", field, name)
		}
	}
	return nil
}

const maxDottedTheoremNameLen = 256

// ValidateDottedTheoremName validates a caller-supplied hierarchical (or
// single-segment) Lean theorem name such as "ChabautyDescent.Cert" or
// "my_cert". It enforces total length in 1..256 bytes, rejects empty,
// leading/trailing, or consecutive '.' segments, validates every '.'-separated
// segment with ValidateLeanIdent and theoremNameExtraKeywords, and rejects any
// exact (case-sensitive) collision of either the final segment or full dotted
// name against reserved.
func ValidateDottedTheoremName(name, field string, reserved []string) error {
	if name == "" {
		return fmt.Errorf("%s: empty Lean theorem name", field)
	}
	if len(name) > maxDottedTheoremNameLen {
		return fmt.Errorf("%s: Lean theorem name length %d exceeds limit %d", field, len(name), maxDottedTheoremNameLen)
	}
	segs := strings.Split(name, ".")
	for _, seg := range segs {
		if seg == "" {
			return fmt.Errorf("%s: dotted Lean theorem name %q contains empty segment", field, name)
		}
		if err := ValidateTheoremName(seg, field, nil); err != nil {
			return err
		}
	}
	short := segs[len(segs)-1]
	for _, generated := range reserved {
		if short == generated || name == generated {
			return fmt.Errorf("%s: %q collides with a generated Lean declaration name", field, name)
		}
	}
	return nil
}

// forbiddenLeanTokens are trust-boundary constructs disallowed in emitted
// zero-trust Lean 4 certificates.
var forbiddenLeanTokens = map[string]struct{}{
	"native_decide":      {},
	"native":             {},
	"sorry":              {},
	"admit":              {},
	"axiom":              {},
	"unsafe":             {},
	"partial":            {},
	"opaque":             {},
	"implemented_by":     {},
	"extern":             {},
	"attribute":          {},
	"set_option":         {},
	"skipKernelTC":       {},
	"sorryAx":            {},
	"ofReduceBool":       {},
	"ofReduceNat":        {},
	"trustCompiler":      {},
	"run_cmd":            {},
	"run_tac":            {},
	"run_elab":           {},
	"run_meta":           {},
	"elab":               {},
	"elab_rules":         {},
	"macro":              {},
	"macro_rules":        {},
	"syntax":             {},
	"declare_syntax_cat": {},
	"notation":           {},
	"prefix":             {},
	"infix":              {},
	"infixl":             {},
	"infixr":             {},
	"postfix":            {},
	"dbg_trace":          {},
	"include_str":        {},
	"initialize":         {},
	"builtin_initialize": {},
	"import":             {},
}

// LintLeanSource performs a static lexical pre-check of emitted ASCII-code
// Init-only zero-trust Lean 4 certificates (intended to pair with
// internal/leancore kernel verification). It rejects invalid UTF-8, unclosed
// comments or strings, any non-ASCII code point outside comments and plain
// string/char literals (blocking guillemet identifiers and Unicode-identifier
// quote spoofing fail-closed), bang-suffixed interpolated/macro forms and raw
// strings (s!"...", r"...", r#"..."#), imports, syntax/notation/macro/
// elaboration hooks (including include_str, run_tac, run_cmd), all '#' commands
// except whitespace-delimited `#print`, and forbidden trust-boundary tokens
// outside standard comments and plain string/char literals.
func LintLeanSource(source string) error {
	if strings.TrimSpace(source) == "" {
		return errors.New("lean source is empty")
	}
	if !utf8.ValidString(source) {
		return errors.New("lean source is not valid UTF-8")
	}

	n := len(source)
	i := 0
	for i < n {
		// Line comment: -- ... \n
		if i+1 < n && source[i] == '-' && source[i+1] == '-' {
			i += 2
			for i < n && source[i] != '\n' {
				i++
			}
			continue
		}
		// Nested block / doc comment: /- ... -/, /-- ... -/, /-! ... -/
		// In Lean 4.36, outer /-- and /-! are 3-byte openers (so /--/ does NOT
		// close immediately), whereas inside an open block comment Lean's
		// finishCommentBlock consumes 2 bytes for every nested /-.
		if i+1 < n && source[i] == '/' && source[i+1] == '-' {
			depth := 1
			if i+2 < n && (source[i+2] == '-' || source[i+2] == '!') {
				i += 3
			} else {
				i += 2
			}
			for i < n && depth > 0 {
				if i+1 < n && source[i] == '/' && source[i+1] == '-' {
					depth++
					i += 2
				} else if i+1 < n && source[i] == '-' && source[i+1] == '/' {
					depth--
					i += 2
				} else {
					i++
				}
			}
			if depth != 0 {
				return errors.New("lean source contains unclosed block comment")
			}
			continue
		}
		// Reject any non-ASCII rune outside comments and plain string/char
		// literals fail-closed (blocks guillemet identifiers «...» and primed
		// Unicode identifier spoofing such as α', ℘', α₁', ᾽' uniformly).
		if source[i] >= utf8.RuneSelf {
			return errors.New("lean source contains forbidden non-ASCII code point outside comments/literals")
		}
		// Char literal: 'c', '\x', '\xNN', '\uNNNN' (supports multibyte UTF-8)
		if source[i] == '\'' {
			next, ok := scanLeanCharLiteral(source, i)
			if ok {
				i = next
				continue
			}
		}
		// Plain string literal: "..."
		if source[i] == '"' {
			i++
			closed := false
			for i < n {
				if source[i] == '\\' {
					i += 2
					continue
				}
				if source[i] == '"' {
					i++
					closed = true
					break
				}
				i++
			}
			if !closed {
				return errors.New("lean source contains unclosed string literal")
			}
			continue
		}
		// Hash commands: allowlist only whitespace-delimited `#print` (e.g.
		// `#print axioms ...`), failing closed on bare `#print` at EOF,
		// `#eval`, `#eval42`, `#reduce`, etc.
		if source[i] == '#' {
			if strings.HasPrefix(source[i:], "#print") &&
				i+6 < n && (source[i+6] == ' ' || source[i+6] == '\t' || source[i+6] == '\n' || source[i+6] == '\r') {
				i += 6
				continue
			}
			return errors.New("lean source contains forbidden '#' command")
		}
		// ASCII identifier / keyword token.
		if isLeanIdentStartByte(source[i]) {
			start := i
			i++
			for i < n && isLeanIdentContByte(source[i]) {
				i++
			}
			tok := source[start:i]
			if _, bad := forbiddenLeanTokens[tok]; bad {
				return fmt.Errorf("lean source contains forbidden token %q", tok)
			}
			// Fail closed on bang-suffixed interpolation/macro forms (e.g.
			// s!"...", s! "...", m! "...", panic!) and raw string literals
			// (r"...", r#"..."#).
			if i < n && source[i] == '!' {
				return fmt.Errorf("lean source contains forbidden interpolated/macro form %q", tok+"!")
			}
			if tok == "r" && i < n && (source[i] == '#' || source[i] == '"') {
				return errors.New("lean source contains forbidden raw string literal")
			}
			continue
		}
		i++
	}
	return nil
}

// scanLeanCharLiteral advances past a valid Lean character literal starting at
// source[i] == '\”, returning (nextIndex, true) on match.
func scanLeanCharLiteral(source string, i int) (int, bool) {
	n := len(source)
	if i >= n || source[i] != '\'' {
		return i, false
	}
	j := i + 1
	if j >= n || source[j] == '\'' || source[j] == '\n' {
		return i, false
	}
	if source[j] == '\\' {
		j++
		if j >= n {
			return i, false
		}
		switch source[j] {
		case 'x':
			if j+3 >= n || !isHexDigit(source[j+1]) || !isHexDigit(source[j+2]) || source[j+3] != '\'' {
				return i, false
			}
			return j + 4, true
		case 'u':
			if j+5 >= n || source[j+5] != '\'' {
				return i, false
			}
			for k := 1; k <= 4; k++ {
				if !isHexDigit(source[j+k]) {
					return i, false
				}
			}
			return j + 6, true
		default:
			if j+1 >= n || source[j+1] != '\'' {
				return i, false
			}
			return j + 2, true
		}
	}
	_, size := utf8.DecodeRuneInString(source[j:])
	if j+size >= n || source[j+size] != '\'' {
		return i, false
	}
	return j + size + 1, true
}

func isHexDigit(c byte) bool {
	return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
}

func isLeanIdentStartByte(c byte) bool {
	return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_'
}

func isLeanIdentContByte(c byte) bool {
	return isLeanIdentStartByte(c) || (c >= '0' && c <= '9') || c == '\'' || c == '?'
}
