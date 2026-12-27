package leanlex

import (
	"slices"
	"strings"
	"testing"
)

func TestSplitIdentSegments(t *testing.T) {
	for name, want := range map[string][]string{
		"x":                        {"x"},
		"_root_.Lean.ofReduceBool": {"_root_", "Lean", "ofReduceBool"},
		"«safe.name»":              {"safe.name"},
		"«a.b».c.«d.e».«sorry»":    {"a.b", "c", "d.e", "sorry"},
	} {
		if got := SplitIdentSegments(name); !slices.Equal(got, want) {
			t.Errorf("SplitIdentSegments(%q) = %q, want %q", name, got, want)
		}
	}
}

func checkLint(t *testing.T, src string, opts LintOptions, accept bool) {
	t.Helper()
	for name, err := range map[string]error{
		"LintArtifact": LintArtifact(src, opts),
		"LintTokens":   LintTokens(src, Lex(src), opts),
	} {
		if (err == nil) != accept {
			t.Errorf("%s(%q, %+v) = %v, want accept=%v", name, src, opts, err, accept)
		}
	}
}

func TestLintClean(t *testing.T) {
	for _, s := range []string{
		"theorem one : 1 = 1 := by rfl",
		"-- sorry #eval @[ (\n/- axiom /- admit -/ unsafe ] -/ def x := 3",
		`"sorry \" #print (" r##"admit " #eval ]"## '#' '}'`,
		`s!"sorry \{admit} {1} #print" m!"axiom" f!"native_decide"`,
		`s!"{m!"sorry { /- } sorry -/ "admit" }"} {r#"} sorry"#} {'}'}"`,
		"s!\"{1 -- sorry }\n + 2}\"",
		`s!"{{ x := [()] }} {«safe.}»}"`,
		"«safe.name» «Lean.sorry» N.axiom «import» sorry' admitted @id [1]",
	} {
		checkLint(t, s, LintOptions{}, true)
	}
	mathlib := "import Mathlib.Data.Nat.Basic\ntheorem t : ∀ n : ℕ, n = n := by intro n; rfl"
	checkLint(t, mathlib, LintOptions{}, false)
	checkLint(t, mathlib, LintOptions{AllowImports: true}, true)
}

func TestLintAlwaysRejected(t *testing.T) {
	for _, s := range []string{
		"sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler",
		"Lean.ofReduceBool", "Lean.ofReduceNat", "_root_.sorryAx", "_root_.ofReduceNat", "Lean.trustCompiler", "A.sorry.B",
		"«sorry»", "Lean.«ofReduceBool»", "Lean.«ofReduceNat»", "_root_.«sorryAx»", "«a.b».«admit».x",
		`s!"{sorry}"`, `m!"{Lean.ofReduceBool}"`, `f!"{1} {«admit»}"`,
		`s!"{m!"{sorry}"}"`, `s!"{m!"{_root_.sorryAx}"}"`,
		`s!"{{ field := Lean.«ofReduceBool» }}"`, `s!"{r#"}"# /- } -/ sorry}"`,
		"(", "]", "{", "([)]", "{[}", `s!"{(} {)}"`, `s!"{[1)}"`,
		"/- unclosed", "«oops", `"oops`, `r#"oops"`, `s!"{1"`, `s!"{/-}"`, "-- \xff",
	} {
		for _, o := range []LintOptions{{}, {PrimitivesOnly: true}, {AllowImports: true, AllowDataDecls: true, AllowContextCommands: true}} {
			checkLint(t, s, o, false)
		}
	}
}

func TestLintCommands(t *testing.T) {
	commands := strings.Fields(`axiom opaque constant constants partial unsafe meta noncomputable
		prelude initialize builtin_initialize notation infix infixl infixr prefix postfix
		macro macro_rules syntax declare_syntax_cat elab elab_rules run_cmd run_tac export
		attribute register_simp_attr register_option set_option local scoped # #eval #print #check #reduce`)
	for _, s := range append(commands, "@[simp]", "@ /* c */ [simp]", "@ /- c -/ [simp]", "@ -- c\n[simp]", `s!"{#eval 1}"`, `m!"{@[simp]}"`) {
		checkLint(t, s, LintOptions{}, false)
		checkLint(t, s, LintOptions{AllowImports: true, AllowDataDecls: true, AllowContextCommands: true}, false)
		checkLint(t, s, LintOptions{PrimitivesOnly: true}, true)
	}
}

func TestLintOptions(t *testing.T) {
	for mask := 0; mask < 16; mask++ {
		o := LintOptions{AllowImports: mask&1 != 0, AllowDataDecls: mask&2 != 0, AllowContextCommands: mask&4 != 0, PrimitivesOnly: mask&8 != 0}
		checkLint(t, "import Mathlib", o, o.PrimitivesOnly || o.AllowImports)
		for _, w := range strings.Fields("structure class inductive coinductive instance deriving mutual abbrev") {
			checkLint(t, w, o, o.PrimitivesOnly || o.AllowDataDecls)
		}
		for _, w := range strings.Fields("variable variables open universe universes example") {
			checkLint(t, w, o, o.PrimitivesOnly || o.AllowContextCommands)
		}
		checkLint(t, "-- ≤", o, true)
		o.RequireASCII = true
		checkLint(t, "-- ≤", o, false)
		checkLint(t, `"λ"`, o, false)
		checkLint(t, "-- \x7f", o, true)
	}
}

func TestLintDeepInterpolation(t *testing.T) {
	const depth = 5000
	open, close := strings.Repeat(`s!"{`, depth), strings.Repeat(`}"`, depth)
	checkLint(t, open+"1"+close, LintOptions{}, true)
	checkLint(t, open+"sorry"+close, LintOptions{}, false)
}

func TestLintTokensInvalidSpans(t *testing.T) {
	for name, tok := range map[string]Token{
		"negative_start": {Kind: TokenIdent, Start: -1, End: 1},
		"end_lt_start":   {Kind: TokenIdent, Start: 3, End: 2},
		"end_gt_len":     {Kind: TokenIdent, Start: 0, End: 99},
	} {
		if err := LintTokens("def x := 1", []Token{tok}, LintOptions{}); err == nil {
			t.Errorf("LintTokens(%s) = nil, want error", name)
		}
	}
}
