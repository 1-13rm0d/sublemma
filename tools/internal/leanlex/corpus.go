package leanlex

// RegressionCase defines one canonical Lean 4 syntax/layout fixture shared across
// static Lean analyzers.
type RegressionCase struct {
	Name               string
	Source             string
	ExpectedDecls      []string            // expected qualified declaration names in the module
	ExpectedIdents     []string            // identifier tokens that must survive comment/string stripping
	CommentDecoys      []string            // decoy tokens inside comments that StripCommentsWithDocs/BlankComments must strip
	HiddenDecoys       []string            // decoy tokens inside comments/raw/interpolated strings that Lex must not emit as TokenIdent
	ExpectedDeps       map[string][]string // positive dependency edges (decl -> required deps)
	ForbiddenDeps      map[string][]string // real declared symbols that must NOT appear in decl's dependencies
	WantStatementMatch bool                // expected statement match
	WantTheorem        string              // expected theorem name, when present
}

// RegressionCorpus returns canonical Lean 4 grammar and layout regression fixtures
// covering indented namespace/section/mutual blocks, anonymous/implicit instances,
// let/have/fun binder shadowing, chained multiline `... in` directives, and
// raw/interpolated strings with nested comments.
func RegressionCorpus() []RegressionCase {
	return []RegressionCase{
		{
			Name: "indented_namespace_section_mutual",
			Source: `def baseVal : Nat := 1

namespace Outer
  section InnerSec
    def helper : Nat := baseVal
  end InnerSec

  mutual
    def evenN (n : Nat) : Bool :=
      match n with
      | 0 => true
      | k + 1 => oddN k
    def oddN (n : Nat) : Bool :=
      match n with
      | 0 => false
      | k + 1 => evenN k
  end
end Outer
`,
			ExpectedDecls:      []string{"baseVal", "Outer.helper", "Outer.evenN", "Outer.oddN"},
			ExpectedIdents:     []string{"baseVal", "helper", "evenN", "oddN"},
			ExpectedDeps:       map[string][]string{"Outer.helper": {"baseVal"}, "Outer.evenN": {"Outer.oddN"}, "Outer.oddN": {"Outer.evenN"}},
			WantStatementMatch: true,
		},
		{
			Name: "anonymous_and_implicit_instances",
			Source: `class MyClass (α : Type) where
  tag : α → Nat

def defaultTag : Nat := 7

instance : MyClass Nat where
  tag _ := defaultTag

instance [MyClass α] : MyClass (List α) where
  tag _ := defaultTag

def useNamed [inst : MyClass α] (x : α) : Nat :=
  MyClass.tag x
`,
			ExpectedDecls:  []string{"MyClass", "defaultTag", "useNamed"},
			ExpectedIdents: []string{"MyClass", "defaultTag", "useNamed"},
			ExpectedDeps:   map[string][]string{"useNamed": {"MyClass"}},
		},
		{
			Name: "local_binder_shadowing",
			Source: `def outerVal : Nat := 42
def shadowName : Nat := 99

def checkShadow (n : Nat) : Nat :=
  let shadowName := outerVal
  have localH : Nat := shadowName
  let fn := fun shadowName => shadowName + localH
  fn n
`,
			ExpectedDecls:  []string{"outerVal", "shadowName", "checkShadow"},
			ExpectedIdents: []string{"outerVal", "shadowName", "checkShadow"},
			ExpectedDeps:   map[string][]string{"checkShadow": {"outerVal"}},
			ForbiddenDeps:  map[string][]string{"checkShadow": {"shadowName"}},
		},
		{
			Name: "chained_multiline_scoped_directives",
			Source: `namespace HelperNS
  def helperFn : Nat := 3
end HelperNS

open HelperNS in
set_option maxHeartbeats
  200000 in
theorem chainedThm : helperFn = 3 := rfl
`,
			ExpectedDecls:  []string{"HelperNS.helperFn", "chainedThm"},
			ExpectedIdents: []string{"helperFn", "chainedThm"},
			ExpectedDeps:   map[string][]string{"chainedThm": {"HelperNS.helperFn"}},
			WantTheorem:    "chainedThm",
		},
		{
			Name: "raw_and_interpolated_strings_and_nested_comments",
			Source: `def decoyDecl : Nat := 0
def realHelper : Nat := 5

/- outer comment /- nested decoyInNestedComment decoyDecl -/ still comment -/
-- line comment decoyInLineComment decoyDecl match x with
def realTarget : String :=
  let raw := r#"decoyInRawString decoyDecl match x with ∀ c, HasCircuitSize c"#
  let interp := s!"value={realHelper} decoyDecl literalDecoy"
  raw ++ interp ++ toString realHelper

theorem rawDecoyThm :
    r#"∀ c, HasCircuitSize c"# = r#"∀ c, HasCircuitSize c"# := rfl
`,
			ExpectedDecls:  []string{"decoyDecl", "realHelper", "realTarget", "rawDecoyThm"},
			ExpectedIdents: []string{"decoyDecl", "realHelper", "realTarget", "rawDecoyThm"},
			CommentDecoys:  []string{"decoyInNestedComment", "decoyInLineComment"},
			HiddenDecoys:   []string{"decoyInNestedComment", "decoyInLineComment", "decoyInRawString", "literalDecoy", "HasCircuitSize"},
			ExpectedDeps:   map[string][]string{"realTarget": {"realHelper"}},
			ForbiddenDeps:  map[string][]string{"realTarget": {"decoyDecl"}},
			WantTheorem:    "rawDecoyThm",
		},
	}
}
