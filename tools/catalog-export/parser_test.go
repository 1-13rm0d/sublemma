package main

import (
	"os"
	"strings"
	"testing"
)

func TestProofHeaders(t *testing.T) {
	for _, tc := range []struct {
		file string
		line int
		want string
	}{
		{"2406-04045/Challenge", 22, ""},
		{"2006-09580/Solution", 72, ": List ℕ → ℕ → List (List ℕ)"},
		{"2006-09580/Solution", 81, ": List ℕ → List (List ℕ)"},
		{"1810-05317/Solution", 483, ": ℕ → ℕ"},
	} {
		raw, err := os.ReadFile("../../proofs/arxiv-" + tc.file + ".lean")
		if err != nil {
			t.Fatal(err)
		}
		if tc.want == "" {
			// The complete proposition occupies exactly these twelve lines.
			lines := strings.Split(string(raw), "\n")
			tc.want = strings.TrimSuffix(strings.TrimPrefix(strings.Join(strings.Fields(strings.Join(lines[21:33], " ")), " "), "theorem main "), " := by sorry")
		}
		found := false
		for _, e := range ParseLeanSource(string(raw), ParseMeta{}) {
			if e.StartLine == tc.line {
				found = true
				if e.TypeSignature != tc.want {
					t.Errorf("%s:%d got %q want %q", tc.file, tc.line, e.TypeSignature, tc.want)
				}
			}
		}
		if !found {
			t.Errorf("missing %s:%d", tc.file, tc.line)
		}
	}
}

func TestTermHeaders(t *testing.T) {
	for _, sig := range []string{
		": let x := let y := 1; y; have h : x = x := rfl; x = x",
		": ∀ x, |x| = |x|", ": {x : Nat | x > 1}", ": match x with | true => True | false => False",
		": (fun x => let y := x; y) 1 = 1", `: "a  b" = «a  b»`,
	} {
		e := ParseLeanSource("theorem test "+sig+" := by sorry", ParseMeta{})[0]
		if e.TypeSignature != sig {
			t.Errorf("got %q want %q", e.TypeSignature, sig)
		}
	}
	for _, kw := range strings.Fields("def abbrev lemma theorem instance") {
		e := ParseLeanSource(kw+" f : Nat → Nat\n  | 0 => 1", ParseMeta{})[0]
		if e.TypeSignature != ": Nat → Nat" {
			t.Error(e)
		}
	}
}

func TestScopeAndBoundaries(t *testing.T) {
	src := `namespace FooBar
  section S
    mutual
      def a := b
      def b := a
    end
    instance (priority := high) myInst : T := t
  end S
  @[simp] instance inst : T := t
end Bar
def inside := 1
end FooBar
def outside := 2`
	got := ParseLeanSource(src, ParseMeta{})
	want := strings.Fields("FooBar.a FooBar.b FooBar.myInst FooBar.inst FooBar.inside outside")
	if len(got) != len(want) {
		t.Fatal(got)
	}
	for i, e := range got {
		if e.DeclName != want[i] {
			t.Error(e)
		}
	}
	for _, cmd := range strings.Fields("example variable universe open set_option attribute macro syntax elab notation infix infixl infixr prefix postfix declare_syntax_cat initialize run_cmd #check #eval #print") {
		e := ParseLeanSource("namespace A\n  def ok := 1\n  "+cmd+" Hidden sorry", ParseMeta{})[0]
		if e.EndLine != 2 || e.LineCount != 1 || e.HasSorry || containsStr(e.ConstantsUsed, "Hidden") {
			t.Errorf("%s: %+v", cmd, e)
		}
	}
}

func TestBindersAndComments(t *testing.T) {
	e := ParseLeanSource("lemma _root_.A.test (x : T) {y : T} [inst : C] ⦃z : T⦄ : (f x) = x := _root_.A.test x", ParseMeta{})[0]
	if strings.Join(e.ConstantsUsed, ",") != "C,T,f" {
		t.Error(e)
	}
	for comment, want := range map[string]string{"/--/": "", "/---/": "", "/-- outer /- inner -/ text -/": "outer /- inner -/ text"} {
		got := ParseLeanSource(comment+"\ndef foo := 1", ParseMeta{})
		if len(got) != 1 || got[0].Docstring != want {
			t.Errorf("%q: %+v", comment, got)
		}
	}
	if got := ParseLeanSource("/-- unfinished\ndef foo := 1", ParseMeta{}); len(got) != 0 {
		t.Error(got)
	}
}

func TestIncompleteDeclarationBeforeCommand(t *testing.T) {
	for _, tc := range []struct {
		src, kind, visibility string
	}{
		{"theorem\ndef foo := 1", "theorem", "public"},
		{"theorem\nprivate def foo := 1", "theorem", "private"},
		{"instance (priority := high)\nend", "instance", ""},
		{"theorem\nnamespace Foo", "theorem", ""},
		{"theorem\nopen Foo", "theorem", ""},
	} {
		t.Run(tc.src, func(t *testing.T) {
			got := ParseLeanSource(tc.src, ParseMeta{})
			want := 1
			if tc.visibility != "" {
				want++
			}
			if len(got) != want {
				t.Fatalf("got %d entries, want %d: %+v", len(got), want, got)
			}
			first := got[0]
			if first.DeclName != "<anonymous_"+tc.kind+"@L1>" || first.StartLine != 1 || first.EndLine != 1 ||
				first.TypeSignature != "" || len(first.ConstantsUsed) != 0 {
				t.Errorf("unexpected incomplete declaration: %+v", first)
			}
			if want == 2 {
				next := got[1]
				if next.DeclKind != "def" || next.DeclName != "foo" || next.Visibility != tc.visibility || next.StartLine != 2 {
					t.Errorf("unexpected following declaration: %+v", next)
				}
			}
		})
	}
}

func TestDeclarationNameKeywords(t *testing.T) {
	for _, tc := range []struct{ src, name, signature string }{
		{"instance where\n  foo := 1", "<anonymous_instance@L1>", ""},
		{"theorem\nwhere", "<anonymous_theorem@L1>", ""},
		{"instance (priority := high) where\n  foo := 1", "<anonymous_instance@L1>", ""},
		{"def wherever : Nat := 1", "wherever", ": Nat"},
		{"def simp : Nat := 1", "simp", ": Nat"},
	} {
		got := ParseLeanSource(tc.src, ParseMeta{})
		if len(got) != 1 || got[0].DeclName != tc.name || got[0].TypeSignature != tc.signature {
			t.Errorf("%q: want name %q and signature %q, got %+v", tc.src, tc.name, tc.signature, got)
		}
	}
	for _, word := range strings.Fields("by with let have show from fun match if then else do return for in unless try catch finally deriving extends nomatch forall exists") {
		got := ParseLeanSource("theorem "+word, ParseMeta{})
		if len(got) != 1 || got[0].DeclName != "<anonymous_theorem@L1>" {
			t.Errorf("accepted %q as a declaration name: %+v", word, got)
		}
	}
}
