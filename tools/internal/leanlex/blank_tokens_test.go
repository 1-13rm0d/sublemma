package leanlex

import (
	"strings"
	"testing"
)

func TestBlankCommentsFromTokensParityAndGuards(t *testing.T) {
	t.Parallel()

	fixtures := []struct {
		name string
		src  string
	}{
		{"empty", ""},
		{"no_comments_fast_path", "import Mathlib\ntheorem demo : 1 + 1 = 2 := by omega\n"},
		{
			"comments_strings_and_nested_blocks",
			strings.Join([]string{
				"-- line comment with \"quote\" and unicode αβγ",
				"import Mathlib.Data.Nat.Basic",
				"/- outer block /- nested -- still comment -/ end -/",
				"/-- docstring comment",
				"    spanning lines -/",
				`def s1 : String := "-- not a comment"`,
				`def s2 : String := r#"/- not a block -/"#`,
				`def s3 (x : Nat) : String := s!"-- {x}"`,
				`def c1 : Char := '"'`,
				"theorem Demo.solution : True := trivial -- trailing",
				"",
			}, "\n"),
		},
	}

	opts := BlankOptions{MultilineStrings: true, FullCharLiterals: true}
	for _, fx := range fixtures {
		toks := Lex(fx.src)
		got := BlankCommentsFromTokens(fx.src, toks)
		want := BlankComments(fx.src, opts)
		if got != want {
			t.Fatalf("%s: mismatch\ngot:  %q\nwant: %q", fx.name, got, want)
		}
	}

	// Out-of-bounds and overlapping synthetic comment spans must never panic.
	src := "import Mathlib -- hi\n"
	badToks := []Token{
		{Kind: TokenLineComment, Start: -1, End: 5},
		{Kind: TokenLineComment, Start: 15, End: 20},
		{Kind: TokenBlockComment, Start: 10, End: 18}, // overlaps previous End=20
		{Kind: TokenBlockComment, Start: 18, End: 999},
	}
	got := BlankCommentsFromTokens(src, badToks)
	if !strings.HasPrefix(got, "import Mathlib ") || !strings.HasSuffix(got, "\n") {
		t.Fatalf("unexpected guarded output: %q", got)
	}
}

func BenchmarkBlankCommentsFromTokens(b *testing.B) {
	src := strings.Repeat("-- comment line\ntheorem t : 1 + 1 = 2 := by omega\n/- block comment -/\n", 200)
	toks := Lex(src)
	b.Run("relex_BlankComments", func(b *testing.B) {
		b.ReportAllocs()
		opts := BlankOptions{MultilineStrings: true, FullCharLiterals: true}
		for i := 0; i < b.N; i++ {
			_ = BlankComments(src, opts)
		}
	})
	b.Run("reuse_BlankCommentsFromTokens", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_ = BlankCommentsFromTokens(src, toks)
		}
	})
}
