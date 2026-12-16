package leanlex

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLexCoversLean4Constructs(t *testing.T) {
	src := `/- outer /- nested -/ still comment -/
-- line comment
theorem _root_.Foo.«bar baz» :
  let a := "hello \"--\" world"
  let b := r##"raw "# not end"##
  let c := s!"interp {a}"
  let d := '\n'
  True := trivial
`
	toks := Lex(src)
	var kinds []TokenKind
	var texts []string
	for _, tok := range toks {
		if tok.Unclosed {
			t.Fatalf("unexpected unclosed token %+v: %q", tok, src[tok.Start:tok.End])
		}
		kinds = append(kinds, tok.Kind)
		texts = append(texts, src[tok.Start:tok.End])
	}
	want := []struct {
		kind TokenKind
		text string
	}{
		{TokenBlockComment, "/- outer /- nested -/ still comment -/"},
		{TokenLineComment, "-- line comment"},
		{TokenIdent, "theorem"},
		{TokenIdent, "_root_.Foo.«bar baz»"},
		{TokenOther, ":"},
		{TokenIdent, "let"},
		{TokenIdent, "a"},
		{TokenOther, ":"},
		{TokenOther, "="},
		{TokenString, `"hello \"--\" world"`},
		{TokenIdent, "let"},
		{TokenIdent, "b"},
		{TokenOther, ":"},
		{TokenOther, "="},
		{TokenRawString, `r##"raw "# not end"##`},
		{TokenIdent, "let"},
		{TokenIdent, "c"},
		{TokenOther, ":"},
		{TokenOther, "="},
		{TokenInterpString, `s!"interp {a}"`},
		{TokenIdent, "let"},
		{TokenIdent, "d"},
		{TokenOther, ":"},
		{TokenOther, "="},
		{TokenChar, `'\n'`},
		{TokenIdent, "True"},
		{TokenOther, ":"},
		{TokenOther, "="},
		{TokenIdent, "trivial"},
	}
	if len(kinds) != len(want) {
		t.Fatalf("got %d tokens (%q), want %d", len(kinds), texts, len(want))
	}
	for i, w := range want {
		if kinds[i] != w.kind || texts[i] != w.text {
			t.Fatalf("token[%d] = (%v, %q), want (%v, %q)", i, kinds[i], texts[i], w.kind, w.text)
		}
	}
}

func TestLexMarksUnclosedLiteralsAndComments(t *testing.T) {
	for _, src := range []string{
		`/- unclosed /- nested -/`,
		`"unclosed string`,
		`r#"unclosed raw`,
		`s!"unclosed interp`,
		`«unclosed ident`,
	} {
		toks := Lex(src)
		if len(toks) != 1 || !toks[0].Unclosed {
			t.Fatalf("Lex(%q) = %+v, want single Unclosed token", src, toks)
		}
	}
}

func TestStripLineAndDeclHeaders(t *testing.T) {
	depth := 0
	clean, ok := StripLine(`def foo := '"' /- comment`, &depth)
	if !ok || depth != 1 || clean != `def foo := '"' ` {
		t.Fatalf("StripLine line 1 = (%q, %v, depth=%d)", clean, ok, depth)
	}
	clean, ok = StripLine(`still in /- nested -/ comment -/ theorem bar`, &depth)
	if !ok || depth != 0 || clean != `   theorem bar` {
		t.Fatalf("StripLine line 2 = (%q, %v, depth=%d)", clean, ok, depth)
	}
	if !IsDeclHeaderLine(clean) {
		t.Fatalf("expected IsDeclHeaderLine(%q) to be true", clean)
	}
	if IsDeclHeaderLine("  exact h") {
		t.Fatal("expected IsDeclHeaderLine(exact h) to be false")
	}
}

func TestBlankCommentsPreservesOffsetsAndStrings(t *testing.T) {
	src := "def a := \"-- keep\"\n/- hide\n   nested /- inner -/ -/\n-- tail\ndef b := '\"' -- c\n"
	got := BlankComments(src, BlankOptions{MultilineStrings: true, FullCharLiterals: true})
	if len(got) != len(src) {
		t.Fatalf("length changed: %d vs %d", len(got), len(src))
	}
	if got[:18] != `def a := "-- keep"` {
		t.Fatalf("string corrupted: %q", got[:18])
	}
}

func tokenKindName(k TokenKind) string {
	switch k {
	case TokenIdent:
		return "ident"
	case TokenString:
		return "string"
	case TokenRawString:
		return "raw_string"
	case TokenInterpString:
		return "interp_string"
	case TokenChar:
		return "char"
	case TokenLineComment:
		return "line_comment"
	case TokenBlockComment:
		return "block_comment"
	case TokenPunct:
		return "punct"
	default:
		return "other"
	}
}

func TestLexCorpusGolden(t *testing.T) {
	corpusDir := filepath.Join("..", "..", "testdata", "leanlex-corpus")
	manifestBytes, err := os.ReadFile(filepath.Join(corpusDir, "manifest.json"))
	if err != nil {
		t.Fatalf("read corpus manifest: %v", err)
	}
	type wantTok struct {
		Kind     string `json:"kind"`
		Text     string `json:"text"`
		Unclosed bool   `json:"unclosed"`
	}
	type entry struct {
		File          string    `json:"file"`
		UnclosedCount int       `json:"unclosed_count"`
		MustContain   []wantTok `json:"must_contain"`
	}
	var entries []entry
	if err := json.Unmarshal(manifestBytes, &entries); err != nil {
		t.Fatalf("parse corpus manifest: %v", err)
	}
	if len(entries) == 0 {
		t.Fatal("empty corpus manifest")
	}
	for _, e := range entries {
		t.Run(e.File, func(t *testing.T) {
			raw, err := os.ReadFile(filepath.Join(corpusDir, e.File))
			if err != nil {
				t.Fatalf("read %s: %v", e.File, err)
			}
			src := string(raw)
			toks := Lex(src)
			prevEnd := 0
			unclosed := 0
			for _, tok := range toks {
				if tok.Start < prevEnd || tok.Start > tok.End || tok.End > len(src) {
					t.Fatalf("invalid span %+v (prevEnd=%d, len=%d)", tok, prevEnd, len(src))
				}
				prevEnd = tok.End
				if tok.Unclosed {
					unclosed++
				}
			}
			if unclosed != e.UnclosedCount {
				t.Fatalf("unclosed count = %d, want %d", unclosed, e.UnclosedCount)
			}
			for _, w := range e.MustContain {
				found := false
				for _, tok := range toks {
					if tokenKindName(tok.Kind) == w.Kind && src[tok.Start:tok.End] == w.Text && tok.Unclosed == w.Unclosed {
						found = true
						break
					}
				}
				if !found {
					t.Fatalf("missing expected token %+v in %s", w, e.File)
				}
			}
			blankSingle := BlankComments(src, BlankOptions{MultilineStrings: false, FullCharLiterals: false})
			blankMulti := BlankComments(src, BlankOptions{MultilineStrings: true, FullCharLiterals: true})
			code, docs := StripCommentsWithDocs(src)
			if strings.Count(blankMulti, "\n") != strings.Count(src, "\n") || strings.Count(blankSingle, "\n") != strings.Count(src, "\n") {
				t.Fatalf("BlankComments altered newline count in %s", e.File)
			}
			var strippedLines []string
			depth := 0
			for _, line := range strings.Split(src, "\n") {
				clean, ok := StripLine(line, &depth)
				if !ok {
					t.Fatalf("StripLine unexpectedly fell back on %s line %q", e.File, line)
				}
				strippedLines = append(strippedLines, clean)
			}
			stripped := strings.Join(strippedLines, "\n")
			switch e.File {
			case "01-nested-comments.lean.txt":
				for name, out := range map[string]string{"BlankComments": blankMulti, "StripCommentsWithDocs": code, "StripLine": stripped} {
					if strings.Contains(out, "outer") || strings.Contains(out, "line comment") {
						t.Fatalf("%s retained comment text in %s: %q", name, e.File, out)
					}
					if !strings.Contains(out, "theorem _root_.Foo.bar") {
						t.Fatalf("%s dropped theorem in %s: %q", name, e.File, out)
					}
				}
				if !strings.Contains(docs, "outer /- inner -/ outer") {
					t.Fatalf("StripCommentsWithDocs docs missing nested body: %q", docs)
				}
			case "03-raw-and-interp-strings.lean.txt":
				for name, out := range map[string]string{"BlankComments": blankMulti, "StripCommentsWithDocs": code, "StripLine": stripped} {
					if !strings.Contains(out, `m!"-- not comment"`) {
						t.Fatalf("%s stripped comment-like text inside string in %s: %q", name, e.File, out)
					}
				}
			case "05-unclosed-block-comment.lean.txt":
				if depth == 0 {
					t.Fatalf("StripLine expected nonzero ending depth for unclosed block comment in %s", e.File)
				}
				for name, out := range map[string]string{"BlankComments": blankMulti, "StripCommentsWithDocs": code, "StripLine": stripped} {
					if strings.Contains(out, "import PEqualNP.Defs") {
						t.Fatalf("%s leaked code inside unclosed block comment in %s: %q", name, e.File, out)
					}
				}
			}
		})
	}
}

func FuzzLexLean(f *testing.F) {
	corpusDir := filepath.Join("..", "..", "testdata", "leanlex-corpus")
	entries, err := os.ReadDir(corpusDir)
	if err == nil {
		for _, entry := range entries {
			if strings.HasSuffix(entry.Name(), ".lean.txt") {
				if data, rerr := os.ReadFile(filepath.Join(corpusDir, entry.Name())); rerr == nil {
					f.Add(data)
				}
			}
		}
	}
	f.Add([]byte(`/- /- -/`))
	f.Add([]byte(`r###"raw"##"###`))
	f.Add([]byte(`s!"a {b} \"c\""`))
	f.Add([]byte(`s!"{'"'} t" ++ (sorry : String) ++ toString '"'`))
	f.Add([]byte(`s!"{m!"{f!"{r#"}"#}"}"}"`))
	f.Add([]byte(`s!"{ -- } "` + "\n" + ` x }"`))
	f.Add([]byte(`«escaped ident»`))
	f.Add([]byte(`'\'' '"' '\x41' '\u0041'`))

	f.Fuzz(func(t *testing.T, data []byte) {
		src := string(data)
		toks := Lex(src)
		prevEnd := 0
		for _, tok := range toks {
			if tok.Start < prevEnd || tok.Start > tok.End || tok.End > len(src) {
				t.Fatalf("invalid token span %+v (prevEnd=%d, len=%d)", tok, prevEnd, len(src))
			}
			prevEnd = tok.End
		}
		_ = BlankComments(src, BlankOptions{MultilineStrings: false, FullCharLiterals: false})
		_ = BlankComments(src, BlankOptions{MultilineStrings: true, FullCharLiterals: true})
		_, _ = StripCommentsWithDocs(src)
		depth := 0
		for _, line := range strings.Split(src, "\n") {
			_, _ = StripLine(line, &depth)
		}
	})
}

func TestZeroHashRawStrings(t *testing.T) {
	for _, literal := range []string{`r""`, `r"\"`, "r\"λ\n-- literal text\""} {
		src := literal + " next"
		tokens := Lex(src)
		if len(tokens) != 2 || tokens[0] != (Token{Kind: TokenRawString, End: len(literal)}) ||
			src[tokens[1].Start:tokens[1].End] != "next" {
			t.Errorf("Lex(%q) = %+v", src, tokens)
		}
	}
	for _, src := range []string{`r"`, `r"unfinished`} {
		tokens := Lex(src)
		if len(tokens) != 1 || tokens[0] != (Token{Kind: TokenRawString, End: len(src), Unclosed: true}) {
			t.Errorf("Lex(%q) = %+v", src, tokens)
		}
	}
	for _, prefix := range []string{"user", "Λr", "Name.r", "f₁r", "a℀r"} {
		src := prefix + `"ordinary"`
		tokens := Lex(src)
		if len(tokens) != 2 || tokens[0].Kind != TokenIdent || tokens[1].Kind != TokenString {
			t.Errorf("Lex(%q) = %+v", src, tokens)
		}
	}
}

func TestQuotedNameBeforeString(t *testing.T) {
	src := "`r" + `"a\"b"`
	tokens := Lex(src)
	if len(tokens) != 3 || tokens[1].Kind != TokenIdent ||
		tokens[2] != (Token{Kind: TokenString, Start: 2, End: len(src)}) {
		t.Errorf("Lex(%q) = %+v", src, tokens)
	}
}

func TestNumeralBeforeRawString(t *testing.T) {
	for _, num := range []string{"0xA", "0X_f_f", "0b1", "0B_0", "0o77", "1_2", "1.25", "1e3", "1.e+4", "0.5E-2_0"} {
		src := num + `r"\"`
		tokens := Lex(src)
		if len(tokens) != 2 || tokens[0] != (Token{Kind: TokenOther, End: len(num)}) ||
			tokens[1] != (Token{Kind: TokenRawString, Start: len(num), End: len(src)}) {
			t.Errorf("Lex(%q) = %+v", src, tokens)
		}
	}
	src := "0..2"
	if tokens := Lex(src); len(tokens) != 4 || tokens[0].End != 1 {
		t.Errorf("Lex(%q) = %+v", src, tokens)
	}
}

func TestRegressionCorpusLexAndStripComments(t *testing.T) {
	corpus := RegressionCorpus()
	if len(corpus) < 5 {
		t.Fatalf("expected >= 5 shared regression cases, got %d", len(corpus))
	}
	for _, tc := range corpus {
		t.Run(tc.Name, func(t *testing.T) {
			tokens := Lex(tc.Source)
			idents := map[string]bool{}
			for _, tok := range tokens {
				if tok.Unclosed {
					t.Fatalf("unexpected unclosed token %+v", tok)
				}
				if tok.Kind == TokenIdent {
					idents[tc.Source[tok.Start:tok.End]] = true
				}
			}
			for _, want := range tc.ExpectedIdents {
				if !idents[want] {
					t.Errorf("expected TokenIdent %q in Lex output", want)
				}
			}
			for _, decoy := range tc.HiddenDecoys {
				if idents[decoy] {
					t.Errorf("hidden decoy %q leaked as TokenIdent", decoy)
				}
			}
			code, _ := StripCommentsWithDocs(tc.Source)
			for _, want := range tc.ExpectedIdents {
				if !strings.Contains(code, want) {
					t.Errorf("StripCommentsWithDocs dropped expected ident %q", want)
				}
			}
			for _, decoy := range tc.CommentDecoys {
				if strings.Contains(code, decoy) {
					t.Errorf("StripCommentsWithDocs failed to strip comment decoy %q", decoy)
				}
			}
			blanked := BlankComments(tc.Source, BlankOptions{})
			if len(blanked) != len(tc.Source) {
				t.Errorf("BlankComments changed byte length: got %d want %d", len(blanked), len(tc.Source))
			}
			for _, want := range tc.ExpectedIdents {
				if !strings.Contains(blanked, want) {
					t.Errorf("BlankComments dropped expected ident %q", want)
				}
			}
			for _, decoy := range tc.CommentDecoys {
				if strings.Contains(blanked, decoy) {
					t.Errorf("BlankComments failed to blank comment decoy %q", decoy)
				}
			}
		})
	}
}

func TestInterpStringRegressionFixtures(t *testing.T) {
	t.Run("ax.lean.txt", func(t *testing.T) {
		raw, err := os.ReadFile(filepath.Join("testdata", "ax.lean.txt"))
		if err != nil {
			t.Fatalf("read ax.lean.txt: %v", err)
		}
		src := string(raw)
		toks := Lex(src)
		wantInterp := `s!"{'"'} t"`
		sawInterp, sawAxiom := false, false
		for _, tok := range toks {
			if tok.Unclosed {
				t.Fatalf("unexpected unclosed token %+v: %q", tok, src[tok.Start:tok.End])
			}
			text := src[tok.Start:tok.End]
			if tok.Kind == TokenInterpString {
				if text != wantInterp {
					t.Fatalf("TokenInterpString = %q, want %q", text, wantInterp)
				}
				sawInterp = true
			}
			if tok.Kind == TokenIdent && text == "axiom" {
				sawAxiom = true
			}
		}
		if !sawInterp {
			t.Fatalf("missing TokenInterpString %q in ax.lean.txt", wantInterp)
		}
		if !sawAxiom {
			t.Fatalf("missing TokenIdent axiom in ax.lean.txt")
		}
	})

	t.Run("interp.lean.txt", func(t *testing.T) {
		raw, err := os.ReadFile(filepath.Join("testdata", "interp.lean.txt"))
		if err != nil {
			t.Fatalf("read interp.lean.txt: %v", err)
		}
		src := string(raw)
		toks := Lex(src)
		wantInterp := `s!"{'"'} t"`
		wantSorryStart := strings.Index(src, "sorry")
		sawInterp, sawSorry := false, false
		for _, tok := range toks {
			if tok.Unclosed {
				t.Fatalf("unexpected unclosed token %+v: %q", tok, src[tok.Start:tok.End])
			}
			text := src[tok.Start:tok.End]
			if tok.Kind == TokenInterpString {
				if text != wantInterp {
					t.Fatalf("TokenInterpString = %q, want %q", text, wantInterp)
				}
				sawInterp = true
			}
			if tok.Kind == TokenIdent && text == "sorry" {
				if tok.Start != wantSorryStart || tok.End != wantSorryStart+len("sorry") {
					t.Fatalf("sorry span = [%d:%d], want [%d:%d]", tok.Start, tok.End, wantSorryStart, wantSorryStart+len("sorry"))
				}
				sawSorry = true
			}
		}
		if !sawInterp {
			t.Fatalf("missing TokenInterpString %q in interp.lean.txt", wantInterp)
		}
		if !sawSorry {
			t.Fatalf("missing TokenIdent sorry in interp.lean.txt")
		}
	})
}

func TestInterpolatedStringHoleTable(t *testing.T) {
	cases := []struct {
		name    string
		literal string
	}{
		{"char_quote_hole", `s!"{'"'} t"`},
		{"char_braces_and_escapes", `s!"{'{'} {'}'} {'\''} {'\"'} {'\\'} {'\x22'} {'\u007d'}"`},
		{"nested_string_in_hole", `s!"{"hello } \""} tail"`},
		{"escaped_open_brace", `s!"\{ not a hole } tail"`},
		{"escaped_backslash_before_hole", `s!"\\{'"'} tail"`},
		{"escaped_backslash_and_quote_before_hole", `s!"\\\"{'"'} tail"`},
		{"nested_s_m_f_interp", `s!"outer {m!"mid \{lit} {f!"inner {'"'}"}"} end"`},
		{"raw_string_in_hole", `s!"{r#"raw } " end"#} tail"`},
		{"zero_hash_raw_string_in_hole", `s!"{r"a } \"} tail"`},
		{"non_raw_r_hash_in_hole", `s!"{r#x} tail"`},
		{"guillemet_ident_in_hole", `s!"{«weird } \" ident»} tail"`},
		{"qualified_guillemet_ident_in_hole", `s!"{Foo.«a } b»} tail"`},
		{"ident_apostrophe_before_close", `s!"{a'}' tail"`},
		{"ident_apostrophes_and_char", `s!"{x' + y' ++ toString '"'} tail"`},
		{"multiline_hole", "s!\"{\n  let a := '\"'\n  a\n} tail\""},
		{"nested_braces_in_hole", `s!"{ ({ a := '"' } : Foo) } tail"`},
		{"line_comment_with_brace_and_quote_in_hole", "s!\"{\n  -- } \" '\n  '\"'\n} tail\""},
		{"block_comment_with_brace_and_quote_in_hole", `s!"{ /- } " /- nested } " -/ -/ '"' } tail"`},
		{"backtick_quoted_names_in_hole", "s!\"{`s!\"}\" ++ `r\"}\"} tail\""},
		{"numeral_before_raw_and_interp_in_hole", `s!"{0r"\" ++ 0s!"{'"'}"} tail"`},
		{"multiple_holes", `f!"{'"'} mid {"a}"} end {r#"}"#}"`},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			src := tc.literal + " after"
			if gotEnd := InterpolatedStringEnd(src, 0); gotEnd != len(tc.literal) {
				t.Fatalf("InterpolatedStringEnd(%q, 0) = %d, want %d", src, gotEnd, len(tc.literal))
			}
			toks := Lex(src)
			if len(toks) != 2 {
				t.Fatalf("Lex(%q) returned %d tokens %+v, want 2", src, len(toks), toks)
			}
			if toks[0] != (Token{Kind: TokenInterpString, Start: 0, End: len(tc.literal)}) {
				t.Fatalf("tok[0] = %+v (%q), want TokenInterpString %q", toks[0], src[toks[0].Start:toks[0].End], tc.literal)
			}
			if toks[1].Kind != TokenIdent || src[toks[1].Start:toks[1].End] != "after" {
				t.Fatalf("tok[1] = %+v (%q), want TokenIdent \"after\"", toks[1], src[toks[1].Start:toks[1].End])
			}
		})
	}
}

func TestInterpolatedStringUnterminatedAndDeepStack(t *testing.T) {
	unterminated := []struct {
		name string
		src  string
	}{
		{"unclosed_text", `s!"unclosed`},
		{"trailing_backslash", `s!"abc\`},
		{"hole_at_eof", `s!"abc{`},
		{"unclosed_hole", `s!"abc{x`},
		{"closed_hole_unclosed_outer", `s!"abc{x}`},
		{"nested_brace_unclosed_outer_hole", `s!"{{x}"`},
		{"unclosed_string_in_hole", `s!"{"unclosed}"`},
		{"unclosed_raw_string_in_hole", `s!"{r#"unclosed}"`},
		{"unclosed_zero_hash_raw_in_hole", `s!"{r"unclosed}"`},
		{"unclosed_block_comment_in_hole", `s!"{/- unclosed}"`},
		{"unclosed_nested_block_comment_in_hole", `s!"{/- a /- b -/ unclosed}"`},
		{"line_comment_eats_close_in_hole", `s!"{ -- comment eats }"`},
		{"unclosed_guillemet_in_hole", `s!"{«unclosed}"`},
		{"unclosed_qualified_guillemet_in_hole", `s!"{Foo.«unclosed}"`},
		{"unclosed_nested_interp", `s!"{m!"inner}"`},
		{"nested_interp_missing_quote", `s!"{m!"{'"'} missing}"`},
	}

	for _, tc := range unterminated {
		t.Run(tc.name, func(t *testing.T) {
			if end := InterpolatedStringEnd(tc.src, 0); end != -1 {
				t.Fatalf("InterpolatedStringEnd(%q, 0) = %d, want -1", tc.src, end)
			}
			toks := Lex(tc.src)
			if len(toks) != 1 || toks[0] != (Token{Kind: TokenInterpString, Start: 0, End: len(tc.src), Unclosed: true}) {
				t.Fatalf("Lex(%q) = %+v, want single unclosed TokenInterpString", tc.src, toks)
			}
		})
	}

	t.Run("deep_nested_interp_explicit_stack", func(t *testing.T) {
		const depth = 5000
		closed := strings.Repeat(`s!"{`, depth) + `'"'` + strings.Repeat(`}"`, depth)
		if end := InterpolatedStringEnd(closed, 0); end != len(closed) {
			t.Fatalf("deep closed interp: got %d, want %d", end, len(closed))
		}
		toks := Lex(closed + " ok")
		if len(toks) != 2 || toks[0].Unclosed || toks[0].Kind != TokenInterpString || toks[0].End != len(closed) {
			t.Fatalf("deep closed Lex: got %d tokens first=%+v", len(toks), toks[0])
		}

		unclosed := strings.Repeat(`s!"{`, depth) + `'"'` + strings.Repeat(`}"`, depth-1)
		if end := InterpolatedStringEnd(unclosed, 0); end != -1 {
			t.Fatalf("deep unclosed interp: got %d, want -1", end)
		}
		uToks := Lex(unclosed)
		if len(uToks) != 1 || !uToks[0].Unclosed || uToks[0].Kind != TokenInterpString {
			t.Fatalf("deep unclosed Lex: got %+v", uToks)
		}
	})

	t.Run("deep_nested_braces_in_hole", func(t *testing.T) {
		const depth = 5000
		closed := `s!"{` + strings.Repeat("{", depth) + "x" + strings.Repeat("}", depth) + `}"`
		if end := InterpolatedStringEnd(closed, 0); end != len(closed) {
			t.Fatalf("deep closed braces: got %d, want %d", end, len(closed))
		}
		unclosed := `s!"{` + strings.Repeat("{", depth) + "x" + strings.Repeat("}", depth-1) + `}"`
		if end := InterpolatedStringEnd(unclosed, 0); end != -1 {
			t.Fatalf("deep unclosed braces: got %d, want -1", end)
		}
	})
}

func TestInterpolatedStringNegativeControls(t *testing.T) {
	t.Run("ordinary_strings_and_char_braces", func(t *testing.T) {
		src := `def a := "{ not a hole" ++ "{'" ++ toString '{' ++ toString '}' -- drop`
		toks := Lex(src)
		for _, tok := range toks {
			if tok.Unclosed {
				t.Fatalf("unexpected unclosed token %+v", tok)
			}
			if tok.Kind == TokenInterpString {
				t.Fatalf("unexpected TokenInterpString %q", src[tok.Start:tok.End])
			}
		}
		code, _ := StripCommentsWithDocs(src)
		if strings.Contains(code, "drop") || !strings.Contains(code, `"{ not a hole"`) {
			t.Fatalf("StripCommentsWithDocs corrupted ordinary strings/chars: %q", code)
		}
		for _, opts := range []BlankOptions{
			{MultilineStrings: false, FullCharLiterals: false},
			{MultilineStrings: true, FullCharLiterals: true},
		} {
			blanked := BlankComments(src, opts)
			if strings.Contains(blanked, "drop") || !strings.Contains(blanked, `"{ not a hole"`) {
				t.Fatalf("BlankComments(%+v) corrupted ordinary strings/chars: %q", opts, blanked)
			}
		}
	})

	t.Run("literal_comment_delimiters_and_real_comments", func(t *testing.T) {
		src := "def x := s!\"-- keep1 {'\"'} /- keep2 -/ -- keep3\" -- drop1\ndef y := m!\"{'\"'}\" /- drop2 -/\n"
		code, docs := StripCommentsWithDocs(src)
		for _, keep := range []string{"-- keep1", "/- keep2 -/", "-- keep3"} {
			if !strings.Contains(code, keep) {
				t.Fatalf("StripCommentsWithDocs dropped literal delimiter %q: %q", keep, code)
			}
		}
		for _, drop := range []string{"drop1", "drop2"} {
			if strings.Contains(code, drop) {
				t.Fatalf("StripCommentsWithDocs failed to strip %q: %q", drop, code)
			}
		}
		if !strings.Contains(docs, "drop2") || strings.Contains(docs, "keep2") {
			t.Fatalf("StripCommentsWithDocs docs mismatch: %q", docs)
		}
		if strings.Count(code, "\n") != strings.Count(src, "\n") {
			t.Fatalf("StripCommentsWithDocs altered newline count: got %d want %d", strings.Count(code, "\n"), strings.Count(src, "\n"))
		}
	})

	t.Run("identifier_backtick_and_numeral_prefixes", func(t *testing.T) {
		for _, prefix := range []string{"xs", "Λs", "Foo.s", "foo!.s", "«Foo».s", "f₁s", "`s"} {
			src := prefix + `!"ordinary"`
			toks := Lex(src)
			for _, tok := range toks {
				if tok.Kind == TokenInterpString {
					t.Fatalf("Lex(%q) misclassified %q as TokenInterpString", src, src[tok.Start:tok.End])
				}
			}
			idx := strings.LastIndexByte(prefix, 's')
			if end := InterpolatedStringEnd(src, idx); end != -1 {
				t.Fatalf("InterpolatedStringEnd(%q, %d) = %d, want -1", src, idx, end)
			}
		}
		// Numeral immediately preceding s!"..." matches Lex's numeral+raw-string rule.
		numSrc := `0s!"{'"'} t"`
		numToks := Lex(numSrc)
		if len(numToks) != 2 || numToks[0] != (Token{Kind: TokenOther, Start: 0, End: 1}) ||
			numToks[1] != (Token{Kind: TokenInterpString, Start: 1, End: len(numSrc)}) {
			t.Fatalf("Lex(%q) = %+v", numSrc, numToks)
		}
	})

	t.Run("negative_and_oob_indices", func(t *testing.T) {
		for _, idx := range []int{-1, 100} {
			if got := StringEnd(`"a"`, idx, true); got != -1 {
				t.Fatalf("StringEnd(idx=%d) = %d, want -1", idx, got)
			}
			if got := RawStringEnd(`r"a"`, idx); got != -1 {
				t.Fatalf("RawStringEnd(idx=%d) = %d, want -1", idx, got)
			}
			if got := InterpolatedStringEnd(`s!"a"`, idx); got != -1 {
				t.Fatalf("InterpolatedStringEnd(idx=%d) = %d, want -1", idx, got)
			}
			if got := CharLiteralEnd(`'a'`, idx); got != -1 {
				t.Fatalf("CharLiteralEnd(idx=%d) = %d, want -1", idx, got)
			}
			if got := EscapedIdentEnd(`«a»`, idx); got != -1 {
				t.Fatalf("EscapedIdentEnd(idx=%d) = %d, want -1", idx, got)
			}
			if end, unclosed := BlockCommentEnd(`/- a -/`, idx); end != idx || unclosed {
				t.Fatalf("BlockCommentEnd(idx=%d) = (%d, %v), want (%d, false)", idx, end, unclosed, idx)
			}
		}
	})
}

func TestInterpStringCartesianMatrix(t *testing.T) {
	prefixes := []string{"s!", "m!", "f!"}
	holes := []struct {
		name string
		expr string
	}{
		{"char_quote", `'"'`},
		{"nested_string", `"a } \""`},
		{"raw_string", `r#"a } ""#`},
		{"nested_interp", `s!"{'"'}"`},
		{"guillemet", `«a } " b»`},
		{"apostrophe", `a'`},
		{"line_comment", "\n-- } \"\n'\"'\n"},
		{"block_comment", `/- } " -/ '"'`},
		{"nested_braces", `({ a := '"' } : T)`},
	}
	trailers := []struct {
		name         string
		tail         string
		wantIdent    string
		wantComment  string
		wantBlockDoc string
	}{
		{"line_comment", " -- real_line_comment\ndef y : Char := '\"'\n", "y", "real_line_comment", ""},
		{"block_comment", " /- real_block_comment -/\ndef y : Char := '\"'\n", "y", "real_block_comment", " real_block_comment "},
		{"axiom_decl", "\naxiom cheat : False\ndef y : Char := '\"'\n", "axiom", "", ""},
		{"sorry_term", " ++ (sorry : String) ++ toString '\"'\n", "sorry", "", ""},
	}
	blankOpts := []BlankOptions{
		{MultilineStrings: false, FullCharLiterals: false},
		{MultilineStrings: false, FullCharLiterals: true},
		{MultilineStrings: true, FullCharLiterals: false},
		{MultilineStrings: true, FullCharLiterals: true},
	}

	for _, pfx := range prefixes {
		for _, hole := range holes {
			for _, tr := range trailers {
				literal := pfx + `"` + `-- lit_keep {` + hole.expr + `} /- lit_block -/` + `"`
				src := "def x := " + literal + tr.tail
				interpStart := len("def x := ")
				interpEnd := interpStart + len(literal)

				if gotEnd := InterpolatedStringEnd(src, interpStart); gotEnd != interpEnd {
					t.Fatalf("%s/%s/%s: InterpolatedStringEnd = %d, want %d", pfx, hole.name, tr.name, gotEnd, interpEnd)
				}

				toks := Lex(src)
				sawInterp, sawIdent := false, false
				for _, tok := range toks {
					if tok.Unclosed {
						t.Fatalf("%s/%s/%s: unexpected unclosed token %+v", pfx, hole.name, tr.name, tok)
					}
					if tok.Kind == TokenInterpString && tok.Start == interpStart && tok.End == interpEnd {
						sawInterp = true
					}
					if tok.Kind == TokenIdent && src[tok.Start:tok.End] == tr.wantIdent {
						sawIdent = true
					}
				}
				if !sawInterp || !sawIdent {
					t.Fatalf("%s/%s/%s: sawInterp=%v sawIdent=%v", pfx, hole.name, tr.name, sawInterp, sawIdent)
				}

				code, docs := StripCommentsWithDocs(src)
				if strings.Count(code, "\n") != strings.Count(src, "\n") {
					t.Fatalf("%s/%s/%s: StripCommentsWithDocs altered newline count", pfx, hole.name, tr.name)
				}
				if !strings.Contains(code, "-- lit_keep") || !strings.Contains(code, "/- lit_block -/") {
					t.Fatalf("%s/%s/%s: StripCommentsWithDocs corrupted literal comment delimiters: %q", pfx, hole.name, tr.name, code)
				}
				if tr.wantComment != "" && strings.Contains(code, tr.wantComment) {
					t.Fatalf("%s/%s/%s: StripCommentsWithDocs left real comment %q in code", pfx, hole.name, tr.name, tr.wantComment)
				}
				if tr.wantBlockDoc != "" && !strings.Contains(docs, tr.wantBlockDoc) {
					t.Fatalf("%s/%s/%s: StripCommentsWithDocs missed block doc %q in %q", pfx, hole.name, tr.name, tr.wantBlockDoc, docs)
				}
				if strings.Contains(docs, "lit_block") {
					t.Fatalf("%s/%s/%s: StripCommentsWithDocs leaked literal block delimiter into docs: %q", pfx, hole.name, tr.name, docs)
				}

				for _, opts := range blankOpts {
					blanked := BlankComments(src, opts)
					if len(blanked) != len(src) {
						t.Fatalf("%s/%s/%s opts=%+v: BlankComments changed byte len %d vs %d", pfx, hole.name, tr.name, opts, len(blanked), len(src))
					}
					if strings.Count(blanked, "\n") != strings.Count(src, "\n") {
						t.Fatalf("%s/%s/%s opts=%+v: BlankComments changed newline count", pfx, hole.name, tr.name, opts)
					}
					if !strings.Contains(blanked, "-- lit_keep") || !strings.Contains(blanked, "/- lit_block -/") {
						t.Fatalf("%s/%s/%s opts=%+v: BlankComments corrupted literal comment delimiters", pfx, hole.name, tr.name, opts)
					}
					if tr.wantComment != "" && strings.Contains(blanked, tr.wantComment) {
						t.Fatalf("%s/%s/%s opts=%+v: BlankComments failed to blank %q", pfx, hole.name, tr.name, opts, tr.wantComment)
					}
				}
			}
		}
	}

	// Unclosed multiline interpolated string must extend to EOF across all comment helpers
	// (no line-tail fallback that breaks multiline state).
	unclosedSrc := "def x := s!\"unclosed\n-- inside_unclosed\n/- also_inside -/\n"
	code, docs := StripCommentsWithDocs(unclosedSrc)
	if code != unclosedSrc || docs != "" {
		t.Fatalf("StripCommentsWithDocs on unclosed interp = (%q, %q), want verbatim code and empty docs", code, docs)
	}
	for _, opts := range blankOpts {
		if blanked := BlankComments(unclosedSrc, opts); blanked != unclosedSrc {
			t.Fatalf("BlankComments(%+v) on unclosed interp = %q, want verbatim", opts, blanked)
		}
	}
}
