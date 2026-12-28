package main

import (
	"bytes"
	"encoding/gob"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

func sampleEntry(name, origin, tc, sig string, consts []string) CatalogEntry {
	return CatalogEntry{
		SchemaVersion:  1,
		DeclName:       name,
		DeclKind:       "lemma",
		Visibility:     "public",
		Module:         "Demo." + name,
		Origin:         origin,
		TypeSignature:  sig,
		ConstantsUsed:  consts,
		Imports:        []string{"Mathlib"},
		LineCount:      5,
		StartLine:      1,
		EndLine:        5,
		LeanToolchain:  tc,
		Axioms:         []string{"propext"},
		AxiomsVerified: true,
		HasSorry:       false,
		SourcePath:     "demo/" + name + ".lean",
		SourceSHA256:   "sha-" + name,
	}
}

func TestToolchainIsolationAndHygieneFilters(t *testing.T) {
	eSorry := sampleEntry("has_sorry_lemma", originSublemmaLemma, "leanprover/lean4:v4.35.0-rc2", "Nat.Prime p -> p > 1", []string{"Nat.Prime"})
	eSorry.HasSorry = true

	ePrivate := sampleEntry("private_helper", originSublemmaLemma, "leanprover/lean4:v4.35.0-rc2", "Nat.Prime p -> p > 1", []string{"Nat.Prime"})
	ePrivate.Visibility = "private"

	eSolution := sampleEntry("Demo.solution", originMathstoreOwn, "leanprover/lean4:v4.33.1", "Nat.Prime p -> p > 1", []string{"Nat.Prime"})
	eMain := sampleEntry("main", originMathstoreOwn, "leanprover/lean4:v4.33.1", "Nat.Prime p -> p > 1", []string{"Nat.Prime"})

	eMathlib435 := sampleEntry("Nat.prime_v435_only", originMathlib4, "leanprover/lean4:v4.35.0-rc2", "Nat.Prime p -> p ^ e ∣ n * (n + 1)", []string{"Nat.Prime", "Nat.Coprime"})
	eMathlib433 := sampleEntry("Nat.prime_v433_ok", originMathlib4, "leanprover/lean4:v4.33.1", "Nat.Prime p -> p ^ e ∣ n * (n + 1)", []string{"Nat.Prime", "Nat.Coprime"})
	eSublemma435 := sampleEntry("Sublemma.NumberTheory.pow_dvd_split", originSublemmaLemma, "leanprover/lean4:v4.35.0-rc2", "Nat.Prime p -> p ^ e ∣ n * (n + 1)", []string{"Nat.Prime", "Nat.Coprime"})

	idx := BuildIndex(
		[]CatalogEntry{eSorry, ePrivate, eSolution, eMain, eMathlib435, eMathlib433, eSublemma435},
		nil,
		BuildOptions{ExcludeNames: DefaultExcludeNames()},
	)

	// Query targeting v4.33.1 MUST NOT leak v4.35.0-rc2 Mathlib decls, while
	// surfacing sublemma_lemma with cross_toolchain: true.
	hits, err := idx.Search(SearchQuery{
		Query:                       "Nat.Prime p -> p ^ e ∣ n * (n + 1)",
		Toolchain:                   "v4.33.1",
		TopK:                        10,
		AllowCrossToolchainSublemma: true,
	})
	if err != nil {
		t.Fatalf("Search failed: %v", err)
	}
	seen := map[string]SearchHit{}
	for _, h := range hits {
		seen[h.DeclName] = h
	}
	for _, forbidden := range []string{"has_sorry_lemma", "private_helper", "Demo.solution", "main", "Nat.prime_v435_only"} {
		if _, ok := seen[forbidden]; ok {
			t.Errorf("forbidden/cross-toolchain entry %q leaked into v4.33.1 results", forbidden)
		}
	}
	if _, ok := seen["Nat.prime_v433_ok"]; !ok {
		t.Errorf("expected v4.33.1 Mathlib entry in results, got %+v", hits)
	}
	subHit, ok := seen["Sublemma.NumberTheory.pow_dvd_split"]
	if !ok || !subHit.CrossToolchain || subHit.LeanToolchain != "leanprover/lean4:v4.35.0-rc2" {
		t.Errorf("expected cross-toolchain sublemma_lemma tag, got %+v", subHit)
	}
	// Boosted sublemma_lemma must outrank identical-score mathlib4 entry.
	if hits[0].DeclName != "Sublemma.NumberTheory.pow_dvd_split" {
		t.Errorf("expected boosted sublemma_lemma ranked #1, got %q", hits[0].DeclName)
	}

	// Disabling cross-toolchain sublemma excludes v4.35 sublemma_lemma for v4.33.1 queries.
	strictHits, err := idx.Search(SearchQuery{
		Query:                       "Nat.Prime p -> p ^ e ∣ n * (n + 1)",
		Toolchain:                   "v4.33.1",
		TopK:                        10,
		AllowCrossToolchainSublemma: false,
	})
	if err != nil {
		t.Fatalf("strict Search failed: %v", err)
	}
	for _, h := range strictHits {
		if h.DeclName == "Sublemma.NumberTheory.pow_dvd_split" {
			t.Errorf("unexpected cross-toolchain sublemma_lemma when AllowCrossToolchainSublemma=false")
		}
	}
}

func TestSelfExclusionAndDeterministicTieBreaking(t *testing.T) {
	a := sampleEntry("alpha_lemma", originMathlib4, "leanprover/lean4:v4.33.1", "Nat.Coprime a b", []string{"Nat.Coprime"})
	a.Module = "M.AA"
	a.ProblemID = "erdos:100"
	a.SourceSHA256 = "sha-a"

	b := sampleEntry("beta_lemma", originMathlib4, "leanprover/lean4:v4.33.1", "Nat.Coprime a b", []string{"Nat.Coprime"})
	b.Module = "M.BB"
	b.ProblemID = "erdos:200"
	b.SourceSHA256 = "sha-b"

	c := sampleEntry("alpha_lemma", originMathlib4, "leanprover/lean4:v4.33.1", "Nat.Coprime a b", []string{"Nat.Coprime"})
	c.Module = "M.AB"
	c.ProblemID = "erdos:300"
	c.SourceSHA256 = "sha-c"

	idx := BuildIndex([]CatalogEntry{b, c, a}, nil, BuildOptions{ExcludeNames: DefaultExcludeNames()})

	// Deterministic tie-breaking: alpha_lemma/M.AA before alpha_lemma/M.AB before beta_lemma/M.BB.
	hits, err := idx.Search(SearchQuery{
		Query:     "Nat.Coprime",
		Toolchain: "v4.33.1",
		TopK:      10,
	})
	if err != nil {
		t.Fatalf("Search: %v", err)
	}
	if len(hits) != 3 || hits[0].Module != "M.AA" || hits[1].Module != "M.AB" || hits[2].DeclName != "beta_lemma" {
		t.Fatalf("unexpected tie-breaking order: %+v", hits)
	}

	// Self-exclusion by problem_id and source_sha256 removes matching docs.
	filtered, err := idx.Search(SearchQuery{
		Query:             "Nat.Coprime",
		Toolchain:         "v4.33.1",
		TopK:              10,
		ExcludeProblemIDs: map[string]bool{"erdos:100": true},
		ExcludeSHA256s:    map[string]bool{"sha-c": true},
	})
	if err != nil {
		t.Fatalf("filtered Search: %v", err)
	}
	if len(filtered) != 1 || filtered[0].DeclName != "beta_lemma" {
		t.Fatalf("expected only beta_lemma after self-exclusion, got %+v", filtered)
	}
}

func TestCLIBatchIndexRoundTripAndTemplates(t *testing.T) {
	dir := t.TempDir()
	catPath := filepath.Join(dir, "catalog.jsonl")
	tmplDir := filepath.Join(dir, "templates")
	if err := os.MkdirAll(tmplDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmplDir, "README.md"), []byte("# Templates Index\nignore me\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(tmplDir, "turan-moment.md"), []byte("# Turan Moment Playbook\nUse double counting over odd divisor sums and Finset.sum.\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	e1 := sampleEntry("Sublemma.NumberTheory.pow_dvd_split", originSublemmaLemma, "leanprover/lean4:v4.35.0-rc2",
		"∀ {p e n : ℕ}, p.Prime → p ^ e ∣ n * (n + 1) → p ^ e ∣ n ∨ p ^ e ∣ n + 1", []string{"Nat.Prime", "Nat.Coprime"})
	e2 := sampleEntry("erdos_divisor_bound", originMathstoreOwn, "leanprover/lean4:v4.33.1",
		"∀ n : ℕ, Finset.sum (Nat.divisors n) id ≤ 2 * n", []string{"Finset.sum", "Nat.divisors"})
	e2.ProblemID = "erdos:825"

	var catBuf bytes.Buffer
	for _, e := range []CatalogEntry{e1, e2} {
		b, _ := json.Marshal(e)
		catBuf.Write(b)
		catBuf.WriteByte('\n')
	}
	if err := os.WriteFile(catPath, catBuf.Bytes(), 0o644); err != nil {
		t.Fatal(err)
	}

	// Build binary index.
	idxPath := filepath.Join(dir, "premise.idx")
	var out, errOut bytes.Buffer
	if err := run([]string{"--catalog", catPath, "--templates-dir", tmplDir, "--build-index", idxPath}, nil, &out, &errOut); err != nil {
		t.Fatalf("build-index failed: %v (stderr=%s)", err, errOut.String())
	}

	// Batch JSONL query against loaded binary index.
	queries := "{\"id\":\"q1\",\"query\":\"Nat.Prime p ^ e dvd\",\"toolchain\":\"v4.35.0-rc2\"}\n" +
		"{\"id\":\"q2\",\"query\":\"turan odd divisor Finset.sum\",\"toolchain\":\"v4.33.1\",\"exclude_problem_ids\":[\"erdos:825\"]}\n"
	out.Reset()
	errOut.Reset()
	if err := run([]string{"--index", idxPath, "--queries", "-", "--format", "jsonl"}, strings.NewReader(queries), &out, &errOut); err != nil {
		t.Fatalf("batch query failed: %v (stderr=%s)", err, errOut.String())
	}
	lines := strings.Split(strings.TrimSpace(out.String()), "\n")
	if len(lines) != 2 {
		t.Fatalf("expected 2 JSONL response lines, got %d:\n%s", len(lines), out.String())
	}
	var r1, r2 queryResponse
	if err := json.Unmarshal([]byte(lines[0]), &r1); err != nil {
		t.Fatalf("unmarshal r1: %v", err)
	}
	if err := json.Unmarshal([]byte(lines[1]), &r2); err != nil {
		t.Fatalf("unmarshal r2: %v", err)
	}
	if r1.ID != "q1" || len(r1.Results) == 0 || r1.Results[0].DeclName != "Sublemma.NumberTheory.pow_dvd_split" {
		t.Fatalf("unexpected r1: %+v", r1)
	}
	// q2 excluded erdos:825, so turan-moment template should be ranked #1 (and README.md must never appear).
	if r2.ID != "q2" || len(r2.Results) == 0 || r2.Results[0].DeclName != "turan-moment" || r2.Results[0].Origin != originTemplate {
		t.Fatalf("unexpected r2: %+v", r2)
	}
	for _, h := range r2.Results {
		if strings.EqualFold(h.DeclName, "README") {
			t.Fatalf("README.md should not be indexed as a template")
		}
	}
}

func TestDecodeCatalogEntryNegativeControls(t *testing.T) {
	badLines := []string{
		`null`,
		`[]`,
		`{"schema_version":2,"decl_name":"a","origin":"mathlib4"}`,
		`{"schema_version":1,"decl_name":"a","origin":"unknown"}`,
		`{"schema_version":1,"decl_name":"a","origin":"mathlib4","extra_field":1}`,
		`{"schema_version":1,"decl_name":"a","decl_name":"b","origin":"mathlib4"}`,
		`{"schema_version":1,"decl_name":"a","origin":"mathlib4","lean_toolchain":"not-a-toolchain"}`,
		`{"schema_version":1,"decl_name":null,"origin":"mathlib4"}`,
		`{"schema_version":1,"decl_name":"a","origin":"mathlib4","constants_used":["Nat.Prime",null]}`,
		string([]byte{0xff, 0xfe}),
	}
	for i, line := range badLines {
		if _, err := decodeCatalogEntry([]byte(line)); err == nil {
			t.Errorf("case %d (%q): expected decode error, got nil", i, line)
		}
	}
}

func TestHardeningNegativeControls(t *testing.T) {
	// 1. Batch query negative controls: null, negative top_k, trailing JSON, null slice element.
	for _, bad := range []string{
		`null`,
		`{"query":"Nat.Prime"}{"extra":1}`,
		`{"query":"Nat.Prime","exclude_problem_ids":["erdos:1",null]}`,
		`{"query":"Nat.Prime","unknown":1}`,
	} {
		if _, err := decodeBatchQuery([]byte(bad)); err == nil {
			t.Errorf("decodeBatchQuery(%q) succeeded, want error", bad)
		}
	}

	// 2. NaN / +Inf weights fail closed in Search and CLI.
	idx := BuildIndex([]CatalogEntry{
		sampleEntry("a", originSublemmaLemma, "", "Nat.Prime p", []string{"Nat.Prime"}),
	}, nil, BuildOptions{ExcludeNames: DefaultExcludeNames()})
	if _, err := idx.Search(SearchQuery{Query: "Nat.Prime", Toolchain: "v4.33.1", SublemmaBoost: math.NaN()}); err == nil {
		t.Error("expected error for NaN SublemmaBoost")
	}
	if _, err := idx.Search(SearchQuery{Query: "Nat.Prime", Toolchain: "v4.33.1", BM25Weight: math.Inf(1)}); err == nil {
		t.Error("expected error for +Inf BM25Weight")
	}
	// Empty lean_toolchain on sublemma_lemma fails closed when AllowCrossToolchainSublemma=false.
	hits, err := idx.Search(SearchQuery{Query: "Nat.Prime", Toolchain: "v4.33.1", AllowCrossToolchainSublemma: false})
	if err != nil || len(hits) != 0 {
		t.Errorf("expected empty lean_toolchain sublemma_lemma excluded when cross-toolchain disabled, got %+v err=%v", hits, err)
	}

	// 3. Corrupted gob index with out-of-range DocID fails closed in LoadIndex.
	dir := t.TempDir()
	badIdxPath := filepath.Join(dir, "bad.idx")
	corrupt := &Index{
		FormatVersion: indexFormatVersion,
		Docs:          []DocRecord{{DeclName: "x", DocLen: 1}},
		AvgDocLen:     1.0,
		TermLists:     map[string]termList{"x": {IDs: &EF{N: 1, U: 1, Words: []uint64{2}}, TF: []uint16{1}}},
		TermIDF:       map[string]float64{"x": 1.0},
	}
	var buf bytes.Buffer
	if err := gob.NewEncoder(&buf).Encode(corrupt); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(badIdxPath, buf.Bytes(), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadIndex(badIdxPath); err == nil {
		t.Error("expected LoadIndex to reject out-of-range DocID")
	}
	// Orphan NaN ConstIDF entry also fails closed.
	corruptIDFPath := filepath.Join(dir, "bad_idf.idx")
	corruptIDF := &Index{
		FormatVersion: indexFormatVersion,
		Docs:          []DocRecord{{DeclName: "x", DocLen: 1}},
		AvgDocLen:     1.0,
		ConstIDF:      map[string]float64{"Orphan": math.NaN()},
	}
	buf.Reset()
	if err := gob.NewEncoder(&buf).Encode(corruptIDF); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(corruptIDFPath, buf.Bytes(), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadIndex(corruptIDFPath); err == nil {
		t.Error("expected LoadIndex to reject orphan NaN ConstIDF")
	}

	// 4. Symlink catalog and symlink templates dir are rejected via O_NOFOLLOW.
	realCat := filepath.Join(dir, "real.jsonl")
	_ = os.WriteFile(realCat, []byte{}, 0o644)
	linkCat := filepath.Join(dir, "link.jsonl")
	if err := os.Symlink(realCat, linkCat); err == nil {
		if err := loadCatalogFile(linkCat, func(CatalogEntry) error { return nil }); err == nil {
			t.Error("expected loadCatalogFile to reject symlink")
		}
	}
	realDir := filepath.Join(dir, "real_tmpl")
	_ = os.MkdirAll(realDir, 0o755)
	linkDir := filepath.Join(dir, "link_tmpl")
	if err := os.Symlink(realDir, linkDir); err == nil {
		if _, err := loadTemplatesDir(linkDir); err == nil {
			t.Error("expected loadTemplatesDir to reject symlink dir")
		}
	}

	// 5. --build-index / --out alias and negative top_k in --queries fail closed.
	var out, errOut bytes.Buffer
	if err := run([]string{"--catalog", realCat, "--build-index", filepath.Join(dir, "x.idx"), "--out", filepath.Join(dir, "x.idx")}, nil, &out, &errOut); err == nil {
		t.Error("expected --out aliasing --build-index to fail")
	}
	qFile := filepath.Join(dir, "queries.jsonl")
	_ = os.WriteFile(qFile, []byte(`{"query":"Nat.Prime"}`+"\n"), 0o644)
	if err := run([]string{"--catalog", realCat, "--build-index", qFile, "--queries", qFile}, nil, &out, &errOut); err == nil {
		t.Error("expected --build-index aliasing --queries to fail")
	}
	if err := run([]string{"--catalog", realCat, "--queries", "-"}, strings.NewReader(`{"query":"Nat.Prime","top_k":-5}`+"\n"), &out, &errOut); err == nil {
		t.Error("expected negative top_k in --queries to fail")
	}
}

func BenchmarkSearch10kDocs(b *testing.B) {
	const numDocs = 10000
	entries := make([]CatalogEntry, numDocs)
	for i := 0; i < numDocs; i++ {
		entries[i] = sampleEntry(
			fmt.Sprintf("Mathlib.Group.lemma_%d", i),
			originMathlib4,
			"leanprover/lean4:v4.33.1",
			fmt.Sprintf("∀ x y : ℕ, Nat.Prime x → x + y = y + x ∧ %d = %d", i, i),
			[]string{"Nat.Prime", fmt.Sprintf("Const.Tag_%d", i%200)},
		)
	}
	idx := BuildIndex(entries, nil, BuildOptions{ExcludeNames: DefaultExcludeNames()})
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		hits, err := idx.Search(SearchQuery{
			Query:     "Nat.Prime Const.Tag_42 lemma_42",
			Toolchain: "v4.33.1",
			TopK:      10,
		})
		if err != nil || len(hits) == 0 {
			b.Fatalf("search failed: hits=%d err=%v", len(hits), err)
		}
	}
}

func TestSearchTopKHeapAndScratchIsolation(t *testing.T) {
	// Insert entries in descending decl_name order (lemma_39 down to lemma_00) so
	// better candidates arrive later and repeatedly evict topHeap[0] via siftDownWorst.
	entries := make([]CatalogEntry, 0, 40)
	for i := 39; i >= 0; i-- {
		sig := "∀ p : Nat, Nat.Prime p → p > 1"
		if i%7 == 0 {
			sig = "∀ p : Nat, Nat.Prime p → Nat.Prime p → p > 1" // higher TF for mixed-score heap swaps
		}
		e := sampleEntry(
			fmt.Sprintf("Math.lemma_%02d", i),
			originMathlib4,
			"leanprover/lean4:v4.33.1",
			sig,
			[]string{"Nat.Prime"},
		)
		e.ProblemID = fmt.Sprintf("prob-%02d", i)
		entries = append(entries, e)
	}
	idx := BuildIndex(entries, nil, BuildOptions{})

	// Query 1 excludes prob-00 and prob-07 (top mixed-score winners); verify topK=5 heap evictions
	// return the exact remaining highest-TF ties in deterministic decl_name order.
	excl := map[string]bool{"prob-00": true, "prob-07": true}
	h1, err := idx.Search(SearchQuery{
		Query:             "Nat.Prime",
		Toolchain:         "v4.33.1",
		TopK:              5,
		ExcludeProblemIDs: excl,
	})
	if err != nil || len(h1) != 5 {
		t.Fatalf("h1=%v err=%v", h1, err)
	}
	for i, want := range []string{"Math.lemma_14", "Math.lemma_21", "Math.lemma_28", "Math.lemma_35", "Math.lemma_01"} {
		if h1[i].DeclName != want || h1[i].Rank != i+1 {
			t.Fatalf("h1[%d]=%+v; want %s rank %d", i, h1[i], want, i+1)
		}
	}

	// Query 2 reuses pooled scratch without exclusions; verify filtered-out docs from Query 1 were cleanly zeroed.
	h2, err := idx.Search(SearchQuery{
		Query:     "Nat.Prime",
		Toolchain: "v4.33.1",
		TopK:      5,
	})
	if err != nil || len(h2) != 5 {
		t.Fatalf("h2=%v err=%v", h2, err)
	}
	for i, want := range []string{"Math.lemma_00", "Math.lemma_07", "Math.lemma_14", "Math.lemma_21", "Math.lemma_28"} {
		if h2[i].DeclName != want || h2[i].Score != h1[0].Score {
			t.Fatalf("h2[%d]=%+v; want %s score %v", i, h2[i], want, h1[0].Score)
		}
	}

	// Discriminating generation-counter wraparound test: poison seen[39] (Math.lemma_00)
	// with generation 1 so omitting clear(sc.seen) on MaxUint32 wraparound drops Math.lemma_00.
	sc := idx.acquireScratch(len(idx.Docs))
	for i := range sc.seen {
		sc.seen[i] = 1
	}
	sc.gen = math.MaxUint32
	idx.releaseScratch(sc)
	h3, err := idx.Search(SearchQuery{Query: "Nat.Prime", Toolchain: "v4.33.1", TopK: 3})
	if err != nil || len(h3) != 3 || h3[0].DeclName != "Math.lemma_00" || h3[1].DeclName != "Math.lemma_07" {
		t.Fatalf("post-wraparound h3=%v err=%v", h3, err)
	}

	// Concurrent searches under -race verify sync.Pool scratch isolation.
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for iter := 0; iter < 10; iter++ {
				got, err := idx.Search(SearchQuery{Query: "Nat.Prime", Toolchain: "v4.33.1", TopK: 5})
				if err != nil || len(got) != 5 || got[0].DeclName != "Math.lemma_00" {
					t.Errorf("concurrent search mismatch: got=%v err=%v", got, err)
				}
			}
		}()
	}
	wg.Wait()
}
