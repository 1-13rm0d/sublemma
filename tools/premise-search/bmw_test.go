package main

import (
	"fmt"
	"io"
	"math"
	"math/rand"
	"path/filepath"
	"reflect"
	"strings"
	"sync"
	"testing"
)

func shadow(t *testing.T, idx *Index, q SearchQuery) []SearchHit {
	t.Helper()
	q.ScanMode = "linear"
	want, err := idx.Search(q)
	if err != nil {
		t.Fatal(err)
	}
	q.ScanMode = "bmw"
	got, err := idx.Search(q)
	if err != nil || !reflect.DeepEqual(got, want) {
		t.Fatalf("width %d query %+v: got %+v err %v, want %+v", idx.BlockWidth, q, got, err, want)
	}
	return got
}

var widths = []uint32{1, 2, 4, 7, 32, 64}

func TestBMWBoundaries(t *testing.T) {
	for _, w := range widths {
		entries := make([]CatalogEntry, w+2)
		for i := range entries {
			entries[i] = sampleEntry("filler", originMathlib4, defaultToolchain, "", nil)
		}
		for i, name := range []string{"zeta", "beta", "alfa"} {
			entries[int(w)-1+i] = sampleEntry(name, originMathlib4, defaultToolchain, "needle", []string{"Hidden"})
		}
		idx := BuildIndex(entries, nil, BuildOptions{})
		idx.buildBlocks(w)
		q := SearchQuery{Toolchain: defaultToolchain, Query: "NEEDLE", TopK: 1}
		for _, v := range []float64{.49e-6, .5e-6, 1} {
			q.BM25Weight = v
			h := shadow(t, idx, q)
			if len(h) != 1 || h[0].docID != w+1 || h[0].Score != math.Round(v*1e6)/1e6 {
				t.Fatalf("rounding or late tie: %+v", h)
			}
		}
		q.Query, q.BM25Weight = "Hidden", 0
		if h := shadow(t, idx, q); len(h) != 1 || h[0].BM25Score != 0 || h[0].JaccardScore <= 0 {
			t.Fatalf("constant only: %+v", h)
		}
		for _, query := range []string{"", "unmatched"} {
			q.Query = query
			shadow(t, idx, q)
		}
	}
}

func TestBMWEligibility(t *testing.T) {
	const other = "leanprover/lean4:v4.33.1"
	a := sampleEntry("needle", originMathlib4, defaultToolchain, strings.Repeat("needle ", 20), nil)
	a.ProblemID = "self"
	b := sampleEntry("foreign", originSublemmaLemma, other, "needle", nil)
	c := sampleEntry("local", originMathstoreOwn, defaultToolchain, "needle", nil)
	idx := BuildIndex([]CatalogEntry{a, b, c}, []templateEntry{{Name: "shape", Body: "needle"}}, BuildOptions{})
	idx.buildBlocks(1)
	q := SearchQuery{Toolchain: defaultToolchain, Query: "needle", BM25Weight: 1, ExcludeProblemIDs: map[string]bool{"self": true}}
	if h := shadow(t, idx, q); len(h) != 2 || h[0].Score != 1 {
		t.Fatalf("eligible normalization: %+v", h)
	}
	q.AllowCrossToolchainSublemma = true
	q.ExcludeSHA256s = map[string]bool{c.SourceSHA256: true}
	if h := shadow(t, idx, q); len(h) != 2 || !(h[0].CrossToolchain || h[1].CrossToolchain) {
		t.Fatalf("cross toolchain: %+v", h)
	}
}

func TestBMWRandom(t *testing.T) {
	rng := rand.New(rand.NewSource(96))
	origins := []string{originMathlib4, originMathstoreOwn, originSublemmaProof, originSublemmaLemma}
	tc := []string{defaultToolchain, "leanprover/lean4:v4.33.1"}
	words := func() string {
		var s strings.Builder
		for range 1 + rng.Intn(12) {
			fmt.Fprintf(&s, "Word%d ", rng.Intn(48))
		}
		return s.String()
	}
	for _, w := range widths {
		entries := make([]CatalogEntry, 257)
		for i := range entries {
			e := sampleEntry(fmt.Sprintf("item%d", i%37), origins[rng.Intn(4)], tc[rng.Intn(2)], words(), strings.Fields(words()))
			e.ProblemID = fmt.Sprint(i % 7)
			entries[i] = e
		}
		idx := BuildIndex(entries, []templateEntry{{Name: "sample", Body: words()}}, BuildOptions{})
		idx.buildBlocks(w)
		if err := validateIndex(idx); err != nil {
			t.Fatal(err)
		}
		for range 400 {
			q := SearchQuery{Query: words(), Toolchain: tc[rng.Intn(2)], TopK: 1 + rng.Intn(12),
				SublemmaBoost: []float64{.2, 1, 1.25, 4}[rng.Intn(4)],
				BM25Weight:    float64(rng.Intn(4)), JaccardWeight: float64(rng.Intn(4)),
				AllowCrossToolchainSublemma: rng.Intn(2) == 1,
				ExcludeProblemIDs:           map[string]bool{fmt.Sprint(rng.Intn(7)): true},
				ExcludeSHA256s:              map[string]bool{entries[rng.Intn(len(entries))].SourceSHA256: true}}
			shadow(t, idx, q)
			q.TokenBudget = 30
			shadow(t, idx, q)
		}
	}
}

func TestBMWCache(t *testing.T) {
	e := sampleEntry("name", originMathlib4, defaultToolchain, "needle", nil)
	path := filepath.Join(t.TempDir(), "cache.idx")
	for name, damage := range map[string]func(*Index){
		"v1":            func(i *Index) { i.FormatVersion = 1 },
		"width":         func(i *Index) { i.BlockWidth = 0 },
		"mask":          func(i *Index) { i.OriginMask = nil },
		"origin":        func(i *Index) { i.OriginMask[0] = 1 },
		"mass":          func(i *Index) { i.DocMeta[0].Mass++ },
		"block":         func(i *Index) { i.TermBlocks["needle"][0].Block = 99 },
		"end":           func(i *Index) { i.ConstBlocks["needle"][0].End = 99 },
		"order":         func(i *Index) { i.ConstBlocks["needle"][1].Block = 0 },
		"term":          func(i *Index) { i.TermBlocks["needle"][0].MaxBM25 = math.NaN() },
		"constant":      func(i *Index) { i.ConstBlocks["needle"][0].MinMass = math.NaN() },
		"underestimate": func(i *Index) { i.TermMaxBM25["needle"] = 0 },
		"negative":      func(i *Index) { i.ConstMinMass["needle"] = -1 },
		"missing":       func(i *Index) { delete(i.TermBlocks, "needle") },
		"duplicate":     func(i *Index) { i.TermLists["needle"].IDs.Words[0] = 0b010011 },
		"bad TF":        func(i *Index) { i.TermLists["needle"].TF[0] = 0 },
		"truncated":     func(i *Index) { i.ConstLists["needle"].Words = nil },
	} {
		t.Run(name, func(t *testing.T) {
			idx := BuildIndex([]CatalogEntry{e, e, e}, nil, BuildOptions{})
			idx.buildBlocks(1)
			damage(idx)
			if err := SaveIndex(path, idx, nil); err != nil {
				t.Fatal(err)
			}
			if _, err := LoadIndex(path); err == nil {
				t.Fatal("accepted corrupt cache")
			}
		})
	}
}

func TestBMWMode(t *testing.T) {
	idx := BuildIndex([]CatalogEntry{sampleEntry("name", originMathlib4, defaultToolchain, "needle", nil)}, nil, BuildOptions{})
	q := SearchQuery{Toolchain: defaultToolchain, Query: "needle", ScanMode: "bad"}
	if _, err := idx.Search(q); err == nil {
		t.Fatal("invalid mode accepted")
	}
	for _, mode := range []string{"", "bad"} {
		if err := run([]string{"--scan-mode=" + mode}, nil, io.Discard, io.Discard); err == nil || !strings.Contains(err.Error(), "--scan-mode") {
			t.Fatalf("invalid mode: %v", err)
		}
	}
	q.ScanMode = "bmw"
	want := shadow(t, idx, q)
	var wg sync.WaitGroup
	for range 8 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for range 20 {
				if got, err := idx.Search(q); err != nil || !reflect.DeepEqual(got, want) {
					t.Errorf("concurrent search: %+v %v", got, err)
				}
			}
		}()
	}
	wg.Wait()
	idx.TermBlocks = nil
	shadow(t, idx, q)
}

func BenchmarkSearchLinearVsBMW(b *testing.B) {
	rng := rand.New(rand.NewSource(96))
	zipf := rand.NewZipf(rng, 1.2, 1, 9999)
	entries := make([]CatalogEntry, 50000)
	for i := range entries {
		var sig strings.Builder
		for range 10 {
			fmt.Fprintf(&sig, "Term%d ", zipf.Uint64())
		}
		entries[i] = CatalogEntry{DeclName: fmt.Sprintf("decl%d", i), Origin: originMathlib4, LeanToolchain: defaultToolchain, TypeSignature: sig.String()}
	}
	idx := BuildIndex(entries, nil, BuildOptions{})
	for _, mode := range []string{"linear", "bmw"} {
		b.Run(mode, func(b *testing.B) {
			q := SearchQuery{Query: "Term0 Term12 Term125 Term879", Toolchain: defaultToolchain, TopK: 10, ScanMode: mode}
			for b.Loop() {
				if hits, err := idx.Search(q); err != nil || len(hits) != 10 {
					b.Fatalf("hits %d err %v", len(hits), err)
				}
			}
		})
	}
}

func TestBMWPruning(t *testing.T) {
	for _, s := range []float64{math.SmallestNonzeroFloat64, math.NaN()} {
		if !math.IsInf(upperSum(s, 1), 1) {
			t.Fatal("unsafe sum bound")
		}
	}
	if upperSum(0, 1) != 0 || upperSum(1, 2) <= 1 || !math.IsInf(upperSum(1, 1<<40+1), 1) {
		t.Fatal("incorrect sum slack")
	}
	r := ranking{SearchQuery: SearchQuery{TopK: 1, SublemmaBoost: .5, BM25Weight: 1, JaccardWeight: 1}, heap: []scoredDoc{{score: 1}}, maxBM25: 1, mass: 1}
	b := bounds{raw: 1, terms: 1}
	if !r.loses(b, 1, false) || r.loses(b, 2, false) || r.loses(b, 3, false) {
		t.Fatal("incorrect origin bound below unit boost")
	}
	r.SublemmaBoost = 2
	b.raw = .5
	if r.loses(b, 1, false) || !r.loses(b, 2, false) || r.loses(b, 3, false) {
		t.Fatal("incorrect origin bound above unit boost")
	}
	if r.loses(bounds{constants: 1, inter: 1}, 3, false) {
		t.Fatal("pruned on uncertain denominator")
	}
}

func TestBMWPostingSkips(t *testing.T) {
	// One strong match fills the heap. Later weak blocks cannot compete,
	// even though the list maximum keeps the cursor active. Removing those
	// postings after building bounds detects any accidental reads.
	entries := make([]CatalogEntry, 96)
	for i := range entries {
		entries[i] = sampleEntry("filler", originMathlib4, defaultToolchain, "needle", nil)
	}
	entries[0].DeclName = "needle"
	idx := BuildIndex(entries, nil, BuildOptions{})
	q := SearchQuery{Query: "NEEDLE", Toolchain: defaultToolchain, TopK: 1, BM25Weight: 1}
	want := shadow(t, idx, q)
	l := idx.TermLists["needle"]
	l.TF = l.TF[:32:32]
	idx.TermLists["needle"] = l
	if got, err := idx.Search(q); err != nil || !reflect.DeepEqual(got, want) {
		t.Fatalf("unexpected winner %+v %v", got, err)
	}
}
