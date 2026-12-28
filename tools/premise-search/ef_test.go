package main

import (
	"bytes"
	"encoding/gob"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// Preserve the old wire shape only in tests for a like-for-like size baseline.
type rawV2 struct {
	BlockWidth                uint32
	DocMeta                   []DocMeta
	OriginMask                []byte
	TermBlocks                map[string][]BlockMaxPostingList
	ConstBlocks               map[string][]ConstBlockMaxList
	TermMaxBM25, ConstMinMass map[string]float64
	FormatVersion             int
	Docs                      []DocRecord
	AvgDocLen                 float64
	Postings                  map[string][]Posting
	TermIDF                   map[string]float64
	ConstPostings             map[string][]uint32
	ConstIDF                  map[string]float64
}

func TestEFIndexSize(t *testing.T) {
	var raw rawV2
	var idx *Index
	if path := os.Getenv("PREMISE_TEST_RAW_INDEX"); path != "" {
		f, err := os.Open(path)
		if err != nil {
			t.Fatal(err)
		}
		defer f.Close()
		if err := gob.NewDecoder(f).Decode(&raw); err != nil {
			t.Fatal(err)
		}
		t.Logf("source v%d docs=%d", raw.FormatVersion, len(raw.Docs))
		idx = &Index{FormatVersion: indexFormatVersion, Docs: raw.Docs, AvgDocLen: raw.AvgDocLen, TermIDF: raw.TermIDF, ConstIDF: raw.ConstIDF, TermLists: make(map[string]termList), ConstLists: make(map[string]*EF)}
		for k, p := range raw.Postings {
			ids := make([]uint32, len(p))
			tf := make([]uint16, len(p))
			for i, v := range p {
				ids[i] = v.DocID
				tf[i] = v.TF
			}
			e, err := encodeEF(ids, uint32(len(idx.Docs)))
			if err != nil {
				t.Fatal(err)
			}
			idx.TermLists[k] = termList{e, tf}
		}
		for k, p := range raw.ConstPostings {
			e, err := encodeEF(p, uint32(len(idx.Docs)))
			if err != nil {
				t.Fatal(err)
			}
			idx.ConstLists[k] = e
		}
		idx.buildBlocks(defaultBlockWidth)
		if err := validateIndex(idx); err != nil {
			t.Fatal(err)
		}
		shadow(t, idx, SearchQuery{Toolchain: defaultToolchain, Query: "Nat.add_comm Nat.succ", TopK: 10, TokenBudget: 100})
	} else {
		entries := make([]CatalogEntry, 4096)
		for i := range entries {
			entries[i] = CatalogEntry{DeclName: "lemmaName", TypeSignature: "Alpha Beta Gamma Delta Epsilon Zeta Eta Theta"}
		}
		idx = BuildIndex(entries, nil, BuildOptions{})
		raw = rawV2{Docs: idx.Docs, AvgDocLen: idx.AvgDocLen, TermIDF: idx.TermIDF, ConstIDF: idx.ConstIDF, Postings: make(map[string][]Posting), ConstPostings: make(map[string][]uint32)}
		for k, l := range idx.TermLists {
			l.IDs.scan(func(i int, x uint32) { raw.Postings[k] = append(raw.Postings[k], Posting{x, l.TF[i]}) })
		}
		for k, l := range idx.ConstLists {
			l.scan(func(_ int, x uint32) { raw.ConstPostings[k] = append(raw.ConstPostings[k], x) })
		}
	}
	raw.FormatVersion = 2
	raw.BlockWidth, raw.DocMeta, raw.OriginMask = idx.BlockWidth, idx.DocMeta, idx.OriginMask
	raw.TermBlocks, raw.ConstBlocks = idx.TermBlocks, idx.ConstBlocks
	raw.TermMaxBM25, raw.ConstMinMass = idx.TermMaxBM25, idx.ConstMinMass
	size := func(v any) int {
		var buf bytes.Buffer
		if err := gob.NewEncoder(&buf).Encode(v); err != nil {
			t.Fatal(err)
		}
		return buf.Len()
	}
	before, after := size(&raw), size(idx)
	var ids, packed int
	measure := func(e *EF) { ids += 4 * e.N; packed += 8*len(e.Words) + 4*cap(e.ranks) }
	for _, l := range idx.TermLists {
		measure(l.IDs)
	}
	for _, l := range idx.ConstLists {
		measure(l)
	}
	t.Logf("gob .idx bytes raw=%d v3=%d saved=%d; ID backing bytes raw=%d EF including ranks=%d", before, after, before-after, ids, packed)
	if after >= before {
		t.Error("expected smaller index")
	}
}

func TestEFLegacy(t *testing.T) {
	for _, v := range []int{1, 2} {
		var buf bytes.Buffer
		if err := gob.NewEncoder(&buf).Encode(rawV2{FormatVersion: v, Postings: map[string][]Posting{"x": {{0, 1}}}}); err != nil {
			t.Fatal(err)
		}
		path := filepath.Join(t.TempDir(), "legacy.idx")
		if err := os.WriteFile(path, buf.Bytes(), 0600); err != nil {
			t.Fatal(err)
		}
		if _, err := LoadIndex(path); err == nil || !strings.Contains(err.Error(), "--build-index") {
			t.Fatalf("v%d: %v", v, err)
		}
	}
}

func TestEFOracle(t *testing.T) {
	r := rand.New(rand.NewSource(104))
	queries := 0
	check := func(ids []uint32, u uint32) {
		e, err := encodeEF(ids, u)
		if err != nil {
			t.Fatal(err)
		}
		if err := e.validate(u); err != nil {
			t.Fatalf("n=%d U=%d: %v", len(ids), u, err)
		}
		seek := func(x uint32) {
			queries++
			want := sort.Search(len(ids), func(i int) bool { return ids[i] >= x })
			if got := e.NextGEQ(x); got != want {
				t.Fatalf("n=%d U=%d x=%d got=%d want=%d", len(ids), u, x, got, want)
			}
		}
		var cursor efCursor
		for cursor.index < len(ids) {
			if cursor.index%2 == 0 {
				cursor = e.seekGEQ(ids[cursor.index])
			}
			end := min(cursor.index+17, len(ids))
			cursor = e.scanTo(cursor, end, func(i int, x uint32) {
				if ids[i] != x {
					t.Fatalf("scan(%d)=%d want %d", i, x, ids[i])
				}
			})
		}
		for i, x := range ids {
			if got := e.Access(i); got != x {
				t.Fatalf("Access(%d)=%d want %d", i, got, x)
			}
			seek(x)
			seek(x + 1)
		}
		seek(0)
		seek(u)
		seek(math.MaxUint32)
		for range 128 {
			seek(uint32(r.Int63n(int64(u) + 1)))
		}
	}
	check(nil, 0)
	check(nil, 128)
	check([]uint32{0}, 1)
	check([]uint32{math.MaxUint32 - 1}, math.MaxUint32)
	for trial := range 512 {
		n := 1 + r.Intn(1024)
		ids := make([]uint32, n)
		u := uint32(n)
		switch trial % 4 {
		case 0:
			for i := range ids {
				ids[i] = uint32(i)
			}
		case 1:
			u = 1 << 20
			for i := range ids {
				ids[i] = uint32(i/32*32000 + i%32*3 + r.Intn(3))
			}
		case 2:
			u = math.MaxUint32
			for i := range ids {
				ids[i] = uint32(i*1000000 + r.Intn(1000000))
			}
		case 3:
			u = 2048
			for i, x := range r.Perm(int(u))[:n] {
				ids[i] = uint32(x)
			}
			sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
		}
		check(ids, u)
	}
	if queries < 100000 {
		t.Fatal(queries)
	}
	t.Logf("%d successor checks", queries)
}

func TestEFBreakEven(t *testing.T) {
	// Two dense blocks cost 128 payload bits plus two 128-bit headers.
	// At U=1024, global l=4 and G=256+64+64=384. One extra
	// universe element adds exactly one zero, making partitioning win.
	ids := make([]uint32, 64)
	for i := range ids {
		ids[i] = uint32(i/32*800 + i%32)
	}
	for _, u := range []uint32{1000, 1024, 1025} {
		e, err := encodeEF(ids, u)
		if err != nil || e.Partitioned != (u > 1024) || len(e.Words) != 6 {
			t.Fatalf("U=%d EF=%+v err=%v", u, e, err)
		}
	}
}

func TestEFInvalid(t *testing.T) {
	for _, ids := range [][]uint32{{1, 0}, {1, 1}, {0, 8}, {9}} {
		if _, err := encodeEF(ids, 8); err == nil {
			t.Fatal(ids)
		}
	}
	// U=9,n=2 gives two low bits each. Equal high parts expose
	// reversed and duplicate lows. The final bucket allows only ID 8.
	for _, w := range []uint64{0b11<<4 | 1, 0b11 << 4, 0b1001<<4 | 4, 0b10001 << 4, 1 << 4, 1<<63 | 0b101<<4} {
		e := EF{N: 2, U: 9, Words: []uint64{w}}
		if e.validate(9) == nil {
			t.Fatalf("accepted %b", w)
		}
	}
	ids := make([]uint32, 65)
	for i := range ids {
		ids[i] = uint32(i)
	}
	for _, damage := range []func(*EF){
		func(e *EF) { e.Words = e.Words[:1] },
		func(e *EF) { e.Words = e.Words[:len(e.Words)-1] },
		func(e *EF) { e.Words[1] = math.MaxUint64 },
		func(e *EF) { e.Words[2] = e.Words[0] },
		func(e *EF) { e.Words[0]++ },
		func(e *EF) { e.Words = append(e.Words, 0) },
		func(e *EF) { e.N = -1 },
	} {
		e, err := encodeEF(ids, 1<<20)
		if err != nil || !e.Partitioned {
			t.Fatal(err)
		}
		damage(e)
		if e.validate(1<<20) == nil {
			t.Fatal("accepted damaged list")
		}
	}
}

func BenchmarkNextGEQ(b *testing.B) {
	for _, kind := range []string{"global", "partitioned"} {
		ids := make([]uint32, 32768)
		for i := range ids {
			ids[i] = uint32(i * 32)
			if kind == "partitioned" {
				ids[i] = uint32(i/32*1024 + i%32)
			}
		}
		e, err := encodeEF(ids, 1<<20)
		if err != nil {
			b.Fatal(err)
		}
		b.Run(kind, func(b *testing.B) {
			var x uint32
			for b.Loop() {
				x = (x + 7919) & ((1 << 20) - 1)
				e.NextGEQ(x)
			}
		})
	}
}

func clusteredIndex() *Index {
	entries := make([]CatalogEntry, 8192)
	for i := range entries {
		entries[i] = CatalogEntry{DeclName: "common", Origin: originMathlib4, LeanToolchain: defaultToolchain}
		if i%2048 < 32 {
			entries[i].TypeSignature = "Clustered"
		}
	}
	return BuildIndex(entries, nil, BuildOptions{})
}

func TestEFClusteredRoundTrip(t *testing.T) {
	idx := clusteredIndex()
	path := filepath.Join(t.TempDir(), "clustered.idx")
	if err := SaveIndex(path, idx, nil); err != nil {
		t.Fatal(err)
	}
	loaded, err := LoadIndex(path)
	if err != nil {
		t.Fatal(err)
	}
	if !loaded.TermLists["clustered"].IDs.Partitioned || !loaded.ConstLists["Clustered"].Partitioned {
		t.Fatal("expected partitioned term and constant")
	}
	for _, budget := range []int{0, 30} {
		hits := shadow(t, loaded, SearchQuery{Toolchain: defaultToolchain, Query: "Clustered common", TopK: 128, TokenBudget: budget})
		if len(hits) == 0 || hits[0].TypeSignature != "Clustered" {
			t.Fatal("missing cluster")
		}
	}
}

func BenchmarkBMWClustered(b *testing.B) {
	idx := clusteredIndex()
	q := SearchQuery{Toolchain: defaultToolchain, Query: "Clustered", ScanMode: "bmw", TopK: 10}
	for b.Loop() {
		if hits, err := idx.Search(q); err != nil || len(hits) != 10 {
			b.Fatalf("hits=%d err=%v", len(hits), err)
		}
	}
}
