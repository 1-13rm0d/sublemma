package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/rand"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"
)

// The oracle uses small weights and costs so plain products fit in uint64.
func fullScan(pool []premise, weights []uint64, budget uint64) (ids []int, total uint64, evals int) {
	covered := make([]bool, len(weights))
	used := make([]bool, len(pool))
	for {
		best := -1
		var gain uint64
		for i, p := range pool {
			if used[i] || p.cost > budget {
				continue
			}
			evals++
			var g uint64
			for _, f := range p.features {
				if !covered[f] {
					g += weights[f]
				}
			}
			if g > 0 && (best < 0 || g*pool[best].cost > gain*p.cost) {
				best, gain = i, g
			}
		}
		if best < 0 {
			return
		}
		used[best] = true
		ids = append(ids, best)
		total += gain
		budget -= pool[best].cost
		for _, f := range pool[best].features {
			covered[f] = true
		}
	}
}

func TestCELFEquivalence(t *testing.T) {
	rng := rand.New(rand.NewSource(2771))
	for trial := 0; trial < 1100; trial++ {
		forced := trial%2 == 0
		weights := make([]uint64, 1+rng.Intn(50))
		for i := range weights {
			weights[i] = 1
			if !forced {
				weights[i] += uint64(rng.Intn(31))
			}
		}
		pool := make([]premise, 2+rng.Intn(80))
		for i := range pool {
			p := &pool[i]
			p.cost = 1 + uint64(rng.Intn(20))
			for f := range weights {
				if rng.Intn(6) == 0 {
					p.features = append(p.features, f)
				}
			}
			if forced {
				if len(p.features) == 0 {
					p.features = []int{0}
				}
				p.cost = uint64(len(p.features))
			}
		}
		budget := uint64(1 + rng.Intn(200))
		if forced {
			budget += uint64(len(weights))
		}
		want, total, n := fullScan(pool, weights, budget)
		got := celf(pool, weights, budget)
		if !slices.Equal(got.greedy, want) || got.gain != total || got.evaluations > n {
			t.Fatalf("trial %d: %+v, want %v gain %d within %d evaluations", trial, got, want, total, n)
		}
	}
	t.Log("0 mismatches in 1,100 trials (550 forced ties)")
}

func TestCELFSelection(t *testing.T) {
	pool := []premise{{1, []int{0}}, {10, []int{1}}}
	r := celf(pool, []uint64{1, 9}, 10)
	if !slices.Equal(r.greedy, []int{0}) || r.gain != 1 || !slices.Equal(r.selection(), []int{1}) || r.bestGain != 9 {
		t.Fatal(r)
	}
	pool = append(pool, premise{2, []int{2}})
	r = celf(pool, []uint64{10, 9, 1}, 10)
	if !slices.Equal(r.selection(), []int{0, 2}) {
		t.Fatalf("failed to continue: %+v", r)
	}
	for _, tc := range []struct {
		p    premise
		want []int
	}{
		{premise{1, nil}, nil}, {premise{1, []int{0}}, []int{0}}, {premise{2, []int{0}}, nil},
	} {
		if got := celf([]premise{tc.p}, []uint64{1}, 1).selection(); !slices.Equal(got, tc.want) {
			t.Errorf("%v: %v", tc.p, got)
		}
	}
	h := densityHeap{{id: 0, gain: 2, cost: 1 << 63}, {id: 1, gain: 2, cost: 1 << 62}}
	if !h.Less(1, 0) || h.Less(0, 1) {
		t.Fatal("density overflow")
	}
}

func TestCELFDuplicates(t *testing.T) {
	idx := BuildIndex([]CatalogEntry{
		sampleEntry("aa", originMathlib4, defaultToolchain, "Alpha", nil),
		sampleEntry("bb", originMathlib4, defaultToolchain, "Alpha", nil),
		sampleEntry("cc", originMathlib4, defaultToolchain, "Other", []string{"Gamma"}),
	}, nil, BuildOptions{})
	hits := []SearchHit{{Rank: 1, DeclName: "aa", TypeSignature: "Alpha"}, {Rank: 2, DeclName: "bb", TypeSignature: "Alpha", docID: 1}, {Rank: 3, DeclName: "cc", TypeSignature: "Other", docID: 2}}
	pool, w := idx.coveragePool(hits, []string{"alpha"}, []string{"Alpha", "Gamma"})
	if !slices.Equal(w, []uint64{1, 1, 2}) || pool[0].cost != 3 {
		t.Fatal(pool, w)
	}
	naive := celf(pool[:2], w, 6)
	packed := celf(pool, w, 6)
	if packed.gain != 4 || packed.gain <= naive.gain || !slices.Equal(packed.selection(), []int{0, 2}) {
		t.Fatal(naive, packed)
	}
}

func TestCELFCLI(t *testing.T) {
	for _, v := range []string{"-1", "null", "true", "1.5", "1e3", "9223372036854775808", `"3"`, `1,"token_budget":0`} {
		if _, err := decodeBatchQuery([]byte(`{"query":"Alpha","token_budget":` + v + "}")); err == nil {
			t.Errorf("accepted %s", v)
		}
	}
	if err := run([]string{"--token-budget=-1"}, nil, &bytes.Buffer{}, &bytes.Buffer{}); err == nil || !strings.Contains(err.Error(), "--token-budget") {
		t.Fatal(err)
	}
	if _, err := (&Index{}).Search(SearchQuery{TokenBudget: -1}); err == nil {
		t.Fatal("negative budget")
	}
	idx := BuildIndex([]CatalogEntry{
		sampleEntry("aa", originMathlib4, defaultToolchain, "Alpha", nil),
		sampleEntry("bb", originMathlib4, defaultToolchain, "Alpha", nil),
		sampleEntry("cc", originMathlib4, defaultToolchain, "Gamma", nil),
	}, nil, BuildOptions{})
	path := filepath.Join(t.TempDir(), "test.idx")
	if err := SaveIndex(path, idx, nil); err != nil {
		t.Fatal(err)
	}
	const query = "Alpha Gamma"
	invoke := func(input string, args ...string) []queryResponse {
		t.Helper()
		var out bytes.Buffer
		if err := run(append([]string{"--index", path}, args...), strings.NewReader(input), &out, &bytes.Buffer{}); err != nil {
			t.Fatal(err)
		}
		data := out.Bytes()
		if input == "" {
			data = []byte("[" + out.String() + "]")
		}
		var responses []queryResponse
		if err := json.Unmarshal(data, &responses); err != nil {
			t.Fatal(err)
		}
		for i := range responses {
			responses[i].ElapsedMS = 0
		}
		return responses
	}
	base := invoke("", "--query", query)
	zero := invoke("", "--query", query, "--token-budget", "0")
	if !reflect.DeepEqual(base, zero) || base[0].ResultCnt != 3 {
		t.Fatal(base, zero)
	}
	packed := invoke("", "--query", query, "--token-budget", "6")
	linear := invoke("", "--query", query, "--token-budget", "6", "--scan-mode", "linear")
	if !reflect.DeepEqual(packed, linear) || packed[0].ResultCnt != 2 || packed[0].Results[0].TypeSignature == packed[0].Results[1].TypeSignature {
		t.Fatal(packed, linear)
	}
	batch := invoke(`{"query":"Alpha Gamma"}
{"query":"Alpha Gamma","token_budget":0}
{"query":"Alpha Gamma","token_budget":6}
{"query":"Alpha Gamma","token_budget":6,"top_k":1}`, "--queries", "-", "--token-budget", "1")
	if len(batch) != 4 || batch[0].Results == nil || len(batch[0].Results) != 0 || !reflect.DeepEqual(batch[1], base[0]) || !reflect.DeepEqual(batch[2], packed[0]) || batch[3].ResultCnt != 1 {
		t.Fatal(batch)
	}
}

func TestCELFMetrics(t *testing.T) {
	symbols := strings.Fields("Nat.Prime Nat.Coprime Nat.gcd Nat.lcm Nat.factorial Nat.succ Nat.pred Nat.div Nat.mod Nat.pow Nat.mul Nat.add Nat.sub Nat.le Nat.lt Nat.dvd Finset.sum Finset.prod Finset.range Finset.card List.map List.length List.range List.sum")
	entries := make([]CatalogEntry, 512)
	for i := range entries {
		sig := fmt.Sprintf("∀ n : Nat, %s n → %s n = n", symbols[i%len(symbols)], symbols[(i/len(symbols)+i)%len(symbols)])
		entries[i] = sampleEntry(fmt.Sprintf("Demo.lemma_%03d", i), originMathlib4, defaultToolchain, sig, nil)
	}
	idx := BuildIndex(entries, nil, BuildOptions{})
	query := strings.Join(symbols, " ")
	hits, err := idx.Search(SearchQuery{Query: query, Toolchain: defaultToolchain, TopK: 512})
	if err != nil || len(hits) != 512 {
		t.Fatal(len(hits), err)
	}
	terms, constants := tokenizeLeanText(query)
	terms = append(terms, tokenizeProse(query)...)
	slices.Sort(terms)
	pool, w := idx.coveragePool(hits, slices.Compact(terms), constants)
	start := time.Now()
	want, gain, n := fullScan(pool, w, 192)
	fullTime := time.Since(start)
	start = time.Now()
	got := celf(pool, w, 192)
	lazyTime := time.Since(start)
	if !slices.Equal(got.greedy, want) || got.gain != gain || got.evaluations >= n {
		t.Fatal(got, want, gain, n)
	}
	t.Logf("synthetic ranked pool=%d picks=%d full=%d (%s) CELF=%d (%s) skipped=%.2f%%", len(pool), len(want), n, fullTime, got.evaluations, lazyTime, 100*float64(n-got.evaluations)/float64(n))
}
