package main

import (
	"fmt"
	"io"
	"math"
	"reflect"
	"strings"
	"testing"
)

// Every fourth row starts a pair with the same Jaccard overlap in both
// channels. The remaining rows share no features.
func planted(threshold float64) []candidate {
	rows := make([]candidate, 2500)
	common, total := 6, 8 // 6/(8+8-6) = .60
	if threshold == .45 {
		common, total = 9, 14
	} // 9/19
	for i := range rows {
		base := i
		if i%4 == 1 {
			base--
		}
		words := make([]string, total)
		constants := make([]string, total)
		for j := range words {
			id := i
			if j < common {
				id = base
			}
			words[j] = fmt.Sprintf("T%d_%d", id, j)
			constants[j] = fmt.Sprintf("C%d_%d", id, j)
		}
		rows[i] = prepare(CatalogEntry{LineCount: 12, Module: fmt.Sprintf("M%04d", i), DeclName: fmt.Sprintf("lemma%d", i), DeclKind: "lemma", TypeSignature: strings.Join(words, " "), ConstantsUsed: constants})
	}
	return rows
}

func TestScanModeCLI(t *testing.T) {
	t.Parallel()
	for _, mode := range []string{"auto", "exact", "lsh", "", "LSH", "unknown"} {
		err := run([]string{"--scan-mode=" + mode}, strings.NewReader(""), io.Discard, io.Discard)
		valid := mode == "auto" || mode == "exact" || mode == "lsh"
		if valid != (err == nil) || err != nil && !strings.Contains(err.Error(), "--scan-mode") {
			t.Errorf("mode %q: %v", mode, err)
		}
	}
}

func TestLSHParams(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		threshold float64
		b, r      int
	}{
		{math.NaN(), 0, 0}, {math.Inf(1), 0, 0}, {0, 0, 0}, {.24, 0, 0}, {.25, 0, 0}, {.45, 72, 4}, {.599, 72, 4}, {.6, 13, 3}, {.799, 13, 3}, {.8, 5, 3}, {1, 1, 4}, {1.01, 0, 0},
	} {
		if b, r := selectLSHParams(tc.threshold); b != tc.b || r != tc.r {
			t.Errorf("%g: got (%d,%d)", tc.threshold, b, r)
		}
	}
	for i := 420; i <= 1000; i++ {
		tau := float64(i) / 1000
		b, r := selectLSHParams(tau)
		prob := func(j float64) float64 { return 1 - math.Pow(1-math.Pow(j, float64(r)), float64(b)) }
		if b*r > 512 || b == 0 || prob(tau) < .95 || prob(.15) > .05 {
			t.Fatalf("%g: (%d,%d)", tau, b, r)
		}
	}
}

func TestAutoScanBoundary(t *testing.T) {
	t.Parallel()
	rows := make([]candidate, 256)
	for i := range rows {
		name := fmt.Sprint(i)
		rows[i] = candidate{Member: Member{LineCount: 12, Root: name}, short: name}
	}
	for _, tc := range []struct {
		n         int
		threshold float64
		exact     bool
	}{{255, .6, true}, {256, .6, false}, {256, .2, true}} {
		_, s, err := rankWithStats(rows[:tc.n], tc.n, 10, tc.threshold, scanModeAuto, defaultMDL)
		if err != nil || (s.candidatesChecked == s.totalPairs) != tc.exact {
			t.Fatalf("%+v: %+v %v", tc, s, err)
		}
	}
}

func TestExactBuckets(t *testing.T) {
	t.Parallel()
	for _, name := range []string{"aux", "", "copy"} {
		rows := []candidate{
			{Member: Member{LineCount: 12, Root: "A"}, short: name, constants: []string{"A", "B"}},
			{Member: Member{LineCount: 12, Root: "B"}, short: name, constants: []string{"A", "C"}},
		}
		// J=1/3. Even with the name bonus the score stays below .42.
		report, s, err := rankWithStats(rows, 2, 2, .42, scanModeLSH, defaultMDL)
		if err != nil || s.candidatesChecked == 0 || len(report.New) != 0 {
			t.Fatalf("%q: %+v %v", name, s, err)
		}
	}
}

func TestIndexedMatches(t *testing.T) {
	t.Parallel()
	words := strings.Fields("A B C D E F")
	for _, tc := range []struct {
		name      string
		a, b      candidate
		threshold float64
	}{
		{"bonus", candidate{short: "copy", constants: []string{"A", "B"}}, candidate{short: "copy", constants: []string{"A"}}, .45},
		{"signature", candidate{short: "a", sig: "A B C D E F", tokens: words}, candidate{short: "b", sig: "A B C D E F", tokens: words}, 1},
		{"tokens", candidate{short: "a", tokens: words}, candidate{short: "b", tokens: words}, .45},
		{"constants", candidate{short: "a", constants: words}, candidate{short: "b", constants: words}, .45},
	} {
		tc.a.Root, tc.b.Root = "A", "B"
		tc.a.LineCount, tc.b.LineCount = 12, 12
		rows := []candidate{tc.a, tc.b}
		report, s, err := rankWithStats(rows, 2, 2, tc.threshold, scanModeLSH, defaultMDL)
		if err != nil || len(report.New) != 1 || s.candidatesChecked != 1 {
			t.Fatalf("%s: %+v %v", tc.name, s, err)
		}
	}
}

func TestRankLSHRecall(t *testing.T) {
	t.Parallel()
	for _, tau := range []float64{.6, .45} {
		t.Run(fmt.Sprintf("tau=%.2f", tau), func(t *testing.T) {
			t.Parallel()
			rows := planted(tau)
			exact, base, err := rankWithStats(rows, len(rows), len(rows), tau, scanModeExact, defaultMDL)
			if err != nil || len(exact.New) != 625 {
				t.Fatalf("exact: %d clusters, %v", len(exact.New), err)
			}
			want := map[string][]Member{}
			for _, c := range exact.New {
				want[c.ID] = c.Members
			}
			got, s, err := rankWithStats(rows, len(rows), len(rows), tau, scanModeLSH, defaultMDL)
			if err != nil {
				t.Fatal(err)
			}
			for _, c := range got.New {
				if !reflect.DeepEqual(want[c.ID], c.Members) {
					t.Fatalf("%g: unexpected cluster %+v", tau, c)
				}
				delete(want, c.ID)
			}
			recall := float64(len(got.New)) / float64(len(exact.New))
			t.Logf("threshold %.2f: %d/%d, %d vs %d checks", tau, len(got.New), len(exact.New), s.candidatesChecked, base.candidatesChecked)
			if recall < .95 || s.candidatesChecked*100 >= base.candidatesChecked {
				t.Fatalf("%g: recall %g, stats %+v", tau, recall, s)
			}
		})
	}
}

func benchmarkRank(b *testing.B, mode scanMode) {
	rows := planted(.45)
	var s scanStats
	var err error
	for b.Loop() {
		_, s, err = rankWithStats(rows, len(rows), len(rows), .45, mode, defaultMDL)
		if err != nil {
			b.Fatal(err)
		}
	}
	b.ReportMetric(float64(s.candidatesChecked), "cands/op")
	b.ReportMetric(100*(1-float64(s.candidatesChecked)/float64(s.totalPairs)), "skip_%")
}
func BenchmarkRankExact2500(b *testing.B) { benchmarkRank(b, scanModeExact) }
func BenchmarkRankLSH2500(b *testing.B)   { benchmarkRank(b, scanModeLSH) }

// Disable bands to isolate deterministic hits. The name bucket contains
// the last match, while the signature bucket also contains earlier rows.
func TestDeterministicCandidates(t *testing.T) {
	t.Parallel()
	rows := make([]candidate, 7)
	for i, root := range []string{"A", "B", "A", "", "C", "D", "E"} {
		rows[i] = candidate{Member: Member{LineCount: 12, Root: root}, short: root, sig: "A B C D E F", tokens: strings.Fields("A B C D E F")}
	}
	rows[6].short = rows[0].short
	rows[5].tokens = rows[5].tokens[:5]
	rows[5].sig = "A B C D E"
	used := make([]bool, len(rows))
	used[4] = true
	index := newScanIndex(rows, 0, 0)
	if got := index.gather(rows, used, 0, false); !reflect.DeepEqual(got, []int{1, 6}) {
		t.Fatalf("candidates %v", got)
	}
	if len(index.signatures[rows[5].sig]) != 0 {
		t.Fatal("indexed short signature")
	}
}

func TestRejectBandHitsBelowThreshold(t *testing.T) {
	t.Parallel()
	rows := []candidate{
		{Member: Member{LineCount: 12, Root: "A"}, short: "one", constants: []string{"Nat"}},
		{Member: Member{LineCount: 12, Root: "B"}, short: "two", constants: []string{"Nat"}},
	}
	report, s, err := rankWithStats(rows, 2, 2, .6, scanModeLSH, defaultMDL)
	if err != nil || s.candidatesChecked != 1 || len(report.New) != 0 {
		t.Fatalf("stats %+v, report %+v, error %v", s, report, err)
	}
}
