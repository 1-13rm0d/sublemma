package toolindex

import (
	"math/rand"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func ranked(t *testing.T, idx *Index, q Query, k int) []ScoredTool {
	t.Helper()
	got, err := Rank(idx, q, k)
	if err != nil {
		t.Fatal(err)
	}
	return got
}

func TestRankSmokeSuite(t *testing.T) {
	idx := catalog(t)
	for _, tc := range []struct{ text, want string }{
		{"OPN divisor-sum", "abundance-tree-cert"},
		{"OPN spoof test", "spoof-opn-check"},
		{"Pocklington primality", "prime-bound-cert"},
		{"Chebyshev θ(x) < x", "chebyshev-theta-cert"},
		{"Cyclotomic square", "cyclotomic-square-sweep"},
		{"Repunit equality", "repunit-pair-sieve"},
		{"GF(2) irreducibility", "gf2-rabin-cert"},
		{"Farkas / LP duality", "farkas-cert"},
		{"Ramsey / cap-set counterexample", "evolve-cex"},
		{"Collatz orbit / modular sieve", "orbit-cert"},
		{"6-input circuit synthesis", "circuit-synth circuit-search"},
		{"Monotone circuit transport", "circuit-finder"},
		{"LRAT / RUP replay", "lrat-pack rup-hints"},
		{"Monochrome rectangle cover", "rect-cover-screen rectangle-repair"},
		{"Resolution DAG / PHP(4,3)", "res-dag-check"},
	} {
		t.Run(tc.text, func(t *testing.T) {
			got := ranked(t, idx, Query{Text: tc.text}, 3)
			if len(got) > 3 || !slices.ContainsFunc(got, func(r ScoredTool) bool { return slices.Contains(strings.Fields(tc.want), r.Tool.Name) }) {
				t.Errorf("want %s in %v", tc.want, got)
			}
		})
	}
}

func TestRankRolesAndOrder(t *testing.T) {
	idx := catalog(t)
	var names []string
	for _, tool := range idx.Tools {
		names = append(names, tool.Name)
	}
	q := Query{Text: strings.Join(names, " ")}
	blocked := []string{"certkern", "physics-cert-pack", "catalog-export", "consolidate-scan", "premise-search", "sublemma-t0"}
	for _, include := range []bool{false, true} {
		q.IncludeNonDispatchable = include
		want := ranked(t, idx, q, len(names))
		var actual []string
		for _, r := range want {
			actual = append(actual, r.Tool.Name)
		}
		for _, n := range names {
			if slices.Contains(actual, n) != (include || !slices.Contains(blocked, n)) {
				t.Errorf("include=%v: unexpected membership for %s", include, n)
			}
		}
		rng := rand.New(rand.NewSource(37))
		for i := 0; i < 20; i++ {
			if !reflect.DeepEqual(want, ranked(t, idx, q, len(names))) {
				t.Fatal("unstable ranking")
			}
			rng.Shuffle(len(idx.Tools), func(i, j int) { idx.Tools[i], idx.Tools[j] = idx.Tools[j], idx.Tools[i] })
		}
	}
}

func TestRankSignals(t *testing.T) {
	idx := &Index{Tools: []ToolEntry{{Name: "alpha-beta", Role: "screen", Domain: "lp_bounds", Keywords: []string{"weak duality"}, LeanConstants: []string{"Finset.sum"}}}}
	for _, tc := range []struct {
		q     Query
		score float64
	}{
		{Query{Text: "WEAK--duality"}, 7}, {Query{Text: "duality weak"}, 2}, {Query{Text: "alpha alpha bounds"}, 2},
		{Query{Domain: "LP bounds"}, 6}, {Query{LeanConstants: []string{"sum", "Finset.sum"}}, 4},
		{Query{LeanConstants: []string{"Mathlib.Finset.sum"}}, 2}, {Query{LeanConstants: []string{"sum"}}, 2},
		{Query{Text: "alphabet", LeanConstants: []string{"um"}}, 0},
	} {
		got := ranked(t, idx, tc.q, 1)
		if tc.score == 0 && len(got) != 0 || tc.score > 0 && (len(got) != 1 || got[0].Score != tc.score) {
			t.Errorf("%+v: %v", tc, got)
		}
	}
	for _, k := range []int{-1, 0} {
		if _, err := Rank(idx, Query{}, k); err == nil {
			t.Errorf("accepted k=%d", k)
		}
	}
	if _, err := Rank(nil, Query{}, 1); err == nil {
		t.Fatal("accepted nil")
	}
}

// Six points from a domain lose to two three-point keyword matches.
// Equal match counts then fall back to name, even at the topK boundary.
func TestRankTies(t *testing.T) {
	idx := &Index{Tools: []ToolEntry{
		{Name: "a", Role: "screen", Domain: "geometry"},
		{Name: "c", Role: "screen", Keywords: []string{"line", "point"}},
		{Name: "b", Role: "screen", Keywords: []string{"point", "line"}},
	}}
	q := Query{Text: "line point", Domain: "geometry"}
	got := ranked(t, idx, q, 2)
	if len(got) != 2 || got[0].Tool.Name != "b" || got[1].Tool.Name != "c" || !slices.Equal(got[0].MatchedKeywords, []string{"point", "line"}) {
		t.Fatalf("unexpected tie order or evidence: %v", got)
	}
}

func TestNoGenericNatIntTriggers(t *testing.T) {
	idx := catalog(t)
	if got := ranked(t, idx, Query{LeanConstants: []string{"Nat", "Int"}}, len(idx.Tools)); len(got) != 0 {
		t.Fatalf("generic Nat/Int constants matched tools: %v", got)
	}
	if got := ranked(t, idx, Query{LeanConstants: []string{"Nat.dvd"}}, 3); len(got) == 0 || got[0].Tool.Name != "abundance-tree-cert" {
		t.Fatalf("expected Nat.dvd to match abundance-tree-cert, got %v", got)
	}
}
