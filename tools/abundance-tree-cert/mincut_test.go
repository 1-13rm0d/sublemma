package main

import (
	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
	"math"
	"math/rand"
	"slices"
	"testing"
)

func competingSpec() Spec {
	euler := 3
	return Spec{Mode: "odd_perfect", OddOnly: true, EulerSlot: &euler, MaxNodes: 1, Slots: []SlotBound{
		{3, 7, 2, 2}, {5, 11, 2, 2}, {7, 13, 2, 2}, {11, 17, 1, 1},
		{101, 123, 2, 2}, {107, 129, 2, 2}, {113, 147, 2, 2}, {131, 157, 2, 2},
		{139, 169, 2, 2}, {151, 177, 2, 2}, {163, 187, 2, 2}, {173, 199, 2, 2},
		{1543, 1549, 4, 4}, {1663, 1669, 4, 4}, {1753, 1759, 4, 4}, {1801, 1811, 4, 4},
	}}
}

func BenchmarkCompetingRoot(b *testing.B) {
	spec := competingSpec()
	for b.Loop() {
		SearchTree(spec)
	}
}

func TestCompetingRoot(t *testing.T) {
	spec := competingSpec()
	root, stats, err := SearchTree(spec)
	want := []uint64{12, 13, 14}
	if err != nil || stats.NodeCount != 1 || stats.LeafCounts["M"] != 1 || root.Kind != "M" || !slices.Equal(root.Primes, want) {
		t.Fatalf("root %+v stats %+v error %v", root, stats, err)
	}
	for _, js := range [][]uint64{nil, {12, 13}, {13, 14}, {12, 14}, {12, 13, 13, 14}, {14, 12, 13}, {12, 13, 14, 16}, {math.MaxUint64}} {
		if _, err := VerifyTree(spec, &TreeNode{Kind: "M", Primes: js}); err == nil {
			t.Errorf("accepted %v", js)
		}
	}
	for _, node := range []TreeNode{{Slot: 1}, {Divisor: 1}, {Mid: 1}, {Left: root}, {Right: root}} {
		node.Kind, node.Primes = "M", want
		if _, err := VerifyTree(spec, &node); err == nil {
			t.Errorf("accepted %+v", node)
		}
	}
	if replay, err := VerifyTree(spec, root); err != nil || replay.LeafCounts["M"] != 1 {
		t.Fatalf("replay %+v: %v", replay, err)
	}
	src, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatal(err)
	}
	t.Run("Lean", func(t *testing.T) {
		leancore.Verify(t, "Competing.lean", src)
		for _, bad := range []string{"[]", "[12, 13]", "[12, 14]", "[13, 14]", "[12, 13, 13, 14]", "[14, 12, 13]", "[12, 13, 14, 16]"} {
			leancore.AssertTamperRejected(t, src, "ATree.M [12, 13, 14]", "ATree.M "+bad)
		}
	})
}

func TestCompetingControls(t *testing.T) {
	spec := competingSpec()
	js := []uint64{12, 13, 14}
	m, ok := competingCaps(spec, spec.Slots)
	if !ok {
		t.Fatal("missing caps")
	}
	for i, row := range m.caps {
		var expected uint64
		if i >= 4 && i < 12 {
			expected = 1
		}
		for _, j := range js {
			if i != int(j) && row[j] != expected {
				t.Errorf("cap %d,%d=%d", i, j, row[j])
			}
		}
	}
	spec.Slots[12].MaxPrime = 1551
	wide, ok := competingCaps(spec, spec.Slots)
	if !ok || wide.minCut() != nil || checkLeafM(spec, spec.Slots, js) {
		t.Fatal("widened box excluded")
	}
	for _, b := range []SlotBound{{3, 0, 2, 2}, {3, 7, 2, 0}, {3, 7, 2, 66}, {3, 7, 0, 2}, {1, 7, 2, 2}} {
		spec := competingSpec()
		spec.Slots[0] = b
		if _, ok := competingCaps(spec, spec.Slots); ok {
			t.Errorf("accepted %+v", b)
		}
	}
	spec = competingSpec()
	spec.Mode = "unitary_perfect"
	if checkLeafM(spec, spec.Slots, js) {
		t.Fatal("accepted wrong mode")
	}
}

func TestCompetingFullSet(t *testing.T) {
	euler := 0
	spec := Spec{Mode: "odd_perfect", OddOnly: true, EulerSlot: &euler, MaxNodes: 1, Slots: []SlotBound{{5, 5, 1, 1}, {11, 11, 2, 2}}}
	root := &TreeNode{Kind: "M", Primes: []uint64{0, 1}}
	src, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatal(err)
	}
	// Equality boundary (slack == 0 on all nonempty subsets):
	// sigma(3^3)=40 (5^2<=40<5^3 => a[0,1]=2), sigma(5^2)=31 (3^3<=31<3^4 => a[1,0]=3), demands [3, 2].
	eqSpec := Spec{Mode: "odd_perfect", OddOnly: true, EulerSlot: &euler, MaxNodes: 1, Slots: []SlotBound{{3, 3, 3, 3}, {5, 5, 2, 2}}}
	eqCaps, ok := competingCaps(eqSpec, eqSpec.Slots)
	if !ok || eqCaps.deficient([]uint64{0, 1}) || eqCaps.minCut() != nil || checkLeafM(eqSpec, eqSpec.Slots, []uint64{0, 1}) {
		t.Fatal("accepted equality boundary (slack == 0)")
	}
	t.Run("Lean", func(t *testing.T) {
		leancore.Verify(t, "FullSet.lean", src)
		leancore.AssertTamperRejected(t, src,
			"  { p := 5, q := 5, eMin := 1, eMax := 1 },\n  { p := 11, q := 11, eMin := 2, eMax := 2 }",
			"  { p := 3, q := 3, eMin := 3, eMax := 3 },\n  { p := 5, q := 5, eMin := 2, eMax := 2 }")
		leancore.AssertTamperRejected(t, src,
			"{ p := 5, q := 5, eMin := 1, eMax := 1 }",
			"{ p := 5, q := 0, eMin := 1, eMax := 1 }")
	})
}

// Independent exhaustive oracle, with the empty set contributing zero slack.
func matrixSlack(m multiplicities, mask int) int {
	slack := 0
	for i, row := range m.caps {
		if mask&(1<<i) != 0 {
			slack -= int(m.demand[i])
		}
		best := 0
		for j, c := range row {
			if mask&(1<<j) != 0 && int(c) > best {
				best = int(c)
			}
		}
		slack += best
	}
	return slack
}

func TestMinCutExhaustive(t *testing.T) {
	rng := rand.New(rand.NewSource(4))
	for n := 1; n <= 8; n++ {
		for trial := 0; trial < 100; trial++ {
			m := multiplicities{make([]uint64, n), make([][]uint64, n)}
			for i := range n {
				m.demand[i] = uint64(1 + rng.Intn(8))
				m.caps[i] = make([]uint64, n)
				for j := range n {
					if i != j {
						m.caps[i][j] = uint64(rng.Intn(8))
					}
				}
			}
			best := 0
			for mask := 1; mask < 1<<n; mask++ {
				best = min(best, matrixSlack(m, mask))
			}
			got := m.minCut()
			mask := 0
			for _, j := range got {
				mask |= 1 << j
			}
			if matrixSlack(m, mask) != best || (best == 0) != (len(got) == 0) || !slices.Equal(got, m.minCut()) {
				t.Fatalf("%v: got %v want slack %d", m, got, best)
			}
		}
	}
}

func TestMinCutOverflow(t *testing.T) {
	for _, d := range [][]uint64{{math.MaxUint64 - 1, 1}, {math.MaxUint64, 1}} {
		m := multiplicities{d, [][]uint64{{0, 0}, {0, 0}}}
		if m.minCut() != nil {
			t.Fatalf("overflow with demand %v", d)
		}
	}
	m := multiplicities{[]uint64{1, 1}, [][]uint64{{0, math.MaxUint64}, {1, 0}}}
	if m.deficient([]uint64{0, 1}) {
		t.Fatal("supply wrapped")
	}
}
