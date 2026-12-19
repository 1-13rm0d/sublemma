package main

import (
	"errors"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func checkedSource(t *testing.T, s Spec, root *TreeNode) string {
	t.Helper()
	src, _, err := EmitLean(s, root, "standalone")
	if err != nil {
		t.Fatal(err)
	}
	checkLeanSource(t, src)
	return src
}

func TestBoolComparisons(t *testing.T) {
	s := ratioWindowSpec()
	s.Slots[1] = SlotBound{9, 9, 2, 2}
	src := checkedSource(t, s, &TreeNode{Kind: "N", Slot: 1, Divisor: 3})
	for _, op := range []string{"Nat.ble", "Nat.blt", "Nat.beq", "Nat.gcd", "divides_sound", "fixed_sound"} {
		if !strings.Contains(src, op) {
			t.Errorf("missing %s", op)
		}
	}
	for _, body := range []string{leanCore, leanPropagation, leanQuasiPerfect, leanOddWeird, leanRatioWindow, leanTreeChecker} {
		for _, slow := range []string{"decide ", " if ", " == ", " != "} {
			if strings.Contains(body, slow) {
				t.Errorf("unexpected %q in checker", slow)
			}
		}
	}
	g := leancore.NewTamperGroup(src)
	for _, bad := range []string{"1", "2", "9"} {
		g.AssertRejected(t, "ATree.N 1 3", "ATree.N 1 "+bad)
	}
	s = quasiThreeSpec()
	s.Slots[2] = SlotBound{7, 7, 2, 2}
	src = checkedSource(t, s, &TreeNode{Kind: "X", Slot: 2})
	leancore.AssertTamperRejected(t, src, "forbiddenMod : Nat := 3", "forbiddenMod : Nat := 2")
}

func allExactSpec() Spec {
	s := Spec{Mode: "odd_weird", OddOnly: true, SubsetSum: true, RangeSplit: true, MaxNodes: 1}
	for _, p := range []uint64{3, 5, 7, 11, 13, 17, 19} {
		s.Slots = append(s.Slots, SlotBound{p, p, 1, 1})
	}
	return s
}

func TestAdaptiveDivisorCap(t *testing.T) {
	s := allExactSpec()
	ds, n, ok := properDivisors(s.Slots)
	if !ok || len(ds) != 127 || n.Cmp(big.NewInt(4849845)) != 0 {
		t.Fatal("unexpected seven-prime divisor set")
	}
	if sumRows(ds[112:], n) != nil || sumRows(ds[120:], n) == nil {
		t.Fatal("fixture must hit the sparse row guard only at 112")
	}
	root, _ := searchAndVerify(t, s)
	src := checkedSource(t, s, root)
	if root.Kind != "S" || !strings.Contains(src, "-- subset-sum divisor cap 120\n") || len(src) >= maxSubsetBytes {
		t.Fatal("expected guarded S fallback to 120")
	}
	if !strings.Contains(src, "runPU rootBox 0 3 3 rootTree") {
		t.Fatal("fixed prime vector must use a singleton range")
	}
	g := leancore.NewTamperGroup(src)
	g.AssertRejected(t, "ATree.S [1616615, 969969", "ATree.S [1616615, 1616615")
	// Preserve the sum while violating properness or distinctness.
	start := strings.Index(src, "ATree.S [")
	if start < 0 {
		t.Fatal("missing S witness")
	}
	witness := strings.SplitN(src[start:], "]", 2)[0] + "]"
	g.AssertRejected(t, witness, "ATree.S [4849845]")
	g.AssertRejected(t, witness, "ATree.S [1616615, 1616615, 1616615]")
	g.AssertRejected(t, "runPU rootBox 0 3 3 rootTree", "runPU rootBox 0 3 5 rootTree")
	s.SubsetSum = false
	requireRejected(t, s, root)
	if _, _, err := SearchTree(s); !errors.Is(err, ErrInconclusive) {
		t.Fatalf("unexpected result without subset_sum: %v", err)
	}
	s.SubsetSum = true
	s.Slots[0].MaxExp = 0
	requireRejected(t, s, root)
	s.Slots = []SlotBound{{3, 3, 1, 1}, {5, 5, 1, 1}}
	requireRejected(t, s, root)
	s.Slots = []SlotBound{{3, 3, 2, 2}, {5, 5, 1, 1}, {7, 7, 1, 1}, {11, 11, 1, 1}}
	root, _ = searchAndVerify(t, s)
	if !strings.Contains(checkedSource(t, s, root), "-- subset-sum divisor cap 112\n") {
		t.Fatal("small table did not use first cap")
	}
	requireRejected(t, s, &TreeNode{Kind: "S", Divisor: 1})
	bad := ratioWindowSpec()
	bad.SubsetSum = true
	if err := bad.Validate(); err == nil || !strings.Contains(err.Error(), "subset_sum requires odd_weird") {
		t.Fatalf("wrong mode accepted: %v", err)
	}
}

// Compare interval union and clipping against brute-force subset enumeration.
func TestSumRows(t *testing.T) {
	ds := []*big.Int{big.NewInt(1), big.NewInt(3), big.NewInt(5), big.NewInt(9), big.NewInt(15)}
	for n := int64(0); n <= 34; n++ {
		rows := sumRows(ds, big.NewInt(n))
		if len(rows) != len(ds)+1 {
			t.Fatal("missing rows")
		}
		for k, row := range rows {
			want := make([]bool, n+1)
			for mask := 0; mask < 1<<k; mask++ {
				var sum int64
				for j, d := range ds[:k] {
					if mask>>j&1 != 0 {
						sum += d.Int64()
					}
				}
				if sum <= n {
					want[sum] = true
				}
			}
			for _, iv := range row {
				for x := iv.lo.Int64(); x <= iv.hi.Int64(); x++ {
					if x > n || !want[x] {
						t.Fatalf("extra sum %d at %d/%d", x, k, n)
					}
					want[x] = false
				}
			}
			for x, missing := range want {
				if missing {
					t.Fatalf("missing sum %d at %d/%d", x, k, n)
				}
			}
		}
	}
}

func TestRowGuardBoundary(t *testing.T) {
	// Even powers-of-two multiples produce isolated even sums 0, 2, ..., 1022.
	var ds []*big.Int
	for i := 1; i <= 9; i++ {
		ds = append(ds, big.NewInt(1<<i))
	}
	rows := sumRows(ds, big.NewInt(596))
	if len(rows) != 10 || len(rows[9]) != 299 || sumRows(ds, big.NewInt(598)) != nil {
		t.Fatal("row guard must accept 299 intervals and reject 300")
	}
}

func TestRangeSubsetCLI(t *testing.T) {
	const input = `{"mode":"odd_weird","odd_only":true,"subset_sum":true,"range_split":true,
	"slots":[{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":2},
	         {"min_prime":5,"max_prime":5,"min_exp":1,"max_exp":1},
	         {"min_prime":7,"max_prime":7,"min_exp":1,"max_exp":1},
	         {"min_prime":11,"max_prime":13,"min_exp":1,"max_exp":1}],"max_nodes":3}`
	path := filepath.Join(t.TempDir(), "Both.lean")
	got := invokeJSON(t, []string{"-spec", "-", "-emit", path}, input, 0)
	src, err := os.ReadFile(path)
	if err != nil || len(src) != got.EstimatedLeanBytes || got.LeafCounts["S"] != 2 {
		t.Fatalf("two distinct witnesses expected: %+v, %v", got, err)
	}
	checkLocalLean(t, "Both", string(src))
}

func TestSubsetFileGuard(t *testing.T) {
	// A valid tree can exceed the file guard even with zero witness bytes.
	s := Spec{Mode: "odd_weird", OddOnly: true, SubsetSum: true, MaxNodes: 40000,
		Slots: []SlotBound{{9, 9, 1, 1}, {11, 32777, 1, 1}}}
	var build func(int, int) *TreeNode
	build = func(a, b int) *TreeNode {
		if a == b {
			return &TreeNode{Kind: "N", Divisor: 3}
		}
		m := (a + b) / 2
		return &TreeNode{Kind: "SP", Slot: 1, Mid: uint64(11 + 2*m), Left: build(a, m), Right: build(m+1, b)}
	}
	root := build(0, 16383)
	for _, wrapper := range []string{"standalone", "oma"} {
		src, parts, err := EmitLean(s, root, wrapper)
		if err == nil || !strings.Contains(err.Error(), "must be below 204800") || src != "" || parts != 0 {
			t.Fatalf("%s: guard returned %d bytes, %d parts, %v", wrapper, len(src), parts, err)
		}
	}
	s.SubsetSum = false
	if len(checkedSource(t, s, root)) < maxSubsetBytes {
		t.Fatal("fixture too small")
	}
}

func TestRangeSplit(t *testing.T) {
	s := ratioWindowSpec()
	s.RangeSplit = true
	root, _ := searchAndVerify(t, s)
	src := checkedSource(t, s, root)
	if !strings.Contains(src, "ext_split coverage (runPU_sound leftOK) (runPU_sound rightOK)") {
		t.Fatal("expected two independently checked runs")
	}
	g := leancore.NewTamperGroup(src)
	g.AssertRejected(t, "runPU leftBox 1 5 5", "runPU leftBox 1 5 7")
	g.AssertRejected(t, "splitPrime rootBox 1 5", "splitPrime rootBox 1 7")
	g.AssertRejected(t, "rightTree : ATree := ATree.U", "rightTree : ATree := ATree.L")
	requireRejected(t, s, &TreeNode{Kind: "U"})

	// Heavy-root shape: two free primes above an all-exact prefix.
	s = oddWeirdSpec()
	s.Slots = []SlotBound{{3, 3, 2, 2}, {101, 151, 1, 0}, {103, 0, 1, 0}}
	s.RangeSplit = true
	root, _ = searchAndVerify(t, s)
	if root.Kind != "SP" || root.Slot != 1 {
		t.Fatalf("wrong partition %+v", root)
	}
	wrong := *root
	wrong.Slot = 2
	requireRejected(t, s, &wrong)
	oma, _, err := EmitLean(s, root, "oma")
	if err != nil {
		t.Fatal(err)
	}
	checkOMAScreen(t, writeLeanFile(t, "Heavy", oma))
	checkLocalLean(t, "Heavy", oma)
}

func exactAfterFreeSpec() Spec {
	return Spec{Mode: "odd_weird", OddOnly: true, MaxNodes: 1, Slots: []SlotBound{
		{3, 3, 2, 2}, {5, 5, 1, 1}, {7, 7, 3, 0}, {11, 11, 1, 1}, {19, 19, 1, 1}, {23, 23, 1, 1},
	}}
}

func TestExactAfterFree(t *testing.T) {
	s := exactAfterFreeSpec()
	root, _ := searchAndVerify(t, s)
	src := checkedSource(t, s, root)
	if root.Kind != "L" || !strings.Contains(src, "product_sort") || !strings.Contains(src, "(sortSlots box).takeWhile isFixed") {
		t.Fatal("expected exact factors on both sides of the free exponent")
	}
	// Omitting the last fixed factor takes the subset below abundance.
	leancore.AssertTamperRejected(t, src, "p := 23, q := 23, eMin := 1, eMax := 1", "p := 23, q := 23, eMin := 1, eMax := 0")
	s.Slots[5].MaxExp = 0
	requireRejected(t, s, root)
}
