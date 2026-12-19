package main

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func unitary(slots ...SlotBound) Spec {
	return Spec{Mode: "unitary_perfect", Slots: slots, MaxNodes: 100}
}

func TestUnitarySpec(t *testing.T) {
	const base = `{"mode":"unitary_perfect","max_nodes":1,
		"slots":[{"min_prime":2,"min_exp":2},{"min_prime":3,"min_exp":1}]`
	got := invokeJSON(t, []string{"-spec", "-"}, base+`,"forbidden_sigma_mod":0}`, 0)
	if got.Mode != "unitary_perfect" || got.Status != "excluded" || got.LeafCounts["U"] != 1 {
		t.Fatalf("unexpected report %+v", got)
	}
	for _, field := range []string{
		`"target_lo_num":1`, `"target_lo_den":1`, `"target_hi_num":1`, `"target_hi_den":1`,
		`"target_lo_num":0`, `"TARGET_HI_DEN":0`, `"subset_sum":true`, `"subset_sum":false`,
		`"forbidden_sigma_mod":1`, `"forbidden_sigma_mod":1000000001`, `"odd_only":true`,
		`"even_exps":true`, `"range_split":null`, `"max_nodes":2`, `"unknown":1`,
	} {
		if _, err := ParseSpec([]byte(base + "," + field + "}")); err == nil {
			t.Errorf("accepted %s", field)
		}
	}
	for _, missing := range []string{`"max_nodes":1,`, `"min_prime":2,`, `,"min_exp":2`} {
		if _, err := ParseSpec([]byte(strings.Replace(base+"}", missing, "", 1))); err == nil {
			t.Errorf("accepted missing %s", missing)
		}
	}
}

func TestUnitaryBounds(t *testing.T) {
	for _, tc := range []struct {
		q, e uint64
		want string
	}{
		{5, 3, "126/125"}, {0, 3, "1"}, {5, 0, "1"}, {0, 0, "1"},
	} {
		s := unitary(SlotBound{2, tc.q, 2, tc.e}, SlotBound{7, 7, 1, 1})
		a, b, c, d := s.boxBounds(s.Slots)
		lo, _ := new(big.Rat).SetString(tc.want)
		lo.Mul(lo, big.NewRat(8, 7))
		if new(big.Rat).SetFrac(a, b).Cmp(lo) != 0 || new(big.Rat).SetFrac(c, d).Cmp(big.NewRat(10, 7)) != 0 {
			t.Errorf("%+v: got [%s/%s, %s/%s], want [%s, 10/7]", tc, a, b, c, d, lo)
		}
	}
}

func TestUnitaryPerfectSurvives(t *testing.T) {
	for name, s := range map[string]Spec{
		"6":  unitary(SlotBound{2, 2, 1, 1}, SlotBound{3, 3, 1, 1}),
		"60": unitary(SlotBound{2, 2, 2, 2}, SlotBound{3, 3, 1, 1}, SlotBound{5, 5, 1, 1}),
		"90": unitary(SlotBound{2, 2, 1, 1}, SlotBound{3, 3, 2, 2}, SlotBound{5, 5, 1, 1}),
		"87360": unitary(SlotBound{2, 2, 6, 6}, SlotBound{3, 3, 1, 1}, SlotBound{5, 5, 1, 1},
			SlotBound{7, 7, 1, 1}, SlotBound{13, 13, 1, 1}),
	} {
		t.Run(name, func(t *testing.T) {
			a, b, c, d := s.boxBounds(s.Slots)
			if a.String() != "2" || b.String() != "1" || c.String() != "2" || d.String() != "1" {
				t.Fatalf("expected exact equality, got [%s/%s, %s/%s]", a, b, c, d)
			}
			for _, wider := range []bool{false, true} {
				if wider {
					s.Slots[0].MinExp = 1
					s.Slots[0].MaxExp++
					s.Slots[len(s.Slots)-1].MaxPrime += 2
				}
				if root, _, err := SearchTree(s); root != nil || !errors.Is(err, ErrInconclusive) {
					t.Fatalf("wider=%t: got tree %+v, err %v", wider, root, err)
				}
				for _, kind := range []string{"U", "L", "S", "N", "X"} {
					requireRejected(t, s, &TreeNode{Kind: kind})
				}
			}
		})
	}
}

func TestUnitaryExponentSplit(t *testing.T) {
	// At e=1 the minimum is 16/7. At e>=2 the maximum is 40/21.
	s := unitary(SlotBound{2, 2, 1, 0}, SlotBound{3, 3, 1, 1}, SlotBound{7, 7, 1, 1})
	for _, kind := range []string{"U", "L"} {
		leaf := &TreeNode{Kind: kind}
		requireRejected(t, s, leaf)
		if src, _, err := EmitLean(s, leaf, "standalone"); err == nil || src != "" {
			t.Fatalf("emitted false %s", kind)
		}
	}
	root, _ := searchAndVerify(t, s)
	if root.Kind != "SE" || root.Slot != 0 || root.Left.Kind != "L" || root.Right.Kind != "U" {
		t.Fatalf("unexpected split %+v", root)
	}
	src := checkedSource(t, s, root)
	g := leancore.NewTamperGroup(src)
	g.AssertRejected(t, "ATree.SE 0 ATree.L ATree.U", "ATree.SE 0 ATree.U ATree.L")
	g.AssertRejected(t, "ATree.SE 0 ATree.L ATree.U", "ATree.L")
}

func TestUnitaryModulus(t *testing.T) {
	// sigma*(2^2)=5 while sigma(2^2)=7. Only the unitary value may close X.
	s := unitary(SlotBound{2, 2, 2, 2}, SlotBound{3, 3, 1, 1})
	s.ForbiddenSigmaMod = 5
	root, _ := searchAndVerify(t, s)
	if root.Kind != "X" || root.Slot != 0 {
		t.Fatalf("unexpected witness %+v", root)
	}
	src := checkedSource(t, s, root)
	s.ForbiddenSigmaMod = 7
	requireRejected(t, s, root)
	s.ForbiddenSigmaMod = 5
	s.Slots[0].MaxExp = 0
	requireRejected(t, s, root)
	leancore.AssertTamperRejected(t, src, "forbiddenMod : Nat := 5", "forbiddenMod : Nat := 7")
}

func TestUnitaryRange(t *testing.T) {
	s := unitary(SlotBound{3, 0, 2, 0}, SlotBound{5, 5, 2, 2},
		SlotBound{7, 9, 2, 2}, SlotBound{11, 0, 2, 0})
	s.RangeSplit, s.OddOnly, s.EvenExps = true, true, true
	root, _ := searchAndVerify(t, s)
	if root.Kind != "SP" || root.Left.Kind != "U" || root.Right.Kind != "N" {
		t.Fatalf("unexpected range split %+v", root)
	}
	src, _, err := EmitLean(s, root, "oma")
	if err != nil {
		t.Fatal(err)
	}
	checkLeanSource(t, src)
	checkOMAScreen(t, writeLeanFile(t, "Unitary", src))
	leancore.Verify(t, "Unitary.lean", src)
}

func TestUnitaryCeiling(t *testing.T) {
	s := unitary(SlotBound{2, 2, 64, 64}, SlotBound{maxPrimeBound, 0, 64, 0})
	leaf := &TreeNode{Kind: "U"}
	src := checkedSource(t, s, leaf)
	for _, bad := range []Spec{{}, unitary(s.Slots[0]),
		unitary(s.Slots[0], SlotBound{maxPrimeBound + 1, 0, 64, 0}),
		unitary(s.Slots[0], SlotBound{maxPrimeBound, 0, maxExpBound + 1, 0})} {
		if _, err := VerifyTree(bad, leaf); err == nil {
			t.Fatalf("accepted invalid spec %+v", bad)
		}
	}
	leancore.Verify(t, "Ceiling.lean", src)
}

func TestUnitarySuffixGapGLeaf(t *testing.T) {
	// Exact #2033 unitary_perfect reproducer: (i, j) = (3, 4), r = 6, 4*6*3*7*13 = 6,552 < 3,000,017.
	const unitRepro = `{"mode":"unitary_perfect","max_nodes":1,"slots":[` +
		`{"min_prime":2,"max_prime":3,"min_exp":1,"max_exp":1},` +
		`{"min_prime":5,"max_prime":7,"min_exp":1,"max_exp":1},` +
		`{"min_prime":11,"max_prime":13,"min_exp":1,"max_exp":1},` +
		`{"min_prime":41,"max_prime":67,"min_exp":1,"max_exp":0},` +
		`{"min_prime":3000017,"max_prime":0,"min_exp":1,"max_exp":0},` +
		`{"min_prime":3000029,"max_prime":0,"min_exp":1,"max_exp":0},` +
		`{"min_prime":3000047,"max_prime":0,"min_exp":1,"max_exp":0},` +
		`{"min_prime":3000061,"max_prime":0,"min_exp":1,"max_exp":0},` +
		`{"min_prime":3000073,"max_prime":0,"min_exp":1,"max_exp":0},` +
		`{"min_prime":3000077,"max_prime":0,"min_exp":1,"max_exp":0}]}`

	spec, err := ParseSpec([]byte(unitRepro))
	if err != nil {
		t.Fatalf("ParseSpec(unitRepro): %v", err)
	}
	root, stats, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree(unitRepro): %v", err)
	}
	if root.Kind != "G" || root.Slot != 3 || root.Divisor != 4 || stats.NodeCount != 1 || stats.LeafCounts["G"] != 1 {
		t.Fatalf("expected root ATree.G 3 4 with 1 node, got root=%+v stats=%+v", root, stats)
	}
	src := checkedSource(t, spec, root)
	if !strings.Contains(src, "ATree.G 3 4") {
		t.Fatalf("expected ATree.G 3 4 in Lean output")
	}
	requireRejected(t, spec, &TreeNode{Kind: "G", Slot: 2, Divisor: 4})
	leancore.Verify(t, "SuffixGapUnitary.lean", src)
	leancore.AssertTamperRejected(t, src, "ATree.G 3 4", "ATree.G 2 4")

	// Strict boundary m > 4*r*B: (2,2,1,1),(3,0,1,0),(8,0,1,0) -> 4*1*2 = 8 == m -> must NOT exclude.
	b := unitary(SlotBound{2, 2, 1, 1}, SlotBound{3, 0, 1, 0}, SlotBound{8, 0, 1, 0})
	if checkLeafG(b, b.Slots, 1, 2) {
		t.Fatalf("equality 4*r*B == 8 must not exclude")
	}
	for _, s := range []Spec{
		unitary(SlotBound{2, 2, 1, 1}, SlotBound{3, 3, 1, 1}),
		unitary(SlotBound{2, 2, 2, 2}, SlotBound{3, 3, 1, 1}, SlotBound{5, 5, 1, 1}),
		unitary(SlotBound{2, 2, 1, 1}, SlotBound{3, 3, 2, 2}, SlotBound{5, 5, 1, 1}),
		unitary(SlotBound{2, 2, 6, 6}, SlotBound{3, 3, 1, 1}, SlotBound{5, 5, 1, 1}, SlotBound{7, 7, 1, 1}, SlotBound{13, 13, 1, 1}),
	} {
		for j := 1; j < len(s.Slots); j++ {
			for i := 0; i < j; i++ {
				if checkLeafG(s, s.Slots, i, j) {
					t.Fatalf("solution spec unexpectedly excluded by G(%d,%d): %+v", i, j, s.Slots)
				}
			}
		}
	}
}
