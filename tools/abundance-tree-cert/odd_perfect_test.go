package main

import (
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func TestOddPerfectSpecValidation(t *testing.T) {
	const validBase = `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":5000,` +
		`"slots":[{"min_prime":3,"min_exp":2},{"min_prime":5,"min_exp":1},{"min_prime":7,"min_exp":2}]`

	if _, err := ParseSpec([]byte(validBase + `}`)); err != nil {
		t.Fatalf("expected valid odd_perfect spec, got %v", err)
	}
	if _, err := ParseSpec([]byte(validBase + `,"forbidden_sigma_mods":[3]}`)); err != nil {
		t.Fatalf("expected valid forbidden_sigma_mods spec, got %v", err)
	}

	// Negative controls: omitted euler_slot, invalid modes/flags, bad slot parities, bad mods.
	badSpecs := []string{
		`{"mode":"odd_perfect","odd_only":true,"max_nodes":100,"slots":[{"min_prime":3,"min_exp":2},{"min_prime":5,"min_exp":1}]}`,
		`{"mode":"ratio_window","odd_only":true,"euler_slot":0,"target_lo_num":2,"target_lo_den":1,"max_nodes":10,"slots":[{"min_prime":3,"min_exp":1},{"min_prime":5,"min_exp":1}]}`,
		`{"mode":"ratio_window","odd_only":true,"forbidden_sigma_mods":[3],"target_lo_num":2,"target_lo_den":1,"max_nodes":10,"slots":[{"min_prime":3,"min_exp":1},{"min_prime":5,"min_exp":1}]}`,
		`{"mode":"ratio_window","odd_only":true,"forbidden_sigma_mods":[],"target_lo_num":2,"target_lo_den":1,"max_nodes":10,"slots":[{"min_prime":3,"min_exp":1},{"min_prime":5,"min_exp":1}]}`,
		validBase + `,"euler_slot":-1}`,
		validBase + `,"euler_slot":3}`,
		validBase + `,"even_exps":true}`,
		validBase + `,"even_exps":false}`,
		validBase + `,"subset_sum":false}`,
		validBase + `,"forbidden_sigma_mod":4}`,
		validBase + `,"target_lo_num":0}`,
		validBase + `,"forbidden_sigma_mods":[1]}`,
		validBase + `,"forbidden_sigma_mods":[3,3]}`,
		validBase + `,"forbidden_sigma_mods":[2,3,5,7,11,13,17,19,23]}`,
		`{"mode":"odd_perfect","odd_only":false,"euler_slot":1,"max_nodes":10,"slots":[{"min_prime":3,"min_exp":2},{"min_prime":5,"min_exp":1}]}`,
		`{"mode":"odd_perfect","odd_only":true,"euler_slot":0,"max_nodes":10,"slots":[{"min_prime":3,"max_prime":3,"min_exp":1},{"min_prime":5,"min_exp":2}]}`,
		`{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":10,"slots":[{"min_prime":3,"min_exp":2},{"min_prime":5,"min_exp":3}]}`,
		`{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":10,"slots":[{"min_prime":3,"min_exp":1},{"min_prime":5,"min_exp":1}]}`,
		`{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":10,"slots":[{"min_prime":3,"min_exp":2,"max_exp":3},{"min_prime":5,"min_exp":1}]}`,
	}
	for i, raw := range badSpecs {
		if _, err := ParseSpec([]byte(raw)); err == nil {
			t.Errorf("case %d: expected validation error for %s", i, raw)
		}
	}
}

func TestOddPerfectExclusionsAndLean(t *testing.T) {
	cases := []struct {
		name string
		raw  string
		want string
	}{
		{
			name: "3prime",
			raw: `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":5000,` +
				`"slots":[{"min_prime":3,"min_exp":2},{"min_prime":5,"min_exp":1},{"min_prime":7,"min_exp":2}]}`,
		},
		{
			name: "4prime",
			raw: `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":5000,` +
				`"slots":[{"min_prime":3,"min_exp":2},{"min_prime":5,"min_exp":1},{"min_prime":7,"min_exp":2},{"min_prime":11,"min_exp":2}]}`,
		},
		{
			name: "5prime",
			raw: `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":50000,` +
				`"slots":[{"min_prime":3,"min_exp":2},{"min_prime":5,"min_exp":1},{"min_prime":7,"min_exp":2},{"min_prime":11,"min_exp":2},{"min_prime":13,"min_exp":2}]}`,
		},
		{
			name: "forcing_F_leaf",
			raw: `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":100,` +
				`"slots":[{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":2},{"min_prime":5,"max_prime":5,"min_exp":1,"max_exp":1},{"min_prime":17,"min_exp":2}]}`,
			want: "ATree.F 0 13",
		},
		{
			name: "forbidden_mod_3",
			raw: `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"forbidden_sigma_mods":[3],"max_nodes":100,` +
				`"slots":[{"min_prime":5,"max_prime":5,"min_exp":2,"max_exp":2},{"min_prime":13,"max_prime":13,"min_exp":1,"max_exp":1},{"min_prime":17,"min_exp":2}]}`,
		},
		{
			name: "9prime_coprime7",
			raw: `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"forbidden_sigma_mods":[3],"max_nodes":5000,` +
				`"slots":[{"min_prime":11,"min_exp":2},{"min_prime":13,"min_exp":1},{"min_prime":17,"min_exp":2},` +
				`{"min_prime":19,"min_exp":2},{"min_prime":23,"min_exp":2},{"min_prime":29,"min_exp":2},` +
				`{"min_prime":31,"min_exp":2},{"min_prime":37,"min_exp":2},{"min_prime":41,"min_exp":2}]}`,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			spec, err := ParseSpec([]byte(tc.raw))
			if err != nil {
				t.Fatalf("ParseSpec: %v", err)
			}
			root, stats, err := SearchTree(spec)
			if err != nil {
				t.Fatalf("SearchTree: %v", err)
			}
			if _, err := VerifyTree(spec, root); err != nil {
				t.Fatalf("VerifyTree: %v", err)
			}
			leanSrc, _, err := EmitLean(spec, root, "standalone")
			if err != nil {
				t.Fatalf("EmitLean: %v", err)
			}
			if tc.want != "" && !strings.Contains(leanSrc, tc.want) {
				t.Fatalf("expected %q in Lean output (stats=%+v)", tc.want, stats)
			}
			if tc.name == "forcing_F_leaf" {
				if stats.LeafCounts["F"] == 0 {
					t.Fatalf("expected F leaf in %+v", stats)
				}
				leancore.Verify(t, "Forcing.lean", leanSrc)
				leancore.AssertTamperRejected(t, leanSrc, "ATree.F 0 13", "ATree.F 0 11")
			} else if tc.name == "3prime" || tc.name == "4prime" || tc.name == "9prime_coprime7" {
				leancore.Verify(t, tc.name+".lean", leanSrc)
			}
		})
	}
}

func TestForcedMultiplicityVLeafAndNegativeControls(t *testing.T) {
	// Exact #2029 reproducer: 3^2, 7^2, 13^2, 19^2 force 3^3 into sigma, but only slot 0 accepts 3 with max_exp=2.
	const reproRaw = `{"mode":"odd_perfect","odd_only":true,"euler_slot":9,"max_nodes":1,"slots":[` +
		`{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":2},` +
		`{"min_prime":7,"max_prime":7,"min_exp":2,"max_exp":2},` +
		`{"min_prime":13,"max_prime":13,"min_exp":2,"max_exp":2},` +
		`{"min_prime":19,"max_prime":19,"min_exp":2,"max_exp":2},` +
		`{"min_prime":59,"max_prime":61,"min_exp":2,"max_exp":0},` +
		`{"min_prime":113,"max_prime":127,"min_exp":2,"max_exp":0},` +
		`{"min_prime":131,"max_prime":401,"min_exp":2,"max_exp":0},` +
		`{"min_prime":137,"max_prime":409,"min_exp":2,"max_exp":0},` +
		`{"min_prime":139,"max_prime":419,"min_exp":2,"max_exp":0},` +
		`{"min_prime":149,"max_prime":421,"min_exp":1,"max_exp":0}]}`

	spec, err := ParseSpec([]byte(reproRaw))
	if err != nil {
		t.Fatalf("ParseSpec(repro): %v", err)
	}
	root, stats, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree(repro): %v", err)
	}
	if root.Kind != "V" || root.Divisor != 3 || stats.NodeCount != 1 || stats.LeafCounts["V"] != 1 {
		t.Fatalf("expected root ATree.V 3 with 1 node, got root=%+v stats=%+v", root, stats)
	}
	if _, err := VerifyTree(spec, root); err != nil {
		t.Fatalf("VerifyTree(repro): %v", err)
	}
	leanSrc, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean(repro): %v", err)
	}
	if !strings.Contains(leanSrc, "ATree.V 3") {
		t.Fatalf("expected ATree.V 3 in Lean output")
	}
	leancore.Verify(t, "ForcedMultiplicityV.lean", leanSrc)
	leancore.AssertTamperRejected(t, leanSrc, "ATree.V 3", "ATree.V 5")

	// Negative controls on VerifyTree / checkLeafV:
	initial, ok := propagateBox(spec.Slots, spec.OddOnly)
	if !ok {
		t.Fatal("propagateBox failed")
	}
	// Invalid divisors (composite, 2, 1, 0, non-exceeding prime 5) and nonzero slot.
	for _, bad := range []*TreeNode{
		{Kind: "V", Divisor: 4},
		{Kind: "V", Divisor: 2},
		{Kind: "V", Divisor: 1},
		{Kind: "V", Divisor: 0},
		{Kind: "V", Divisor: 5},
		{Kind: "V", Slot: 1, Divisor: 3},
	} {
		if _, err := VerifyTree(spec, bad); err == nil {
			t.Fatalf("expected VerifyTree to reject %+v", bad)
		}
	}

	// Relaxing slot 0 max_exp to 4 or 0 disables exclusion; partially fixed slot 3 (max_exp=0) yields D==C==2 (must not reject).
	relaxed4 := strings.Replace(reproRaw, `{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":2}`, `{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":4}`, 1)
	relaxedUnbounded := strings.Replace(reproRaw, `{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":2}`, `{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":0}`, 1)
	partialSource := strings.Replace(reproRaw, `{"min_prime":19,"max_prime":19,"min_exp":2,"max_exp":2}`, `{"min_prime":19,"max_prime":19,"min_exp":2,"max_exp":0}`, 1)
	for _, raw := range []string{relaxed4, relaxedUnbounded, partialSource} {
		s, err := ParseSpec([]byte(raw))
		if err != nil {
			t.Fatalf("ParseSpec: %v", err)
		}
		if _, err := VerifyTree(s, &TreeNode{Kind: "V", Divisor: 3}); err == nil {
			t.Fatalf("expected V(3) rejection on relaxed/partial spec: %s", raw)
		}
	}

	// Single-source repeated factor: 17^1 forces 3^2 (sigma(17)=18); only if cap < 2 is it excluded.
	boxRepeated := []SlotBound{
		{MinPrime: 3, MaxPrime: 3, MinExp: 2, MaxExp: 2},
		{MinPrime: 17, MaxPrime: 17, MinExp: 1, MaxExp: 1},
	}
	euler1 := 1
	sRep := Spec{Mode: "odd_perfect", OddOnly: true, EulerSlot: &euler1, MaxNodes: 1}
	// Equality D==C==2 on cap=2 must NOT reject (slot 0 accepts 3 with max_exp=2).
	if checkLeafV(sRep, boxRepeated, 3) {
		t.Fatalf("equality D==C==2 must not reject")
	}
	// When Euler slot rejects 3 (euler_slot=0, 3%4!=1), cap drops to 0 and D=2>0 rejects.
	euler0 := 0
	sRepEuler := Spec{Mode: "odd_perfect", OddOnly: true, EulerSlot: &euler0, MaxNodes: 1}
	if !checkLeafV(sRepEuler, boxRepeated, 3) {
		t.Fatalf("expected Euler-ineligible 3 slot to yield cap=0 and D=2>0")
	}
	_ = initial

	// Other modes must reject V leaves.
	sUnitary, err := ParseSpec([]byte(`{"mode":"unitary_perfect","max_nodes":1,"slots":[{"min_prime":2,"max_prime":2,"min_exp":1,"max_exp":1},{"min_prime":3,"max_prime":3,"min_exp":1,"max_exp":1}]}`))
	if err != nil {
		t.Fatalf("ParseSpec(unitary): %v", err)
	}
	if _, err := VerifyTree(sUnitary, &TreeNode{Kind: "V", Divisor: 3}); err == nil {
		t.Fatalf("expected unitary_perfect to reject V leaf")
	}
}

func TestSuffixGapGLeafOddPerfectAndControls(t *testing.T) {
	// Exact #2033 odd_perfect reproducer: (i, j) = (3, 4), r = 6, 4*6*5^2*13*17^2 = 2,254,200 < 3,000,017.
	const oddRepro = `{"mode":"odd_perfect","odd_only":true,"euler_slot":1,"max_nodes":1,"slots":[` +
		`{"min_prime":3,"max_prime":5,"min_exp":2,"max_exp":2},` +
		`{"min_prime":5,"max_prime":13,"min_exp":1,"max_exp":1},` +
		`{"min_prime":7,"max_prime":17,"min_exp":2,"max_exp":2},` +
		`{"min_prime":19,"max_prime":67,"min_exp":2,"max_exp":0},` +
		`{"min_prime":3000017,"max_prime":0,"min_exp":2,"max_exp":0},` +
		`{"min_prime":3000029,"max_prime":0,"min_exp":2,"max_exp":0},` +
		`{"min_prime":3000047,"max_prime":0,"min_exp":2,"max_exp":0},` +
		`{"min_prime":3000061,"max_prime":0,"min_exp":2,"max_exp":0},` +
		`{"min_prime":3000073,"max_prime":0,"min_exp":2,"max_exp":0},` +
		`{"min_prime":3000077,"max_prime":0,"min_exp":2,"max_exp":0}]}`

	spec, err := ParseSpec([]byte(oddRepro))
	if err != nil {
		t.Fatalf("ParseSpec(oddRepro): %v", err)
	}
	root, stats, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree(oddRepro): %v", err)
	}
	if root.Kind != "G" || root.Slot != 3 || root.Divisor != 4 || stats.NodeCount != 1 || stats.LeafCounts["G"] != 1 {
		t.Fatalf("expected root ATree.G 3 4 with 1 node, got root=%+v stats=%+v", root, stats)
	}
	if _, err := VerifyTree(spec, root); err != nil {
		t.Fatalf("VerifyTree(oddRepro): %v", err)
	}
	leanSrc, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean(oddRepro): %v", err)
	}
	if !strings.Contains(leanSrc, "ATree.G 3 4") {
		t.Fatalf("expected ATree.G 3 4 in Lean output")
	}
	leancore.Verify(t, "SuffixGapOdd.lean", leanSrc)
	leancore.AssertTamperRejected(t, leanSrc, "ATree.G 3 4", "ATree.G 2 4")

	// Negative controls on VerifyTree / checkLeafG:
	for _, bad := range []*TreeNode{
		{Kind: "G", Slot: 2, Divisor: 4},  // slot 3 contributes unbounded exponent
		{Kind: "G", Slot: 4, Divisor: 4},  // i == j
		{Kind: "G", Slot: 5, Divisor: 4},  // i > j
		{Kind: "G", Slot: -1, Divisor: 4}, // i < 0
		{Kind: "G", Slot: 0, Divisor: 0},  // j == 0
		{Kind: "G", Slot: 0, Divisor: 10}, // j == len(box) (empty suffix)
	} {
		if _, err := VerifyTree(spec, bad); err == nil {
			t.Fatalf("expected VerifyTree to reject %+v", bad)
		}
	}

	// Strict boundary m > 4*r*B: (2,2,1,1),(3,0,1,0),(8,0,1,0) has 4*1*2 = 8 == m -> must NOT exclude.
	boundary := Spec{
		Mode:     "odd_perfect",
		OddOnly:  true,
		MaxNodes: 1,
		Slots: []SlotBound{
			{MinPrime: 3, MaxPrime: 3, MinExp: 1, MaxExp: 1},
			{MinPrime: 5, MaxPrime: 0, MinExp: 1, MaxExp: 0},
			{MinPrime: 12, MaxPrime: 0, MinExp: 1, MaxExp: 0},
		},
	}
	if checkLeafG(boundary, boundary.Slots, 1, 2) {
		t.Fatalf("equality 4*r*B == m must not exclude")
	}
	boundary.Slots[2].MinPrime = 13
	if !checkLeafG(boundary, boundary.Slots, 1, 2) {
		t.Fatalf("strict m=13 > 4*1*3=12 must exclude")
	}

	// Other modes (quasi_perfect) must reject G leaves.
	sQuasi, err := ParseSpec([]byte(`{"mode":"quasi_perfect","odd_only":true,"even_exps":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":2,"max_exp":2},{"min_prime":5,"min_exp":2},{"min_prime":101,"min_exp":2}]}`))
	if err != nil {
		t.Fatalf("ParseSpec(quasi): %v", err)
	}
	if _, err := VerifyTree(sQuasi, &TreeNode{Kind: "G", Slot: 1, Divisor: 2}); err == nil {
		t.Fatalf("expected quasi_perfect to reject G leaf")
	}
}

func TestOddPerfectJointMultiplicityLeafJ(t *testing.T) {
	// Root example from m66se/toolset#2043: 10 slots where individual caps at slot 9
	// sum to 26 = A, but slots 7 and 8 share fixed even exponent e=4 and b=1,
	// discounting 1 to give joint bound 25 < 26.
	raw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 6,
		"max_nodes": 1,
		"slots": [
			{"min_prime": 3, "max_prime": 7, "min_exp": 16, "max_exp": 16},
			{"min_prime": 11, "max_prime": 17, "min_exp": 18, "max_exp": 18},
			{"min_prime": 13, "max_prime": 19, "min_exp": 20, "max_exp": 20},
			{"min_prime": 17, "max_prime": 23, "min_exp": 22, "max_exp": 22},
			{"min_prime": 19, "max_prime": 29, "min_exp": 24, "max_exp": 24},
			{"min_prime": 23, "max_prime": 31, "min_exp": 26, "max_exp": 26},
			{"min_prime": 29, "max_prime": 37, "min_exp": 1, "max_exp": 1},
			{"min_prime": 301, "max_prime": 499, "min_exp": 4, "max_exp": 4},
			{"min_prime": 701, "max_prime": 899, "min_exp": 4, "max_exp": 4},
			{"min_prime": 1000001, "max_prime": 1999999, "min_exp": 26, "max_exp": 0}
		]
	}`
	spec, err := ParseSpec([]byte(raw))
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	root, stats, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree: %v", err)
	}
	if root.Kind != "J" || root.Slot != 9 || stats.NodeCount != 1 || stats.LeafCounts["J"] != 1 {
		t.Fatalf("unexpected tree: kind=%s slot=%d nodes=%d leaves=%v", root.Kind, root.Slot, stats.NodeCount, stats.LeafCounts)
	}
	if _, err := VerifyTree(spec, root); err != nil {
		t.Fatalf("VerifyTree(root): %v", err)
	}

	// Lean Core round-trip (standalone + oma + tamper rejection).
	leanSrc, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean(standalone): %v", err)
	}
	leancore.Verify(t, "joint_j.lean", leanSrc)
	leancore.AssertTamperRejected(t, leanSrc,
		"private def rootTree : ATree := (ATree.J 9)",
		"private def rootTree : ATree := (ATree.J 8)",
	)
	leancore.AssertTamperRejected(t, leanSrc,
		"{ p := 1000001, q := 1999999, eMin := 26, eMax := 0 }",
		"{ p := 1000001, q := 1999999, eMin := 25, eMax := 0 }",
	)

	omaSrc, _, err := EmitLean(spec, root, "oma")
	if err != nil {
		t.Fatalf("EmitLean(oma): %v", err)
	}
	leancore.Verify(t, "joint_j_oma.lean", omaSrc)

	// Negative controls on the J witness itself:
	// 1. Out-of-range and changed recipient slot indices.
	for _, badSlot := range []int{-1, 8, 10} {
		if _, err := VerifyTree(spec, &TreeNode{Kind: "J", Slot: badSlot}); err == nil {
			t.Errorf("expected VerifyTree to reject J slot=%d", badSlot)
		}
	}
	// 2. Unused divisor/mid must be zero.
	if _, err := VerifyTree(spec, &TreeNode{Kind: "J", Slot: 9, Divisor: 1}); err == nil {
		t.Errorf("expected VerifyTree to reject J with non-zero divisor")
	}
	if _, err := VerifyTree(spec, &TreeNode{Kind: "J", Slot: 9, Mid: 1}); err == nil {
		t.Errorf("expected VerifyTree to reject J with non-zero mid")
	}
	// 3. Fails closed when a non-recipient source lacks an upper bound.
	// Clear MaxPrime on both slot 8 and slot 9 so propagateBox leaves slot 8 unbounded.
	missingBound := spec
	missingBound.Slots = append([]SlotBound(nil), spec.Slots...)
	missingBound.Slots[8].MaxPrime = 0
	missingBound.Slots[9].MaxPrime = 0
	if _, err := VerifyTree(missingBound, &TreeNode{Kind: "J", Slot: 9}); err == nil {
		t.Errorf("expected VerifyTree to reject J when source MaxPrime=0")
	}
	unprop := append([]SlotBound(nil), spec.Slots...)
	unprop[0].MaxPrime = 0
	if checkLeafJ(spec, unprop, 9) {
		t.Errorf("expected checkLeafJ to fail closed when box[0].MaxPrime=0")
	}
	missingExp := spec
	missingExp.Slots = append([]SlotBound(nil), spec.Slots...)
	missingExp.Slots[0].MaxExp = 0
	if _, err := VerifyTree(missingExp, &TreeNode{Kind: "J", Slot: 9}); err == nil {
		t.Errorf("expected VerifyTree to reject J when source MaxExp=0")
	}
	// 4. Exact boundary min_exp=25 (25 < 25 is false) and reduced min_exp=24 must reject J.
	for _, minExp := range []uint64{25, 24} {
		reducedMin := spec
		reducedMin.Slots = append([]SlotBound(nil), spec.Slots...)
		reducedMin.Slots[9].MinExp = minExp
		if _, err := VerifyTree(reducedMin, &TreeNode{Kind: "J", Slot: 9}); err == nil {
			t.Errorf("expected VerifyTree to reject J when recipient min_exp=%d", minExp)
		}
	}
	// 5. Nonfixed exponent [2, 4] and [4, 6] in slot 7 remove group discount (26 < 26 is false).
	for _, minExp := range []uint64{2, 4} {
		nonFixedExp := spec
		nonFixedExp.Slots = append([]SlotBound(nil), spec.Slots...)
		nonFixedExp.Slots[7].MinExp = minExp
		if minExp == 4 {
			nonFixedExp.Slots[7].MaxExp = 6
		}
		if _, err := VerifyTree(nonFixedExp, &TreeNode{Kind: "J", Slot: 9}); err == nil {
			t.Errorf("expected VerifyTree to reject J when slot 7 has non-fixed exponent [%d,%d]", nonFixedExp.Slots[7].MinExp, nonFixedExp.Slots[7].MaxExp)
		}
	}

	// 6. Boundary checks: e=2 excluded, strict sigma(3^4)=121=11^2 cap.
	e2Spec := Spec{
		Mode:     "odd_perfect",
		OddOnly:  true,
		MaxNodes: 1,
		Slots: []SlotBound{
			{MinPrime: 7, MaxPrime: 7, MinExp: 2, MaxExp: 2},
			{MinPrime: 11, MaxPrime: 11, MinExp: 2, MaxExp: 2},
			{MinPrime: 19, MaxPrime: 19, MinExp: 2, MaxExp: 0},
		},
	}
	if checkLeafJ(e2Spec, e2Spec.Slots, 2) {
		t.Errorf("e=2 must be excluded from joint multiplicity discount (cap=2, not <2)")
	}
	e4Spec := Spec{
		Mode:     "odd_perfect",
		OddOnly:  true,
		MaxNodes: 1,
		Slots: []SlotBound{
			{MinPrime: 3, MaxPrime: 3, MinExp: 4, MaxExp: 4},
			{MinPrime: 5, MaxPrime: 5, MinExp: 4, MaxExp: 4},
			{MinPrime: 11, MaxPrime: 11, MinExp: 4, MaxExp: 0},
		},
	}
	if !checkLeafJ(e4Spec, e4Spec.Slots, 2) {
		t.Errorf("expected e=4 pair (3,5) at 11 to reach joint bound 3 < 4 (sigma(3^4)=121=11^2)")
	}
	e4ExactSpec := e4Spec
	e4ExactSpec.Slots = append([]SlotBound(nil), e4Spec.Slots...)
	e4ExactSpec.Slots[2].MinExp = 3
	if checkLeafJ(e4ExactSpec, e4ExactSpec.Slots, 2) {
		t.Errorf("expected joint bound 3 < 3 to be false")
	}
	// Group size m = 3 (discount m - 1 = 2) in valid odd_perfect spec, verified in Go + Lean:
	// slots [7^4, 11^4, 13^4, 37^{5+}] -> sigma(7^4)=2801, sigma(11^4)=16105, sigma(13^4)=30941,
	// all b=2 for q=37 (37^2=1369 < sigma < 50653=37^3) -> 6 - 2 = 4 < 5.
	m3Raw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 3,
		"max_nodes": 1,
		"slots": [
			{"min_prime": 7, "max_prime": 7, "min_exp": 4, "max_exp": 4},
			{"min_prime": 11, "max_prime": 11, "min_exp": 4, "max_exp": 4},
			{"min_prime": 13, "max_prime": 13, "min_exp": 4, "max_exp": 4},
			{"min_prime": 37, "max_prime": 37, "min_exp": 5, "max_exp": 0}
		]
	}`
	m3Spec, err := ParseSpec([]byte(m3Raw))
	if err != nil {
		t.Fatalf("ParseSpec(m3): %v", err)
	}
	m3Root := &TreeNode{Kind: "J", Slot: 3}
	if _, err := VerifyTree(m3Spec, m3Root); err != nil {
		t.Fatalf("VerifyTree(m3): %v", err)
	}
	m3Lean, _, err := EmitLean(m3Spec, m3Root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean(m3): %v", err)
	}
	leancore.Verify(t, "joint_j_m3.lean", m3Lean)

	// Disjoint group keys: same e=4 with different b (1 vs 2), and different e (4 vs 6) with same b=2, must NOT discount.
	diffBSpec := Spec{
		Mode: "odd_perfect", OddOnly: true, MaxNodes: 1,
		Slots: []SlotBound{
			{MinPrime: 3, MaxPrime: 3, MinExp: 4, MaxExp: 4},
			{MinPrime: 5, MaxPrime: 5, MinExp: 4, MaxExp: 4},
			{MinPrime: 13, MaxPrime: 13, MinExp: 3, MaxExp: 0},
		},
	}
	// q=13: sigma(3^4)=121 (b=1), sigma(5^4)=781 (b=2) -> sum=3, no discount -> 3 < 3 is false.
	if checkLeafJ(diffBSpec, diffBSpec.Slots, 2) {
		t.Errorf("same e=4 with different b=(1,2) must not discount")
	}
	diffESpec := Spec{
		Mode: "odd_perfect", OddOnly: true, MaxNodes: 1,
		Slots: []SlotBound{
			{MinPrime: 5, MaxPrime: 5, MinExp: 4, MaxExp: 4},
			{MinPrime: 3, MaxPrime: 3, MinExp: 6, MaxExp: 6},
			{MinPrime: 13, MaxPrime: 13, MinExp: 4, MaxExp: 0},
		},
	}
	// q=13: sigma(5^4)=781 (b=2), sigma(3^6)=1093 (b=2) -> sum=4, different e -> 4 < 4 is false.
	if checkLeafJ(diffESpec, diffESpec.Slots, 2) {
		t.Errorf("different e=(4,6) with same b=2 must not discount")
	}

	// Ceiling-boundary Lean verification (~1854-bit sigmaPP and capDiv near maxPrimeBound/maxExpBound).
	ceilRaw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 1,
		"max_nodes": 1,
		"slots": [
			{"min_prime": 3, "max_prime": 999999995, "min_exp": 62, "max_exp": 62},
			{"min_prime": 999999997, "max_prime": 999999997, "min_exp": 1, "max_exp": 1},
			{"min_prime": 999999999, "max_prime": 999999999, "min_exp": 62, "max_exp": 0}
		]
	}`
	ceilSpec, err := ParseSpec([]byte(ceilRaw))
	if err != nil {
		t.Fatalf("ParseSpec(ceil): %v", err)
	}
	ceilTree := &TreeNode{Kind: "J", Slot: 2}
	if _, err := VerifyTree(ceilSpec, ceilTree); err != nil {
		t.Fatalf("VerifyTree(ceil): %v", err)
	}
	ceilLean, _, err := EmitLean(ceilSpec, ceilTree, "standalone")
	if err != nil {
		t.Fatalf("EmitLean(ceil): %v", err)
	}
	leancore.Verify(t, "joint_j_ceil.lean", ceilLean)

	// 7. Unsupported modes must reject J leaves.
	for _, rawMode := range []string{
		`{"mode":"quasi_perfect","odd_only":true,"even_exps":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":11,"min_exp":4}]}`,
		`{"mode":"unitary_perfect","odd_only":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":11,"min_exp":4}]}`,
	} {
		ms, err := ParseSpec([]byte(rawMode))
		if err != nil {
			t.Fatalf("ParseSpec(%s): %v", rawMode, err)
		}
		if _, err := VerifyTree(ms, &TreeNode{Kind: "J", Slot: 2}); err == nil {
			t.Errorf("expected mode %s to reject J leaf", ms.Mode)
		}
	}
}

func TestLeafPOrderedPlacement(t *testing.T) {
	// Exact fixture from #2051:
	// fixed 3^2 and 7^2 give sigma = 13 and 3*19.
	// Slots for 3, 13, 19 are [0], [2,3], [2]. Unordered (0,3,2) exists, but no increasing placement.
	fixtureRaw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 3,
		"max_nodes": 10,
		"slots": [
			{"min_prime": 3, "max_prime": 3, "min_exp": 2, "max_exp": 2},
			{"min_prime": 7, "max_prime": 7, "min_exp": 2, "max_exp": 2},
			{"min_prime": 11, "max_prime": 19, "min_exp": 2, "max_exp": 2},
			{"min_prime": 13, "max_prime": 29, "min_exp": 1, "max_exp": 1},
			{"min_prime": 31, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 37, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 41, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 43, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 47, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 53, "max_prime": 0, "min_exp": 2, "max_exp": 2}
		]
	}`
	spec, err := ParseSpec([]byte(fixtureRaw))
	if err != nil {
		t.Fatalf("ParseSpec(fixture): %v", err)
	}
	tree, stats, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree(fixture): %v", err)
	}
	if tree == nil || tree.Kind != "P" || stats.NodeCount != 1 {
		t.Fatalf("expected root P leaf (1 node), got tree=%+v stats=%+v", tree, stats)
	}
	if got := stats.LeafCounts["P"]; got != 1 {
		t.Fatalf("expected LeafCounts[P]=1, got %+v", stats.LeafCounts)
	}
	if len(tree.Primes) != 3 || tree.Primes[0] != 3 || tree.Primes[1] != 13 || tree.Primes[2] != 19 {
		t.Fatalf("expected witness primes [3 13 19], got %v", tree.Primes)
	}
	if _, err := VerifyTree(spec, tree); err != nil {
		t.Fatalf("VerifyTree(fixture): %v", err)
	}
	leanSrc, _, err := EmitLean(spec, tree, "standalone")
	if err != nil {
		t.Fatalf("EmitLean(fixture): %v", err)
	}
	t.Run("lean", func(t *testing.T) {
		leancore.Verify(t, "ordered_p_fixture.lean", leanSrc)
		g := leancore.NewTamperGroup(leanSrc)
		g.AssertRejected(t, "(ATree.P [3, 13, 19])", "(ATree.P [3, 19, 13])")
		g.AssertRejected(t, "(ATree.P [3, 13, 19])", "(ATree.P [3, 13, 13])")
		g.AssertRejected(t, "(ATree.P [3, 13, 19])", "(ATree.P [3, 13, 23])")
		g.AssertRejected(t, "(ATree.P [3, 13, 19])", "(ATree.P [3, 13, 15])")
	})

	// Loosened control: changing slot 4 MinPrime from 31 to 19 allows (0,2,4).
	okRaw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 3,
		"max_nodes": 10,
		"slots": [
			{"min_prime": 3, "max_prime": 3, "min_exp": 2, "max_exp": 2},
			{"min_prime": 7, "max_prime": 7, "min_exp": 2, "max_exp": 2},
			{"min_prime": 11, "max_prime": 19, "min_exp": 2, "max_exp": 2},
			{"min_prime": 13, "max_prime": 29, "min_exp": 1, "max_exp": 1},
			{"min_prime": 19, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 37, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 41, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 43, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 47, "max_prime": 0, "min_exp": 2, "max_exp": 2},
			{"min_prime": 53, "max_prime": 0, "min_exp": 2, "max_exp": 2}
		]
	}`
	okSpec, err := ParseSpec([]byte(okRaw))
	if err != nil {
		t.Fatalf("ParseSpec(ok): %v", err)
	}
	if checkLeafP(okSpec, okSpec.Slots, []uint64{3, 13, 19}) {
		t.Fatalf("expected loosened control to decline P leaf")
	}

	// Negative controls on malformed witnesses and unused fields.
	badNodes := []*TreeNode{
		{Kind: "P", Primes: nil},
		{Kind: "P", Primes: []uint64{3, 19, 13}}, // unsorted
		{Kind: "P", Primes: []uint64{3, 13, 13}}, // duplicate
		{Kind: "P", Primes: []uint64{3, 13, 15}}, // composite
		{Kind: "P", Primes: []uint64{3, 13, 23}}, // no fixed source (zero demand)
		{Kind: "P", Slot: 1, Primes: []uint64{3, 13, 19}},
		{Kind: "P", Divisor: 3, Primes: []uint64{3, 13, 19}},
		{Kind: "L", Primes: []uint64{3}},
		{Kind: "J", Slot: 0, Primes: []uint64{3}},
	}
	for _, node := range badNodes {
		if _, err := VerifyTree(spec, node); err == nil {
			t.Errorf("expected VerifyTree to reject malformed node %+v", node)
		}
	}

	// Repeated valuation demand (combined, never split across slots) and unbounded MaxExp=0.
	// Fixed 3^2 has sigma=13; 29^2 has sigma=13*67.
	// Combined demand for 13 (1 mod 4) is 2.
	repRaw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 3,
		"max_nodes": 1,
		"slots": [
			{"min_prime": 3, "max_prime": 3, "min_exp": 2, "max_exp": 2},
			{"min_prime": 5, "max_prime": 5, "min_exp": 2, "max_exp": 2},
			{"min_prime": 7, "max_prime": 11, "min_exp": 2, "max_exp": 2},
			{"min_prime": 13, "max_prime": 17, "min_exp": 1, "max_exp": 1},
			{"min_prime": 29, "max_prime": 29, "min_exp": 2, "max_exp": 2}
		]
	}`
	repSpec, err := ParseSpec([]byte(repRaw))
	if err != nil {
		t.Fatalf("ParseSpec(rep): %v", err)
	}
	if !checkLeafP(repSpec, repSpec.Slots, []uint64{13}) {
		t.Fatalf("expected combined demand 2 for prime 13 to reject Euler slot with max_exp=1")
	}
	unbBox := append([]SlotBound(nil), repSpec.Slots...)
	unbBox[3].MaxExp = 0 // unbounded exponent accepts combined demand 2
	if checkLeafP(repSpec, unbBox, []uint64{13}) {
		t.Fatalf("expected unbounded max_exp=0 to accept combined demand 2 for prime 13")
	}

	// Unsupported modes must reject P leaves.
	for _, rawMode := range []string{
		`{"mode":"quasi_perfect","odd_only":true,"even_exps":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":11,"min_exp":4}]}`,
		`{"mode":"unitary_perfect","odd_only":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":11,"min_exp":4}]}`,
	} {
		ms, err := ParseSpec([]byte(rawMode))
		if err != nil {
			t.Fatalf("ParseSpec(%s): %v", rawMode, err)
		}
		if _, err := VerifyTree(ms, &TreeNode{Kind: "P", Primes: []uint64{3}}); err == nil {
			t.Errorf("expected mode %s to reject P leaf", ms.Mode)
		}
	}
}

func TestLeafOOrderRestriction(t *testing.T) {
	// Exact fixture from #2055:
	// At slot 9 (Q=1000001, R=1999999, A=26), J caps sum to 33 with no discount,
	// yet order-restricted subsets over H=[5,7,17,19,23,29,31,37] give max cap 25 < 26.
	fixtureRaw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 6,
		"max_nodes": 1,
		"slots": [
			{"min_prime": 3, "max_prime": 7, "min_exp": 16, "max_exp": 16},
			{"min_prime": 11, "max_prime": 17, "min_exp": 18, "max_exp": 18},
			{"min_prime": 13, "max_prime": 19, "min_exp": 22, "max_exp": 22},
			{"min_prime": 17, "max_prime": 23, "min_exp": 28, "max_exp": 28},
			{"min_prime": 19, "max_prime": 29, "min_exp": 30, "max_exp": 30},
			{"min_prime": 23, "max_prime": 31, "min_exp": 36, "max_exp": 36},
			{"min_prime": 29, "max_prime": 37, "min_exp": 1, "max_exp": 1},
			{"min_prime": 301, "max_prime": 499, "min_exp": 4, "max_exp": 4},
			{"min_prime": 701, "max_prime": 899, "min_exp": 6, "max_exp": 6},
			{"min_prime": 1000001, "max_prime": 1999999, "min_exp": 26, "max_exp": 0}
		]
	}`
	spec, err := ParseSpec([]byte(fixtureRaw))
	if err != nil {
		t.Fatalf("ParseSpec(fixture): %v", err)
	}
	// Verify J alone does not fire on slot 9.
	if checkLeafJ(spec, spec.Slots, 9) {
		t.Fatalf("expected J leaf not to fire on #2055 fixture")
	}
	tree, stats, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree(fixture): %v", err)
	}
	if tree == nil || tree.Kind != "O" || tree.Slot != 9 || stats.NodeCount != 1 {
		t.Fatalf("expected root O leaf at slot 9 (1 node), got tree=%+v stats=%+v", tree, stats)
	}
	if stats.LeafCounts["O"] != 1 {
		t.Fatalf("expected LeafCounts[O]=1, got %+v", stats.LeafCounts)
	}
	if _, err := VerifyTree(spec, tree); err != nil {
		t.Fatalf("VerifyTree(fixture): %v", err)
	}
	// Exact H from #2055 must verify.
	exactH := []uint64{5, 7, 17, 19, 23, 29, 31, 37}
	exactTree := &TreeNode{Kind: "O", Slot: 9, Primes: exactH}
	if _, err := VerifyTree(spec, exactTree); err != nil {
		t.Fatalf("VerifyTree(exactH): %v", err)
	}
	leanSrc, _, err := EmitLean(spec, exactTree, "standalone")
	if err != nil {
		t.Fatalf("EmitLean(exactH): %v", err)
	}
	t.Run("lean", func(t *testing.T) {
		leancore.Verify(t, "order_o_fixture.lean", leanSrc)
		g := leancore.NewTamperGroup(leanSrc)
		g.AssertRejected(t, "(ATree.O 9 [5, 7, 17, 19, 23, 29, 31, 37])", "(ATree.O 9 [7, 5, 17, 19, 23, 29, 31, 37])")
		g.AssertRejected(t, "(ATree.O 9 [5, 7, 17, 19, 23, 29, 31, 37])", "(ATree.O 9 [5, 7, 17, 19, 23, 29, 31, 31])")
		g.AssertRejected(t, "(ATree.O 9 [5, 7, 17, 19, 23, 29, 31, 37])", "(ATree.O 9 [5, 7, 17, 19, 23, 29, 31, 35])")
	})

	// Lowering recipient min_exp to 24 must decline (max cap is 25).
	box24 := append([]SlotBound(nil), spec.Slots...)
	box24[9].MinExp = 24
	if checkLeafO(spec, box24, 9, exactH) {
		t.Fatalf("expected min_exp=24 control to decline O leaf")
	}

	// Support mask edge cases: repeated prime factors, partial composite coverage.
	if got := orderSupportMask(9, []uint64{3}); got != 1 {
		t.Fatalf("orderSupportMask(9, [3]) = %d, want 1", got)
	}
	if got := orderSupportMask(15, []uint64{3}); got != 0 {
		t.Fatalf("orderSupportMask(15, [3]) = %d, want 0 (partial coverage)", got)
	}
	if got := orderSupportMask(15, []uint64{3, 5}); got != 3 {
		t.Fatalf("orderSupportMask(15, [3,5]) = %d, want 3", got)
	}

	// Negative controls: invalid H lists, unused divisor, out-of-range slot, unsupported modes.
	badNodes := []*TreeNode{
		{Kind: "O", Slot: 9, Primes: nil},
		{Kind: "O", Slot: 9, Primes: []uint64{2}},                               // even prime
		{Kind: "O", Slot: 9, Primes: []uint64{7, 5}},                            // unsorted
		{Kind: "O", Slot: 9, Primes: []uint64{5, 5}},                            // duplicate
		{Kind: "O", Slot: 9, Primes: []uint64{15}},                              // composite
		{Kind: "O", Slot: 9, Primes: []uint64{3, 5, 7, 11, 13, 17, 19, 23, 29}}, // > 8 primes
		{Kind: "O", Slot: 9, Divisor: 1, Primes: exactH},                        // unused divisor
		{Kind: "O", Slot: 10, Primes: exactH},                                   // bad slot
		{Kind: "O", Slot: 8, Primes: exactH},                                    // slot 9 has unbounded MaxExp
		{Kind: "O", Slot: 9, Primes: []uint64{1000003}},                         // h >= Q
	}
	for _, node := range badNodes {
		if _, err := VerifyTree(spec, node); err == nil {
			t.Errorf("expected VerifyTree to reject malformed O node %+v", node)
		}
	}

	// Variable source exponent must remain unfiltered (not dropped):
	// Using a singleton progression Q=R=1000003 (1000002 = 2*3*166667), H=[5] cannot drop
	// fixed slot 0 (e=16, e+1=17) and drops slot 1 (e=18, e+1=19) only if in H.
	// Here make slot 0 (e=16, e+1=17) variable [14,16] so H=[17] must retain it!
	varBox := append([]SlotBound(nil), spec.Slots...)
	varBox[0].MinExp = 14
	varBox[9].MinPrime = 1000003
	varBox[9].MaxPrime = 1000003 // singleton progression q=1000003, 5/7/17/19/23/29/31/37 do not divide q-1
	varBox[9].MinExp = 32        // with slot 0 retained (cap 2), max cap is 33 >= 32 (if dropped, 31 < 32!)
	if !checkLeafO(spec, spec.Slots, 9, []uint64{17}) && checkLeafO(spec, varBox, 9, []uint64{17}) {
		t.Fatalf("expected variable source exponent to stay unfiltered")
	}
	fixedSing := append([]SlotBound(nil), varBox...)
	fixedSing[0].MinExp = 16 // fixed e=16 (e+1=17) is dropped for subset S={} at q=1000003 -> cap 31 < 32
	if !checkLeafO(spec, fixedSing, 9, []uint64{17}) {
		t.Fatalf("expected fixed source e=16 (e+1=17) to be dropped at singleton q=1000003")
	}
	if checkLeafO(spec, varBox, 9, []uint64{17}) {
		t.Fatalf("expected variable source [14,16] to remain unfiltered at singleton q=1000003")
	}

	// Unsupported modes must reject O leaves.
	for _, rawMode := range []string{
		`{"mode":"quasi_perfect","odd_only":true,"even_exps":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":17,"min_exp":4,"max_exp":4}]}`,
		`{"mode":"unitary_perfect","odd_only":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":17,"min_exp":4,"max_exp":4}]}`,
	} {
		ms, err := ParseSpec([]byte(rawMode))
		if err != nil {
			t.Fatalf("ParseSpec(%s): %v", rawMode, err)
		}
		if _, err := VerifyTree(ms, &TreeNode{Kind: "O", Slot: 2, Primes: []uint64{3}}); err == nil {
			t.Errorf("expected mode %s to reject O leaf", ms.Mode)
		}
	}
}

func TestOddPerfectDirectedCutLeafC(t *testing.T) {
	// Root fixture from m66se/toolset#2059: witness cut is {6, 8, 9}.
	raw := `{
		"mode": "odd_perfect",
		"odd_only": true,
		"euler_slot": 4,
		"max_nodes": 1,
		"slots": [
			{"min_prime": 3, "max_prime": 7, "min_exp": 2, "max_exp": 2},
			{"min_prime": 5, "max_prime": 11, "min_exp": 2, "max_exp": 2},
			{"min_prime": 7, "max_prime": 13, "min_exp": 2, "max_exp": 2},
			{"min_prime": 11, "max_prime": 17, "min_exp": 2, "max_exp": 2},
			{"min_prime": 13, "max_prime": 19, "min_exp": 1, "max_exp": 1},
			{"min_prime": 17, "max_prime": 23, "min_exp": 4, "max_exp": 4},
			{"min_prime": 1543, "max_prime": 1549, "min_exp": 2, "max_exp": 2},
			{"min_prime": 1553, "max_prime": 1651, "min_exp": 4, "max_exp": 4},
			{"min_prime": 1663, "max_prime": 1669, "min_exp": 2, "max_exp": 2},
			{"min_prime": 1753, "max_prime": 1759, "min_exp": 2, "max_exp": 2}
		]
	}`
	spec, err := ParseSpec([]byte(raw))
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	root, stats, err := SearchTree(spec)
	if err != nil {
		t.Fatalf("SearchTree: %v", err)
	}
	if root.Kind != "C" || stats.NodeCount != 1 || stats.LeafCounts["C"] != 1 {
		t.Fatalf("expected 1-node C leaf, got root=%+v stats=%+v", root, stats)
	}
	wantCut := []uint64{6, 8, 9}
	if len(root.Primes) != len(wantCut) {
		t.Fatalf("got cut %v, want %v", root.Primes, wantCut)
	}
	for i := range wantCut {
		if root.Primes[i] != wantCut[i] {
			t.Fatalf("got cut %v, want %v", root.Primes, wantCut)
		}
	}

	// Emit Lean certificate and test tamper rejection when lean is available in CI.
	src, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	if !strings.Contains(src, "ATree.C [6, 8, 9]") {
		t.Fatalf("expected ATree.C [6, 8, 9] in Lean output")
	}
	t.Run("lean", func(t *testing.T) {
		leancore.Verify(t, "DirectedCutC.lean", src)
		leancore.AssertTamperRejected(t, src, "ATree.C [6, 8, 9]", "ATree.C [6, 7, 8, 9]")
		leancore.AssertTamperRejected(t, src, "ATree.C [6, 8, 9]", "ATree.C [6, 8, 8]")
		leancore.AssertTamperRejected(t, src, "ATree.C [6, 8, 9]", "ATree.C []")
	})

	// Widening slot 6 to 1551 (composite, 1551 == 1 mod 10) must eliminate the cut.
	wide := spec
	wide.Slots = append([]SlotBound(nil), spec.Slots...)
	wide.Slots[6].MaxPrime = 1551
	if cut, ok := findDirectedCut(wide, wide.Slots); ok {
		t.Fatalf("expected no directed cut when slot 6 widens to 1551, got %v", cut)
	}
	if _, err := VerifyTree(wide, root); err == nil {
		t.Fatalf("expected VerifyTree to reject cut [6,8,9] when slot 6 widens to 1551")
	}

	// Unbounded target endpoint (MaxPrime=0) must preserve edge from order-restricted source.
	unboundedDst := spec
	unboundedDst.Slots = append([]SlotBound(nil), spec.Slots...)
	unboundedDst.Slots[6].MaxPrime = 0
	if _, err := VerifyTree(unboundedDst, root); err == nil {
		t.Fatalf("expected VerifyTree to reject cut when target slot 6 has unbounded MaxPrime")
	}

	// Variable source exponent on slot 5 must skip order check and preserve edge.
	varSrc := spec
	varSrc.Slots = append([]SlotBound(nil), spec.Slots...)
	varSrc.Slots[5].MinExp = 2
	if _, err := VerifyTree(varSrc, root); err == nil {
		t.Fatalf("expected VerifyTree to reject cut when source slot 5 has variable exponent")
	}

	// Unbounded source prime with fixed even exponent still allows order exclusion.
	unboundedSrc := spec
	unboundedSrc.Slots = append([]SlotBound(nil), spec.Slots...)
	unboundedSrc.Slots[5].MaxPrime = 0
	if !checkLeafC(unboundedSrc, unboundedSrc.Slots, wantCut) {
		t.Fatalf("expected fixed even source slot 5 with MaxPrime=0 to remain excluded by order check")
	}

	// Order check sanity: 3 | sigma(7^2) and 19 | sigma(7^14), plus small-prime sweep.
	if !orderAllowsInterval(2, 3, 3) {
		t.Errorf("expected orderAllowsInterval(2, 3, 3) = true (3 | sigma(7^2))")
	}
	if !orderAllowsInterval(14, 19, 19) {
		t.Errorf("expected orderAllowsInterval(14, 19, 19) = true (19 | sigma(7^14))")
	}
	if orderAllowsInterval(4, 1543, 1549) {
		t.Errorf("expected orderAllowsInterval(4, 1543, 1549) = false")
	}
	if !orderAllowsInterval(4, 1543, 1551) {
		t.Errorf("expected orderAllowsInterval(4, 1543, 1551) = true")
	}
	for _, tc := range []struct{ e, l, h uint64 }{
		{0, 11, 17},
		{3, 11, 17},
		{4, 0, 17},
		{4, 11, 0},
		{4, 17, 11},
		{maxExpBound, 11, 17},
	} {
		if !orderAllowsInterval(tc.e, tc.l, tc.h) {
			t.Errorf("expected invalid/unbounded orderAllowsInterval(%d,%d,%d) to preserve edge", tc.e, tc.l, tc.h)
		}
	}

	// Malformed C nodes must be rejected.
	badNodes := []*TreeNode{
		{Kind: "C", Primes: nil},                                    // empty
		{Kind: "C", Primes: []uint64{0, 1, 2, 3, 4, 5, 6, 7, 8, 9}}, // full set
		{Kind: "C", Primes: []uint64{6, 6, 9}},                      // duplicate
		{Kind: "C", Primes: []uint64{9, 8, 6}},                      // unsorted
		{Kind: "C", Primes: []uint64{6, 8, 10}},                     // out of bounds
		{Kind: "C", Primes: []uint64{7}},                            // has incoming edge (from slot 5)
		{Kind: "C", Slot: 1, Primes: wantCut},                       // unused slot
		{Kind: "C", Divisor: 1, Primes: wantCut},                    // unused divisor
	}
	for _, node := range badNodes {
		if _, err := VerifyTree(spec, node); err == nil {
			t.Errorf("expected VerifyTree to reject malformed C node %+v", node)
		}
	}

	// Unsupported modes must reject C leaves.
	for _, rawMode := range []string{
		`{"mode":"quasi_perfect","odd_only":true,"even_exps":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":17,"min_exp":4,"max_exp":4}]}`,
		`{"mode":"unitary_perfect","odd_only":true,"max_nodes":1,"slots":[{"min_prime":3,"max_prime":3,"min_exp":4,"max_exp":4},{"min_prime":5,"max_prime":5,"min_exp":4,"max_exp":4},{"min_prime":11,"max_prime":17,"min_exp":4,"max_exp":4}]}`,
	} {
		ms, err := ParseSpec([]byte(rawMode))
		if err != nil {
			t.Fatalf("ParseSpec(%s): %v", rawMode, err)
		}
		if _, err := VerifyTree(ms, &TreeNode{Kind: "C", Primes: []uint64{2}}); err == nil {
			t.Errorf("expected mode %s to reject C leaf", ms.Mode)
		}
	}
}
