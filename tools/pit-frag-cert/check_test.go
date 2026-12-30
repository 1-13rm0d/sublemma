package main

import (
	"math/big"
	"testing"
)

const example = `{"mode":"sparse_hitting_set","num_vars":1,"max_terms":1,"terms":[],"claim":"zero"}`

func fieldSpec(p, b int) spec {
	return spec{Mode: "extension_field", N: 1, P: &p, R: ptr(2), Degree: ptr(p), Mod: []int{b, 0, 1}, Point: [][]int{{0, 1}}, Poly: []term[int]{{1, []int{p}}, {p - 1, []int{1}}}}
}

func TestField(t *testing.T) {
	for p, b := range map[int]int{3: 1, 5: 2, 7: 1} {
		s := fieldSpec(p, b)
		check(t, s, true)
		s.Point = [][]int{{2, 0}}
		check(t, s, false)
	}
	for _, mut := range []func(*spec){
		func(s *spec) { s.P = ptr(4) }, func(s *spec) { s.Mod[0] = 2 }, func(s *spec) { s.Mod[2] = 2 },
		func(s *spec) { s.Degree = ptr(9) }, func(s *spec) { s.Degree = ptr(2) }, func(s *spec) { s.Point[0][1] = 3 },
		func(s *spec) { s.Poly[1] = s.Poly[0] }, func(s *spec) { s.Poly[1].C = 0 }, func(s *spec) { s.Max = ptr(1) },
	} {
		s := fieldSpec(3, 1)
		mut(&s)
		check(t, s, false)
	}
	// T^4+T over F2 splits into distinct factors of degrees 1,1,2.
	if (field{2, []int{0, 1, 0, 0, 1}}).irreducible() {
		t.Fatal("missing gcd test")
	}
	s := fieldSpec(3, 1)
	s.N = 2
	s.Point = append(s.Point, []int{1, 0})
	s.Poly = []term[int]{{1, []int{1, 1}}}
	check(t, s, true)
	s.R = ptr(1)
	s.Mod = []int{0, 1}
	s.Point = [][]int{{1}, {2}}
	s.Degree = ptr(2)
	check(t, s, true)
}

func TestSparse(t *testing.T) {
	s := spec{Mode: "sparse_hitting_set", N: 1, Max: ptr(4), Claim: ptr("nonzero"), Terms: []term[string]{{"1", []int{3}}, {"-7", []int{2}}, {"14", []int{1}}, {"-8", []int{0}}}}
	if evaluate(map[int]*big.Rat{3: big.NewRat(1, 1), 2: big.NewRat(-7, 1), 1: big.NewRat(14, 1), 0: big.NewRat(-8, 1)}, 3).RatString() != "168" {
		t.Fatal("wrong value")
	}
	for k := -1; k <= 4; k++ {
		s.Hit = &k
		check(t, s, k == 3)
	}
	s.Claim = ptr("zero")
	s.Hit = nil
	check(t, s, false)
	s.Max = ptr(3)
	check(t, s, false)
	s.N = 3
	s.Terms = []term[string]{{"1", []int{4, 0, 0}}, {"-1", []int{0, 1, 0}}, {"2", []int{0, 0, 3}}}
	s.Claim = ptr("nonzero")
	s.Hit = ptr(1)
	check(t, s, false)
	s.Base = ptr(4)
	check(t, s, false)
	s.Base = ptr(5)
	check(t, s, true)
	s.Terms[2].C = "2/4"
	check(t, s, false)
	s.Terms[2].C = "1/2"
	check(t, s, true)
	s.Terms[2] = s.Terms[0]
	check(t, s, false)
}

func TestDegreeLimit(t *testing.T) {
	s := spec{Mode: "sparse_hitting_set", N: 2, Base: ptr(4096), Max: ptr(2), Claim: ptr("nonzero"), Hit: ptr(1), Terms: []term[string]{{"1", []int{0, 1}}}}
	check(t, s, true)
	s.Terms[0].E[0] = 1
	check(t, s, false)
	s.Terms[0].E[0] = -1
	check(t, s, false)
}
