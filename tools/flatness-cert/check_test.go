package main

import (
	"encoding/json"
	"testing"
)

const example = `{"A":[[]],"b":["-1"],"root":{"kind":"farkas","row":0}}`

func branch(c []string, u [][]string, lo, hi string, low, high []string, children ...slice) node {
	return node{Kind: "branch", C: c, U: u, Lo: &lo, Hi: &hi, Low: low, High: high, Slices: append([]slice{}, children...)}
}

func TestStrip(t *testing.T) {
	for _, c := range [][]string{{"1"}, {"1", "-1"}} {
		a := [][]string{{"1"}, {"-1"}}
		u := [][]string{{"1"}}
		if len(c) == 2 {
			a = [][]string{c, {"-1", "1"}}
			u = [][]string{{"1", "1"}, {"0", "1"}}
		}
		s := spec{a, []string{"2/3", "-1/3"}, branch(c, u, "1", "0", []string{"0", "1", "1"}, []string{"1", "0", "1"})}
		check(t, s, true)
		if len(c) == 2 {
			for _, m := range [][][]string{{{"1", "2"}, {"0", "2"}}, {{"1", "0"}, {"0", "0"}}, {{"1", "0"}, {"0", "1"}}} {
				x := s
				x.Root.U = m
				check(t, x, false)
			}
			s.Root.C = []string{"2", "-2"}
			check(t, s, false)
		}
	}
}

func TestSlices(t *testing.T) {
	leaf := node{Kind: "farkas", Y: []string{"0", "0", "1", "1"}}
	children := []slice{{"0", leaf}, {"1", leaf}}
	n := branch([]string{"1", "0"}, [][]string{{"1", "0"}, {"0", "1"}}, "0", "1", []string{"0", "1", "0", "0", "1"}, []string{"1", "0", "0", "0", "1"}, children...)
	s := spec{[][]string{{"1", "0"}, {"-1", "0"}, {"0", "1"}, {"0", "-1"}}, []string{"1", "0", "0", "-1"}, n}
	if check(t, s, true)["leaves"] != json.Number("2") {
		t.Fatal("leaf count")
	}
	for _, cs := range [][]slice{children[:1], append(children, children[0]), {children[0], children[0]}, {children[0], {"2", leaf}}} {
		s.Root.Slices = cs
		check(t, s, false)
	}
	// Fix a leading coordinate to 0 and lift the two-dimensional proof.
	for i := range s.A {
		s.A[i] = append([]string{"0"}, s.A[i]...)
	}
	s.A = append(s.A, []string{"1", "0", "0"}, []string{"-1", "0", "0"})
	s.B = append(s.B, "0", "0")
	n.Low = []string{"0", "1", "0", "0", "0", "0", "1"}
	n.High = []string{"1", "0", "0", "0", "0", "0", "1"}
	for i := range n.Slices {
		n.Slices[i].Child.Y = []string{"0", "0", "1", "1", "0", "0"}
	}
	s.Root = branch([]string{"1", "0", "0"}, [][]string{{"1", "0", "0"}, {"0", "1", "0"}, {"0", "0", "1"}}, "0", "0", []string{"0", "0", "0", "0", "0", "1", "1"}, []string{"0", "0", "0", "0", "1", "0", "1"}, slice{"0", n})
	check(t, s, true)
}

func TestLeaf(t *testing.T) {
	s := spec{[][]string{{"1"}, {"-1"}}, []string{"0", "-1"}, node{Kind: "farkas", Y: []string{"1", "1"}}}
	check(t, s, true)
	for _, y := range [][]string{{"-1", "1"}, {"0", "1"}, {"0", "0"}, {"2/2", "1"}, {"1"}} {
		s.Root.Y = y
		check(t, s, false)
	}
	s = spec{[][]string{{}}, []string{"-1"}, node{Kind: "farkas", Y: []string{"1"}}}
	check(t, s, true)
	s.Root.Row = ptr(0)
	check(t, s, false)
	s.Root = branch([]string{}, [][]string{}, "1", "0", []string{"1", "0"}, []string{"1", "0"})
	check(t, s, false)
}

// The two slices violate different rows after the change of basis.
// x+y is 0 or 1, but the last two rows require x+y = 1/2.
func TestShiftedSlice(t *testing.T) {
	s := spec{[][]string{{"1", "1"}, {"-1", "-1"}, {"1", "1"}, {"-1", "-1"}}, []string{"1", "0", "1/2", "-1/2"},
		branch([]string{"1", "1"}, [][]string{{"0", "1"}, {"1", "-1"}}, "0", "1", []string{"0", "1", "0", "0", "1"}, []string{"1", "0", "0", "0", "1"},
			slice{"0", node{Kind: "farkas", Y: []string{"0", "0", "0", "1"}}},
			slice{"1", node{Kind: "farkas", Y: []string{"0", "0", "1", "0"}}})}
	check(t, s, true)
	s.Root.Slices[1].Child = s.Root.Slices[0].Child
	check(t, s, false)
	s.Root.Slices[1].Child.Y = []string{"0", "0", "1", "0"}
	s.Root.High[4] = "0"
	check(t, s, false)
}
