package main

import (
	"strconv"
	"testing"
)

const example = `{"axioms":[{"a":{},"b":"-1"}],"nodes":[{"kind":"ax","ax":{"a":{"1":"0"},"b":"-1"}}]}`

func ax(l line) node     { return node{Kind: "ax", Ax: &l} }
func comb(i, j int) node { return node{Kind: "comb", J1: &i, J2: &j, M1: ptr("1"), M2: ptr("1")} }
func div(i, d int) node  { return node{Kind: "div", J: &i, Div: ptr(strconv.Itoa(d))} }
func TestFloor(t *testing.T) {
	a := line{map[string]string{"1": "2"}, "-3"}
	b := line{map[string]string{"1": "-1"}, "1"}
	// Only floor(-3/2)=-2 yields a contradiction with -x <= 1.
	good := []node{ax(a), ax(b), div(0, 2), comb(2, 1)}
	test := func(ns []node, ok bool) { t.Helper(); check(t, spec{[]line{a, b}, ns}, ok) }
	test(good, true)
	for _, n := range []node{div(0, 3), div(0, 0), div(0, -1), div(-1, 2), div(2, 2), div(9, 2)} {
		test([]node{ax(a), ax(b), n, comb(2, 1)}, false)
	}
	for _, ns := range [][]node{{}, {ax(a)}, {ax(line{map[string]string{}, "-1"})}, {ax(a), div(0, 2), comb(1, 1), ax(b), comb(2, 3), comb(4, 3)}, append(good, div(2, 1), comb(4, 1))} {
		test(ns, false)
	}
	for _, m := range []string{"-1", "01", "-0"} {
		n := comb(2, 1)
		n.M2 = &m
		test(append(good[:3:3], n), false)
	}
}

func TestPHP(t *testing.T) {
	for holes := 1; holes <= 3; holes++ {
		var s spec
		add := func(n node) int {
			s.Nodes = append(s.Nodes, n)
			if n.Ax != nil {
				s.Axioms = append(s.Axioms, *n.Ax)
			}
			return len(s.Nodes) - 1
		}
		sum := func(ids []int) int {
			v := ids[0]
			for _, j := range ids[1:] {
				v = add(comb(v, j))
			}
			return v
		}
		id := func(i, h int) string { return strconv.Itoa(1 + i*holes + h) }
		var all, pigeons []int
		for i := 0; i <= holes; i++ {
			pigeons = append(pigeons, i)
			a := map[string]string{}
			for h := 0; h < holes; h++ {
				a[id(i, h)] = "-1"
			}
			all = append(all, add(ax(line{a, "-1"})))
		}
		// Sum all size k-1 exclusions. Each variable occurs k-1 times.
		var capacity func(int, []int) int
		capacity = func(h int, ps []int) int {
			if len(ps) == 2 {
				return add(ax(line{map[string]string{id(ps[0], h): "1", id(ps[1], h): "1"}, "1"}))
			}
			var parts []int
			for i := range ps {
				parts = append(parts, capacity(h, append(ps[:i:i], ps[i+1:]...)))
			}
			return add(div(sum(parts), len(ps)-1))
		}
		for h := 0; h < holes; h++ {
			all = append(all, capacity(h, pigeons))
		}
		sum(all)
		check(t, s, true)
	}
}

func TestReuse(t *testing.T) {
	a := line{map[string]string{}, "-1"}
	s := spec{[]line{a}, []node{ax(a), comb(0, 0)}}
	check(t, s, true)
	s.Nodes = append(s.Nodes, comb(1, 1))
	check(t, s, false)
	s.Nodes[2] = comb(0, 1)
	check(t, s, true)
	s.Nodes = append(s.Nodes, div(1, 1))
	check(t, s, false)
}
