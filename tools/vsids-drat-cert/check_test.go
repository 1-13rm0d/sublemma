package main

import (
	"encoding/json"
	"fmt"
	"testing"
)

const example = `{"clauses":[[1,2],[-1],[-2]],"steps":[{"kind":"rup","clause":[]}],"allow_extensions":false}`

func rup(c ...int) step        { return step{"rup", append([]int{}, c...), nil} }
func rat(p int, c ...int) step { return step{"rat", append([]int{}, c...), &p} }
func TestCook(t *testing.T) {
	s := spec{Clauses: [][]int{{1, 2}, {3, 4}, {5, 6}, {-1, -3}, {-1, -5}, {-3, -5}, {-2, -4}, {-2, -6}, {-4, -6}}, Allow: true}
	// y_i iff a_i or (b_i and a_3).
	for i, y := range []int{7, 8} {
		a, b := 2*i+1, 2*i+2
		s.Steps = append(s.Steps, rat(-y, -y, a, b), rat(-y, -y, a, 5), rat(y, y, -a), rat(y, y, -b, -5))
	}
	s.Steps = append(s.Steps, rup(-7, -3), rup(-8, -1), rup(-7, -8), rup(7), rup(8), rup())
	r := check(t, s, true)
	if r["proof_class"] != "rat_with_extensions" || r["rat_extension_steps"] != json.Number("8") || r["rup_steps"] != json.Number("6") || fmt.Sprint(r["extension_vars_used"]) != "[7 8]" {
		t.Fatal(r)
	}
	s.Extensions = []int{8, 7}
	check(t, s, true)
	for _, vs := range [][]int{{7}, {7, 7}, {7, 8, 9}, {1, 7, 8}} {
		s.Extensions = vs
		check(t, s, false)
	}
	s.Extensions = nil
	s.Allow = false
	check(t, s, false)
}

func TestSteps(t *testing.T) {
	s := spec{Clauses: [][]int{{1}, {-1}, {2, 3}}, Steps: []step{rup()}}
	if check(t, s, true)["proof_class"] != "pure_rup" {
		t.Fatal()
	}
	s.Steps = []step{rat(2, 2), {"del", []int{3, 2}, nil}, rup()}
	if check(t, s, true)["proof_class"] != "rat_no_extensions" {
		t.Fatal()
	}
	for _, st := range []step{rat(1, 2), rat(1), rup(4), rup(0), rup(1, 1), rat(2, 2, -2), {"del", []int{2}, nil}} {
		s.Steps = []step{st, rup()}
		check(t, s, false)
	}
	// A tautological D containing both pivot signs is forbidden even on UNSAT input.
	s.Clauses = append(s.Clauses, []int{-2, 2})
	s.Steps = []step{rat(2, 2), rup()}
	check(t, s, false)
	// No initial unit conflict. Adding 1 would make the four binary clauses propagate.
	s.Clauses = [][]int{{1, 2}, {1, -2}, {-1, 2}, {-1, -2}, {-3}}
	for _, steps := range [][]step{{rup(1)}, {rup()}, {rup(3), rup()}, {rat(3, 3), rup()}} {
		s.Steps = steps
		check(t, s, false)
	}
	s.Steps = []step{rup(1), rup()}
	check(t, s, true)
}

func TestActiveDatabase(t *testing.T) {
	// Deletion removes one copy, so the second unit remains available.
	s := spec{Clauses: [][]int{{1}, {1}, {-1}}, Steps: []step{{"del", []int{1}, nil}, rup()}}
	check(t, s, true)
	s.Clauses = s.Clauses[1:]
	check(t, s, false)
	s.Steps = []step{rup(7), rup()}
	check(t, s, false)
	s.Allow = true
	check(t, s, true)
	// Resolving on 1 gives a tautology with the first partner but an
	// unprovable unit with the second. Both must be considered.
	db := database{[][]int{{-1, -2}, {-1}}, 1000}
	if db.rat([]int{1, 2}, 1) {
		t.Fatal("missed second resolvent")
	}
	db.clauses = db.clauses[:1]
	if !db.rat([]int{1, 2}, 1) {
		t.Fatal("tautological resolvent")
	}
}
