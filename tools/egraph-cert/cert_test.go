package main

import (
	"bytes"
	"fmt"
	"math/bits"
	"math/rand"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func app(f, x int) node { return node{App: &pair{f, x}} }
func constants(n int) []node {
	ns := make([]node, n)
	for i := range ns {
		ns[i].Name = fmt.Sprint(i)
	}
	return ns
}
func examples() map[string]problem {
	// a,b,f and the two towers f^i(a), f^i(b).
	deep := problem{constants(3), []pair{{0, 1}}, pair{0, 1}}
	for range 40 {
		i := len(deep.Nodes)
		deep.Nodes = append(deep.Nodes, app(2, deep.Goal[0]), app(2, deep.Goal[1]))
		deep.Goal = pair{i, i + 1}
	}
	cycle := problem{constants(2), []pair{{4, 0}, {6, 0}}, pair{2, 0}}
	x := 0
	for range 5 {
		cycle.Nodes = append(cycle.Nodes, app(1, x))
		x = len(cycle.Nodes) - 1
	}
	return map[string]problem{
		"deep": deep, "cycle": cycle,
		"curried": {append(constants(7), app(6, 0), app(6, 1), app(7, 2), app(8, 3), app(9, 4), app(10, 5)), []pair{{0, 1}, {2, 3}, {4, 5}}, pair{11, 12}},
		// a=b, f(b)=c, g(c)=d imply d=g(f(a)).
		"rewrite":        {append(constants(6), app(4, 0), app(4, 1), app(5, 2), app(5, 6)), []pair{{0, 1}, {7, 2}, {8, 3}}, pair{3, 9}},
		"duplicate apps": {append(constants(1), app(0, 0), app(0, 0)), []pair{}, pair{1, 2}},
		"refl":           {constants(1), []pair{}, pair{0, 0}},
		"unused":         {append(constants(3), app(0, 1)), []pair{{1, 0}}, pair{0, 0}},
	}
}
func checked(t *testing.T, c *closure, q pair) certificate {
	t.Helper()
	cert, err := c.prove(q)
	if err != nil {
		t.Fatal(q, err)
	}
	if err := cert.verify(); err != nil {
		t.Fatal(q, cert.Steps, err)
	}
	return cert
}
func TestExamples(t *testing.T) {
	for name, p := range examples() {
		t.Run(name, func(t *testing.T) {
			cert := checked(t, closeTerms(p), p.Goal)
			leancore.Verify(t, "Ground.lean", cert.lean())
		})
	}
}

func TestReroot(t *testing.T) {
	const n = 200
	for _, balanced := range []bool{false, true} {
		p := problem{Nodes: constants(n)}
		for width := 1; width < n; width *= 2 {
			for i := width; i < n; i += 2 * width {
				p.Assumptions = append(p.Assumptions, pair{i - 1, i})
			}
		}
		if !balanced {
			p.Assumptions = nil
			for i := 1; i < n; i++ {
				p.Assumptions = append(p.Assumptions, pair{i - 1, i})
			}
		}
		c := closeTerms(p)
		checked(t, c, pair{n - 1, 0})
		if c.reroots > n*(bits.Len(n)-1) || balanced && c.reroots == 0 {
			t.Fatal(c.reroots)
		}
	}
}

// Saturate a Boolean relation independently of representatives and use lists.
func oracle(p problem) [][]bool {
	eq := make([][]bool, len(p.Nodes))
	for i := range eq {
		eq[i] = make([]bool, len(eq))
		eq[i][i] = true
	}
	for _, a := range p.Assumptions {
		eq[a[0]][a[1]] = true
	}
	for changed := true; changed; {
		changed = false
		for i, u := range p.Nodes {
			for j, v := range p.Nodes {
				if eq[i][j] {
					continue
				}
				f, g := u.App, v.App
				yes := eq[j][i] || f != nil && g != nil && eq[f[0]][g[0]] && eq[f[1]][g[1]]
				for k := range eq {
					yes = yes || eq[i][k] && eq[k][j]
				}
				if yes {
					eq[i][j] = true
					changed = true
				}
			}
		}
	}
	return eq
}

func TestRandom(t *testing.T) {
	r := rand.New(rand.NewSource(99))
	for trial := range 100 {
		p := problem{Nodes: constants(3)}
		for i := 3; i < 14; i++ {
			p.Nodes = append(p.Nodes, app(r.Intn(i), r.Intn(i)))
		}
		for range r.Intn(15) {
			p.Assumptions = append(p.Assumptions, pair{r.Intn(14), r.Intn(14)})
		}
		c := closeTerms(p)
		for i, row := range oracle(p) {
			for j, want := range row {
				if got := c.rep[i] == c.rep[j]; got != want {
					t.Fatalf("trial %d (%d,%d) got %v", trial, i, j, got)
				}
				if want {
					checked(t, c, pair{i, j})
				}
			}
		}
	}
}

func TestInvalidProof(t *testing.T) {
	p := problem{append(constants(2), app(0, 0), app(0, 1)), []pair{{0, 1}}, pair{0, 1}}
	for _, s := range []step{
		{"Refl": {-1}}, {"Refl": {4}}, {"Assump": {-1}}, {"Assump": {1}},
		{"Symm": {1}}, {"Symm": {-1}}, {"Trans": {0, 0}}, {"Trans": {1, 0}}, {"Trans": {0, -1}},
		{"Cong": {0, 1, 0, 0}}, {"Cong": {2, 3, 0, 0}}, {"Cong": {2, 4, 0, 0}}, {"Cong": {2, 3, 1, 0}}, {"Cong": {2, 3, 0, -1}},
		{"Bad": {0}}, {"Refl": {}}, {"Assump": {0, 0}}, {"Symm": {0}, "Refl": {0}},
	} {
		// Unreachable bad steps must also fail.
		c := certificate{p, []step{{"Assump": {0}}, s}, 0}
		if c.verify() == nil {
			t.Error(s)
		}
	}
	c := certificate{p, []step{{"Assump": {0}}, {"Symm": {0}}}, 1}
	for _, root := range []int{-1, 1, 2} {
		c.Root = root
		if c.verify() == nil {
			t.Error(root)
		}
	}
	c.Root = 1
	c.Goal = pair{1, 0}
	if err := c.verify(); err != nil {
		t.Fatal(err)
	}
}

func TestCLI(t *testing.T) {
	const input = `{"nodes":[{"const":"a"},{"const":"b"},{"app":[0,0]},{"app":[0,1]}],"assumptions":[[0,1]],"goal":[2,3]}`
	var out bytes.Buffer
	if err := run(nil, strings.NewReader(input), &out); err != nil {
		t.Fatal(err)
	}
	proof := out.String()
	var emitted bytes.Buffer
	if err := run([]string{"-emit-lean"}, strings.NewReader(input), &emitted); err != nil {
		t.Fatal(err)
	}
	leancore.Verify(t, "CLI.lean", emitted.String())
	verify := []string{"-mode", "verify"}
	if err := run(verify, strings.NewReader(proof), &out); err != nil {
		t.Fatal(err)
	}
	for _, change := range [][2]string{
		{`"root":`, `"root":0,"root":`}, {`"root"`, `"Root"`}, {`"root"`, `"extra":0,"root"`},
		{`"Cong"`, `"cong"`}, {`"const":"a"`, `"const":"b"`}, {`"const":"a"`, `"const":"a","unknown":0`},
		{"[0,0]", "[0,0,0]"}, {"[0,0]", "[0]"}, {"[0,0]", "[2,0]"}, {"[0,0]", "[0,-1]"},
		{"[0,1]", "[null,1]"}, {"[0,1]", "[true,1]"}, {"[0,1]", "[0,4]"}, {"[0,1]", "[0,1.0]"},
		{"[[0,1]]", "[[0,4]]"}, {"[[0,1]]", "[[-1,0]]"}, {"[0,0]", "[0,2]"},
		{"[2,3]", "[3,2]"}, {"[2,3]", "[2,4]"}, {"[2,3]", "[2,9999999999999999999999]"},
	} {
		bad := strings.Replace(proof, change[0], change[1], 1)
		if bad == proof || run(verify, strings.NewReader(bad), &out) == nil {
			t.Error(change)
		}
	}
	if run(nil, strings.NewReader(strings.Replace(input, "[[0,1]]", "[]", 1)), &out) == nil {
		t.Fatal("unentailed goal")
	}
}

func comm(op, x, y int) node   { return node{Comm: []int{op, x, y}} }
func ac(op int, x ...int) node { return node{AC: &acTerm{op, x}} }

func TestPermutationForest(t *testing.T) {
	// Two initial pairs rotate by three-cycles. Equating 0 and 3 joins
	// the pairs through a non-root and then triggers binary congruence.
	p := problem{append(constants(4),
		ac(0, 0, 1, 2), ac(0, 2, 0, 1), ac(0, 1, 2, 3), ac(0, 3, 1, 2),
		comm(0, 4, 5), comm(0, 7, 6)), []pair{{0, 3}}, pair{8, 9}}
	c := closeTerms(p)
	if c.reroots == 0 {
		t.Fatal("expected a reversed AC edge")
	}
	for i := 4; i < 8; i++ {
		for j := 4; j < 8; j++ {
			checked(t, c, pair{i, j})
		}
	}
	checked(t, c, p.Goal)
	checked(t, c, pair{9, 8})
	// Third collision attaches a singleton to a larger witness tree.
	p.Nodes = append(p.Nodes, ac(0, 1, 2, 0))
	checked(t, closeTerms(p), pair{10, 4})
}

func TestSeparateHeads(t *testing.T) {
	p := problem{Nodes: append(constants(3), comm(0, 0, 1), comm(1, 0, 1), ac(0, 0, 1), ac(1, 0, 1), app(0, 1), app(1, 0),
		comm(0, 1, 2), comm(0, 0, 9), comm(0, 3, 2), ac(0, 0, 0, 1), ac(0, 0, 1, 1))}
	c := closeTerms(p)
	for i := range p.Nodes {
		for j := 0; j < i; j++ {
			if c.rep[i] == c.rep[j] {
				t.Fatalf("unexpected equality %d = %d", i, j)
			}
		}
	}
}

// Enumerate bijections directly, without sorting or representatives.
func matches(eq [][]bool, x, y []int, used int) bool {
	if len(x) == 0 {
		return true
	}
	for j, b := range y {
		if used&(1<<j) == 0 && eq[x[0]][b] && matches(eq, x[1:], y, used|1<<j) {
			return true
		}
	}
	return false
}

func mixedOracle(p problem) [][]bool {
	for {
		eq := oracle(p) // saturate equivalence and ordered applications
		changed := false
		for i, u := range p.Nodes {
			for j, v := range p.Nodes[:i] {
				if eq[i][j] {
					continue
				}
				var yes bool
				if u.Comm != nil && v.Comm != nil && u.Comm[0] == v.Comm[0] {
					yes = matches(eq, u.Comm[1:], v.Comm[1:], 0)
				}
				if a, b := u.AC, v.AC; a != nil && b != nil && a.Op == b.Op && len(a.Children) == len(b.Children) {
					yes = matches(eq, a.Children, b.Children, 0)
				}
				if yes {
					p.Assumptions = append(p.Assumptions, pair{i, j})
					changed = true
				}
			}
		}
		if !changed {
			return eq
		}
	}
}

func TestMixedOracle(t *testing.T) {
	r := rand.New(rand.NewSource(2786))
	for trial := range 100 {
		p := problem{Nodes: constants(3)}
		for i := 3; i < 16; i++ {
			op := r.Intn(2)
			var n node
			switch r.Intn(3) {
			case 0:
				n = app(r.Intn(i), r.Intn(i))
			case 1:
				n = comm(op, r.Intn(i), r.Intn(i))
			default:
				x := make([]int, 2+r.Intn(3))
				for j := range x {
					for {
						x[j] = r.Intn(i)
						if a := p.Nodes[x[j]].AC; a == nil || a.Op != op {
							break
						}
					}
				}
				n = ac(op, x...)
			}
			p.Nodes = append(p.Nodes, n)
		}
		for range r.Intn(17) {
			p.Assumptions = append(p.Assumptions, pair{r.Intn(16), r.Intn(16)})
		}
		c := closeTerms(p)
		for i, row := range mixedOracle(p) {
			for j, want := range row {
				if (c.rep[i] == c.rep[j]) != want {
					t.Fatalf("trial %d pair %d,%d want %v", trial, i, j, want)
				}
				if want {
					checked(t, c, pair{i, j})
				}
			}
		}
	}
}

func TestExtendedCLI(t *testing.T) {
	const legacy = `{"nodes":[{"const":"a"}],"assumptions":[],"goal":[0,0]}`
	zero := `{"comm_ops":0,"ac_ops":0,` + legacy[1:]
	const mixed = `{"comm_ops":1,"ac_ops":2,"nodes":[{"const":"a"},{"const":"b"},{"const":"c"},{"ac":[0,[0,0,1]]},{"ac":[0,[1,2,2]]},{"comm":[0,3,0]},{"comm":[0,2,4]},{"ac":[1,[3,5]]},{"ac":[1,[6,4]]}],"assumptions":[[0,2]],"goal":[7,8]}`
	for _, input := range []string{legacy, zero, mixed} {
		var out bytes.Buffer
		if err := run(nil, strings.NewReader(input), &out); err != nil {
			t.Fatal(err)
		}
		proof := out.String()
		if input == legacy && strings.Contains(proof, "_ops") {
			t.Fatal(proof)
		}
		if input == zero && !strings.Contains(proof, `"comm_ops":0,"ac_ops":0`) {
			t.Fatal(proof)
		}
		if input == mixed && (!strings.Contains(proof, `"ACPerm":[3,4,1,2,0,`) || !strings.Contains(proof, `"Comm"`)) {
			t.Fatal(proof)
		}
		out.Reset()
		if err := run([]string{"-mode", "verify"}, strings.NewReader(proof), &out); err != nil {
			t.Fatal(err)
		}
		if input != legacy {
			out.Reset()
			if err := run([]string{"-emit-lean"}, strings.NewReader(input), &out); err == nil || !strings.Contains(err.Error(), "legacy") || out.Len() != 0 {
				t.Fatal(err, out.String())
			}
		}
	}
}

func TestInvalidExtendedJSON(t *testing.T) {
	const counts = `"comm_ops":1,"ac_ops":1`
	const base = `{"nodes":[{"const":"a"},{"comm":[0,0,0]},{"ac":[0,[0,1]]}],"assumptions":[],"goal":[0,0],` + counts + `}`
	var out bytes.Buffer
	if err := run(nil, strings.NewReader(base), &out); err != nil {
		t.Fatal(err)
	}
	reject := func(input string, args ...string) {
		t.Helper()
		out.Reset()
		if err := run(args, strings.NewReader(input), &out); err == nil || out.Len() != 0 {
			t.Error(input)
		}
	}
	reject(strings.Replace(base, ","+counts, "", 1))
	for _, bad := range []string{
		`"comm_ops":1`, `"ac_ops":1`, `"comm_ops":-1,"ac_ops":1`, `"comm_ops":1,"ac_ops":-1`,
		`"comm_ops":1.0,"ac_ops":1`, `"comm_ops":1,"ac_ops":null`, counts + `,"extra":0`, counts + `,"comm_ops":1`, counts + `,"ac_ops":1`,
	} {
		reject(strings.Replace(base, counts, bad, 1))
	}
	for _, bad := range []string{
		`"comm":[0,0]`, `"comm":[0,0,0,0]`, `"comm":[1,0,0]`, `"comm":[0,-1,0]`, `"comm":[0,0,2]`,
		`"ac":[0]`, `"ac":[0,[0,1],0]`, `"ac":[1,[0,1]]`, `"ac":[-1,[0,1]]`, `"ac":[0,[]]`, `"ac":[0,[0]]`,
		`"ac":[0,[0,2]]`, `"ac":[0,[0,-1]]`, `"ac":[0,[0,null]]`, `"ac":[0,[0,1.0]]`,
		`"ac":[0,[0,1]],"ac":[0,[0,1]]`, `"AC":[0,[0,1]]`, `"ac":[0,[0,1]]},{"ac":[0,[2,0]]`,
	} {
		reject(strings.Replace(base, `"ac":[0,[0,1]]`, bad, 1))
	}
	// Invalid unused steps must fail even with a valid root.
	for _, bad := range []string{`"Comm":[1,1,0,1,0,null]`, `"Comm":[1,1,0,1,0,0.0]`, `"Comm":[1,1,0,1,0,0],"Comm":[1,1,0,1,0,0]`, `"acperm":[1,1,0,1,0,0]`} {
		reject(strings.TrimSuffix(base, "}")+`,"proof_steps":[{"Refl":[0]},{`+bad+`}],"root":0}`, "-mode", "verify")
	}
}

func TestInvalidPermutationProof(t *testing.T) {
	p := problem{Nodes: append(constants(2), comm(0, 0, 0), comm(1, 0, 0), ac(0, 0, 0), ac(1, 0, 0), ac(0, 0, 0, 0), ac(0, 0, 1))}
	prev := []pair{{0, 0}, {1, 1}, {0, 1}}
	for rule, u := range map[string]int{"Comm": 2, "ACPerm": 4} {
		if q, ok := p.infer(step{rule: {u, u, 1, 0, 0, 0}}, prev); !ok || q != (pair{u, u}) {
			t.Fatal(rule)
		}
		for _, args := range [][]int{
			{}, {u}, {u, u, 0, 0, 0, 0}, {u, u, 0, 2, 0, 0}, {u, u, -1, 0, 0, 0}, {u, u, 0, 1, 0}, {u, u, 0, 1, 0, 0, 0},
			{u, u, 0, 1, 1, 0}, {u, u, 0, 1, 0, 3}, {u, u, 0, 1, 4, 0}, {u, u, 0, 1, -1, 0},
			{u, u + 1, 0, 1, 0, 0}, {u, 6 - u, 0, 1, 0, 0}, {6 - u, 6 - u, 0, 1, 0, 0}, {u, 8, 0, 1, 0, 0},
		} {
			if _, ok := p.infer(step{rule: args}, prev); ok {
				t.Error(rule, args)
			}
		}
	}
	for _, args := range [][]int{{4, 6, 0, 1, 0, 0}, {6, 6, 0, 1, 1, 0, 0, 0}, {6, 6, 0, 1, 3, 0, 0, 0}, {6, 6, 0, 1, 0, 0}, {7, 4, 0, 1, 0, 2}} {
		if _, ok := p.infer(step{"ACPerm": args}, prev); ok {
			t.Error(args)
		}
	}
}
