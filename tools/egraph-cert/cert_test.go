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
