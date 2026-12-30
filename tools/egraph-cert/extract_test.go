package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"math/rand"
	"slices"
	"strings"
	"testing"
)

// Build bottom-up, retaining all classes and introducing one node at a time.
func (d *decomposition) path(prefix string, vertices []string, temporary []enode) string {
	b := niceBag{prefix, "leaf", []string{}, []string{}, ""}
	d.Bags = append(d.Bags, b)
	step := func(kind, v string, bag []string) {
		b = niceBag{fmt.Sprint(prefix, len(d.Bags)), kind, bag, []string{b.ID}, v}
		d.Bags = append(d.Bags, b)
	}
	for _, v := range vertices {
		step("intro", v, append(slices.Clone(b.Bag), v))
	}
	for _, u := range temporary {
		step("intro", u.ID, append(slices.Clone(vertices), u.ID))
		step("forget", u.ID, vertices)
	}
	return b.ID
}
func pathProblem(classes []string, nodes []enode) extractionProblem {
	p := extractionProblem{Classes: classes, Nodes: nodes, Root: classes[0]}
	p.TD.Root = p.TD.path("b", classes, nodes)
	return p
}
func sharedProblem() extractionProblem {
	return pathProblem([]string{"R", "A", "B", "S"}, []enode{
		{"n_shared", "R", []string{"A", "B"}, "1"}, {"n_alt", "R", []string{}, "6"},
		{"n_a", "A", []string{"S"}, "1"}, {"n_b", "B", []string{"S"}, "1"}, {"n_s", "S", []string{}, "2"},
	})
}
func cycleProblem() extractionProblem {
	return pathProblem([]string{"R", "A"}, []enode{
		{"n_ra", "R", []string{"A"}, "1"}, {"n_ar", "A", []string{"R"}, "1"}, {"n_base", "R", []string{}, "10"},
	})
}
func joined(p extractionProblem, bag []string, left, right []enode) extractionProblem {
	d := decomposition{Root: "join"}
	a := d.path("l", bag, left)
	b := d.path("r", bag, right)
	d.Bags = append(d.Bags, niceBag{"join", "join", bag, []string{a, b}, ""})
	p.TD = d
	return p
}
func joinProblem() extractionProblem {
	p := pathProblem([]string{"R", "A", "B"}, []enode{
		{"shared", "R", []string{"A", "B"}, "1"}, {"a", "A", []string{}, "3/2"}, {"b", "B", []string{}, "5/2"},
	})
	return joined(p, []string{"shared", "R", "A", "B"}, p.Nodes[1:2], p.Nodes[2:])
}

// Independent subset oracle: repeatedly resolve nodes whose children
// have already been built. Enumerating one provider per class suffices.
func bruteExtraction(p extractionProblem) string {
	var best *big.Rat
masks:
	for mask := 1; mask < 1<<len(p.Nodes); mask++ {
		pending := map[string]enode{}
		sum := new(big.Rat)
		for i, u := range p.Nodes {
			if mask&(1<<i) == 0 {
				continue
			}
			if _, dup := pending[u.Class]; dup {
				continue masks
			}
			pending[u.Class] = u
			r, _ := rational(u.Cost)
			sum.Add(sum, r)
		}
		if _, ok := pending[p.Root]; !ok {
			continue
		}
		built := map[string]bool{}
		for len(pending) > 0 {
			before := len(pending)
			for c, u := range pending {
				if !slices.ContainsFunc(u.Children, func(v string) bool { return !built[v] }) {
					built[c] = true
					delete(pending, c)
				}
			}
			if len(pending) == before {
				continue masks
			}
		}
		if best == nil || best.Cmp(sum) > 0 {
			best = sum
		}
	}
	if best == nil {
		return ""
	}
	return best.RatString()
}

func checkOracle(t *testing.T, p extractionProblem) extractionCert {
	t.Helper()
	want := bruteExtraction(p)
	c, err := p.extract(true)
	if want == "" {
		if err == nil || err.Error() != "no feasible extraction" {
			t.Fatalf("expected infeasible: %v %v", c, err)
		}
		return c
	}
	if err != nil || c.Total != want || c.verifyExtraction() != nil {
		t.Fatalf("want %s got %+v, %v", want, c, err)
	}
	return c
}

func TestFrontier65(t *testing.T) {
	for _, tc := range []struct {
		p    extractionProblem
		cost string
		ids  []string
	}{
		{sharedProblem(), "5", []string{"n_a", "n_b", "n_s", "n_shared"}},
		{cycleProblem(), "10", []string{"n_base"}},
		{joinProblem(), "5", []string{"a", "b", "shared"}},
	} {
		c := checkOracle(t, tc.p)
		if c.Total != tc.cost || !slices.Equal(c.Selected, tc.ids) {
			t.Fatal(c)
		}
	}
	p := sharedProblem()
	var tree func(string) *big.Rat
	tree = func(v string) *big.Rat {
		var best *big.Rat
		for _, u := range p.Nodes {
			if u.Class != v {
				continue
			}
			r, _ := rational(u.Cost)
			for _, child := range u.Children {
				r.Add(r, tree(child))
			}
			if best == nil || r.Cmp(best) < 0 {
				best = r
			}
		}
		return best
	}
	if tree(p.Root).RatString() != "6" {
		t.Fatal("missing tree separation")
	}
	p = cycleProblem()
	for _, q := range []extractionProblem{p, joined(p, p.Classes, p.Nodes[:1], p.Nodes[1:])} {
		checkOracle(t, q)
		c, err := q.extract(false)
		if err != nil || c.Total != "2" || !slices.Equal(c.Selected, []string{"n_ar", "n_ra"}) || c.verifyExtraction() == nil {
			t.Fatalf("cycle control: %+v %v", c, err)
		}
	}
}

func TestExtractionOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(65))
	for trial := 0; trial < 240; trial++ {
		classes := []string{"R", "A", "B", "C"}[:1+rng.Intn(4)]
		pick := func() string { return classes[rng.Intn(len(classes))] }
		nodes := make([]enode, 1+rng.Intn(7))
		for i := range nodes {
			children := make([]string, rng.Intn(3))
			for j := range children {
				children[j] = pick()
			}
			nodes[i] = enode{fmt.Sprint("n", i), pick(), children, []string{"0", "1", "1/3", "7/2"}[rng.Intn(4)]}
		}
		p := pathProblem(classes, nodes)
		checkOracle(t, p)
		k := rng.Intn(len(nodes) + 1)
		checkOracle(t, joined(p, classes, nodes[:k], nodes[k:]))
	}
	// Exercise slot seven, including the high diagonal bit.
	checkOracle(t, pathProblem([]string{"R", "1", "2", "3", "4", "5", "6"}, []enode{{"n", "R", []string{"R"}, "0"}}))
}

func TestBadExtractionProblem(t *testing.T) {
	for name, mutate := range map[string]func(*extractionProblem){
		"missing root":      func(p *extractionProblem) { p.TD.Root = "absent" },
		"root class absent": func(p *extractionProblem) { p.TD.Root = "b" },
		"missing edge":      func(p *extractionProblem) { p.Nodes = append(p.Nodes, enode{"extra", "R", []string{}, "1"}) },
		"intersection":      func(p *extractionProblem) { *p = joined(*p, p.Classes, p.Nodes, p.Nodes) },
		"cycle":             func(p *extractionProblem) { p.TD.Bags[5].Children = []string{p.TD.Root} },
		"disconnected":      func(p *extractionProblem) { p.TD.path("orphan", nil, nil) },
		"leaf":              func(p *extractionProblem) { p.TD.Bags[0].Bag = []string{"A"} },
		"intro":             func(p *extractionProblem) { p.TD.Bags[1].Vertex = "A" },
		"forget":            func(p *extractionProblem) { p.TD.Bags[4].Vertex = "R" },
		"join":              func(p *extractionProblem) { *p = joinProblem(); p.TD.Bags[len(p.TD.Bags)-1].Bag = []string{"R"} },
		"kind":              func(p *extractionProblem) { p.TD.Bags[0].Kind = "bad" },
		"bag ID":            func(p *extractionProblem) { p.TD.Bags[0].ID = "b1" },
		"duplicate vertex":  func(p *extractionProblem) { p.TD.Bags[2].Bag = []string{"R", "R"} },
		"unknown vertex":    func(p *extractionProblem) { p.TD.Bags[2].Bag = []string{"R", "X"} },
		"duplicate class":   func(p *extractionProblem) { p.Classes = append(p.Classes, "R") },
		"duplicate node":    func(p *extractionProblem) { p.Nodes = append(p.Nodes, p.Nodes[0]) },
		"collision":         func(p *extractionProblem) { p.Nodes[0].ID = "R" },
		"width": func(p *extractionProblem) {
			*p = pathProblem([]string{"R", "1", "2", "3", "4", "5", "6", "7"}, p.Nodes[2:])
		},
		"missing children": func(p *extractionProblem) { p.Nodes[2].Children = nil },
		"unknown child":    func(p *extractionProblem) { p.Nodes[2].Children = []string{"X"} },
	} {
		t.Run(name, func(t *testing.T) {
			p := cycleProblem()
			mutate(&p)
			if _, err := p.validate(); err == nil {
				t.Fatal("accepted invalid problem")
			}
		})
	}
}

func TestExtractionCLI(t *testing.T) {
	p := sharedProblem()
	data, _ := json.Marshal(p)
	var out bytes.Buffer
	invoke := func(mode, input string, flags ...string) error {
		out.Reset()
		return run(append([]string{"-mode", mode, "-spec", "-"}, flags...), strings.NewReader(input), &out)
	}
	if err := invoke("extract", string(data)); err != nil {
		t.Fatal(err)
	}
	var c extractionCert
	if err := json.Unmarshal(out.Bytes(), &c); err != nil {
		t.Fatal(err)
	}
	raw, _ := json.Marshal(c)
	if err := invoke("verify-extract", string(raw)); err != nil || out.String() != "{\"status\":\"verified\"}\n" {
		t.Fatal(err, out.String())
	}
	if invoke("extract", string(raw)) == nil || invoke("extract", string(data), "-emit-lean") == nil || invoke("verify-extract", string(raw), "-emit-lean") == nil {
		t.Fatal("unexpected mode acceptance")
	}
	for _, bad := range []string{"", "-1", "+1", "1/0", "1/-2", "1.0", "1e2", " 1", "1 ", "1/2/3", "/2", "2/", "0x2"} {
		if _, err := rational(bad); err == nil {
			t.Fatal(bad)
		}
	}
	for _, bad := range []string{
		strings.Replace(string(raw), `"root"`, `"extra":1,"root"`, 1),
		strings.Replace(string(raw), `"id"`, `"ID"`, 1),
		strings.Replace(string(raw), `"children":[]`, `"children":null`, 1),
		strings.Replace(string(raw), `"cost":"1"`, `"cost":"-1"`, 1),
	} {
		if invoke("verify-extract", bad) == nil {
			t.Fatal(bad)
		}
	}
	for _, bad := range []extractionCert{
		{p, []string{"n_s"}, "2"}, {p, []string{"n_shared"}, "1"}, {p, c.Selected, "6"}, {p, c.Selected, "5/0"},
		{p, []string{"n_alt", "n_alt"}, "12"}, {p, []string{"n_alt", "unknown"}, "6"}, {p, []string{}, "0"},
		{cycleProblem(), []string{"n_ra", "n_ar"}, "2"},
	} {
		raw, _ := json.Marshal(bad)
		if invoke("verify-extract", string(raw)) == nil || out.Len() != 0 {
			t.Fatal(bad)
		}
	}
}

// Forget A before introducing R. The path through A must survive
// projection to the two nodes, even when R reuses A's slot.
func TestForgetClass(t *testing.T) {
	for _, cyclic := range []bool{false, true} {
		p := extractionProblem{Root: "R", Classes: []string{"R", "A"}, Nodes: []enode{
			{"r", "R", []string{"A"}, "1/3"}, {"a", "A", []string{}, "1/6"},
		}}
		if cyclic {
			p.Nodes[1].Children = []string{"R"}
		}
		child := p.TD.path("b", []string{"r", "a", "A"}, nil)
		p.TD.Bags = append(p.TD.Bags,
			niceBag{"f", "forget", []string{"a", "r"}, []string{child}, "A"},
			niceBag{"top", "intro", []string{"R", "a", "r"}, []string{"f"}, "R"})
		p.TD.Root = "top"
		c := checkOracle(t, p)
		if !cyclic && c.Total != "1/2" {
			t.Fatal(c)
		}
	}
}

func TestExtractionLimitsAndTies(t *testing.T) {
	p := pathProblem([]string{"R"}, []enode{{"a", "R", []string{}, "0"}, {"b", "R", []string{}, "0"}})
	for range 10 {
		if got := checkOracle(t, p); !slices.Equal(got.Selected, []string{"a"}) {
			t.Fatal(got)
		}
	}
	if err := (extractionCert{p, []string{"a", "b"}, "0/5"}).verifyExtraction(); err != nil {
		t.Fatal(err)
	}
	for _, change := range []func(*extractionProblem){
		func(q *extractionProblem) { q.Nodes = make([]enode, maxNodes+1) },
		func(q *extractionProblem) { q.Classes = make([]string, 257) },
		func(q *extractionProblem) { q.TD.Bags = make([]niceBag, maxBags+1) },
		func(q *extractionProblem) { q.Nodes[0].Cost = strings.Repeat("9", maxCostBytes+1) },
	} {
		q := p
		change(&q)
		if _, err := q.validate(); err == nil {
			t.Fatal("accepted excessive input")
		}
	}
}

func TestDecimalCosts(t *testing.T) {
	for input, want := range map[string]string{"010/1": "10", "010": "10", "10/010": "1", "008/1": "8", "0/1": "0", "001/008": "1/8"} {
		if got, err := rational(input); err != nil || got.RatString() != want {
			t.Errorf("%q: got %v, %v, want %s", input, got, err, want)
		}
	}
	for _, input := range []string{"1/0", "1/00", "", "/1", "1/", "-1", "1/-2", "+1", "1/2/3", "0x10", "1.5"} {
		if _, err := rational(input); err == nil {
			t.Errorf("accepted %q", input)
		}
	}
	p := pathProblem([]string{"R"}, []enode{{"n", "R", []string{}, "010/1"}})
	for total, valid := range map[string]bool{"10": true, "8": false} {
		data, err := json.Marshal(extractionCert{p, []string{"n"}, total})
		if err != nil {
			t.Fatal(err)
		}
		var out bytes.Buffer
		err = run([]string{"-mode", "verify-extract", "-spec", "-"}, bytes.NewReader(data), &out)
		if (err == nil) != valid {
			t.Errorf("total %s: %v", total, err)
		}
	}
}
