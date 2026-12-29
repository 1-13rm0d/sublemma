package main

import (
	"bytes"
	"math/big"
	"math/rand"
	"slices"
	"testing"
)

func wire(t *testing.T, g graph) []byte {
	t.Helper()
	w, err := g.wire()
	if err != nil {
		t.Fatal(err)
	}
	return w
}

func roundTrip(t *testing.T, g graph) []byte {
	t.Helper()
	w := wire(t, g)
	a, e := VerifyWireJSON(w)
	b, f := VerifyWireBinary(frame(w))
	if e != nil || f != nil || !bytes.Equal(w, wire(t, a)) || !bytes.Equal(w, wire(t, b)) {
		t.Fatal(e, f)
	}
	return w
}

func permute(g graph, p []int) graph {
	h := graph{Symbols: g.Symbols, Nodes: make([]NodeKey, len(p))}
	for i, k := range g.Nodes {
		if k.Tag == TagApp {
			k.Child0, k.Child1 = uint32(p[k.Child0]), uint32(p[k.Child1])
		}
		h.Nodes[p[i]] = k
	}
	for _, r := range g.Roots {
		h.Roots = append(h.Roots, uint32(p[r]))
	}
	return h
}

func TestTables(t *testing.T) {
	rng := rand.New(rand.NewSource(2781))
	count := 0
	var visit func([]NodeKey)
	visit = func(rows []NodeKey) {
		n := len(rows)
		if n > 0 {
			// Every row except the last must have an incoming edge.
			used := make([]bool, n)
			for _, k := range rows {
				for _, c := range k.children() {
					used[c] = true
				}
			}
			if !slices.Contains(used[:n-1], false) {
				count++
				g := graph{rows, []uint32{uint32(n - 1)}, []string{"a", "β"}}
				q := quotient(t, g, ModeSort)
				want := roundTrip(t, q)
				if bytes.Contains(want, []byte("β")) {
					t.Fatal(string(want))
				}
				p := rng.Perm(n)
				for _, m := range []Mode{ModeHash, ModeCollide, ModeSort} {
					h := quotient(t, permute(g, p), m)
					if unfold(g, g.Roots[0]) != unfold(h, h.Roots[0]) {
						t.Fatal("changed unfolding", count, m)
					}
					if len(h.Nodes) != len(q.Nodes) || !bytes.Equal(want, wire(t, quotient(t, h, ModeSort))) {
						t.Fatal(count, m)
					}
				}
				// Shuffle only within heights to retain topological order.
				levels, _ := g.strata()
				offset := 0
				for _, level := range levels {
					rng.Shuffle(len(level), func(i, j int) { level[i], level[j] = level[j], level[i] })
					for _, i := range level {
						p[i] = offset
						offset++
					}
				}
				if !bytes.Equal(want, wire(t, quotient(t, permute(g, p), ModeSort))) {
					t.Fatal(count)
				}
			}
		}
		if n == 4 {
			return
		}
		for i := range uint32(2) {
			visit(append(rows, NodeKey{Tag: TagConst, Aux: i}))
		}
		for i := range uint32(n) {
			for j := range uint32(n) {
				visit(append(rows, NodeKey{Tag: TagApp, Child0: i, Child1: j}))
			}
		}
	}
	visit(nil)
	if count != 116 {
		t.Fatal(count)
	}
}

func TestEscapes(t *testing.T) {
	s := "β\U0001d4fc\b\f\n\r\t\"\\\x00\x7f <>&/~"
	g := graph{[]NodeKey{{Tag: TagConst}}, []uint32{0}, []string{s}}
	if got := string(roundTrip(t, g)); got != `{"nodes":[{"const":"\u03b2\ud835\udcfc\b\f\n\r\t\"\\\u0000\u007f <>&/~"}],"roots":[0]}` {
		t.Fatal(got)
	}
}

func chains(n, k int) graph {
	g := graph{Symbols: []string{"a", "b"}}
	for i := range n {
		g.Nodes = append(g.Nodes, NodeKey{Tag: TagConst, Aux: uint32(i % 2)})
		for range k {
			r := uint32(len(g.Nodes) - 1)
			g.Nodes = append(g.Nodes, NodeKey{Tag: TagApp, Child0: r, Child1: r})
		}
		g.Roots = append(g.Roots, uint32(len(g.Nodes)-1))
	}
	return g
}

func size(g graph) *big.Int {
	sizes := make([]big.Int, len(g.Nodes))
	for i, k := range g.Nodes {
		sizes[i].SetInt64(1)
		for _, c := range k.children() {
			sizes[i].Add(&sizes[i], &sizes[c])
		}
	}
	sum := new(big.Int)
	for _, r := range g.Roots {
		sum.Add(sum, &sizes[r])
	}
	return sum
}

func TestChains(t *testing.T) {
	for k := 1; k <= 20; k++ {
		q := quotient(t, chains(1, k), ModeSort)
		if len(q.Nodes) != k+1 || size(q).Int64() != 1<<(k+1)-1 {
			t.Fatal(k)
		}
	}
	g := chains(100, 99)
	q := quotient(t, g, ModeSort)
	want := new(big.Int).Lsh(big.NewInt(1), 100)
	want.Sub(want, big.NewInt(1)).Mul(want, big.NewInt(100))
	if len(g.Nodes) != 10000 || len(q.Nodes) != 200 || size(q).Cmp(want) != 0 {
		t.Fatal(len(q.Nodes), size(q))
	}
	h := quotient(t, g, ModeHash)
	if len(h.Nodes) != 200 || !bytes.Equal(roundTrip(t, q), wire(t, quotient(t, h, ModeSort))) {
		t.Fatal("hash mismatch")
	}
	matches := 0
	for _, x := range q.Roots {
		for _, y := range q.Roots {
			if x == y {
				matches++
			}
		}
	}
	if matches != 5000 {
		t.Fatal(matches)
	}
	// Lift the endpoint pair a,b through 99 applications of congruence.
	x, y := q.Roots[0], q.Roots[1]
	for range 99 {
		a, b := q.Nodes[x], q.Nodes[y]
		if x == y || a.Tag != TagApp || b.Tag != TagApp || a.Child0 != a.Child1 || b.Child0 != b.Child1 {
			t.Fatal(x, y)
		}
		x, y = a.Child0, b.Child0
	}
	if q.Symbols[q.Nodes[x].Aux] != "a" || q.Symbols[q.Nodes[y].Aux] != "b" {
		t.Fatal(x, y)
	}
}

// Expand only the small tables, independently of interning and numbering.
func unfold(g graph, i uint32) string {
	k := g.Nodes[i]
	if k.Tag == TagConst {
		return g.Symbols[k.Aux]
	}
	return "(" + unfold(g, k.Child0) + "," + unfold(g, k.Child1) + ")"
}

func TestSymbolOrder(t *testing.T) {
	const want = `{"nodes":[{"const":"a"},{"const":"\u03b2"},{"app":[1,0]}],"roots":[2,0,2]}`
	for _, s := range []string{
		`{"nodes":[{"const":"β"},{"const":"a"},{"app":[0,1]}],"roots":[2,1,2]}`,
		want,
	} {
		d, err := decode([]byte(s))
		if err != nil {
			t.Fatal(err)
		}
		g, err := parse(d, false)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range []Mode{ModeSort, ModeHash, ModeCollide} {
			q := quotient(t, quotient(t, g, m), ModeSort)
			if got := string(roundTrip(t, q)); got != want {
				t.Fatal(got)
			}
		}
	}
}
