package main

import (
	"context"
	"math/bits"
	"testing"
)

// Petersen is the edge list in L_meta_1507. Fano uses fanoLines(w) =
// {w, w+1, w+3} mod 7 with line inputs in positions 7 through 13.
func benchmarkEdges(name string) (int, [][2]int) {
	if name == "Petersen" {
		return 10, [][2]int{{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
			{0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9}, {5, 7}, {7, 9}, {9, 6}, {6, 8}, {8, 5}}
	}
	var edges [][2]int
	for line := 0; line < 7; line++ {
		for _, offset := range []int{0, 1, 3} {
			edges = append(edges, [2]int{(line + offset) % 7, 7 + line})
		}
	}
	return 14, edges
}

func edgeFixture(n int, edges [][2]int) []bool {
	truth := make([]bool, 1<<n)
	for row := range truth {
		for _, edge := range edges {
			mask := 1<<edge[0] | 1<<edge[1]
			if row&mask == mask {
				truth[row] = true
				break
			}
		}
	}
	return truth
}

func TestDeskGraphBenchmarks(t *testing.T) {
	for _, tc := range []struct {
		name string
		k    int
	}{{"Petersen", 20}, {"Fano", 27}} {
		t.Run(tc.name, func(t *testing.T) {
			n, edges := benchmarkEdges(tc.name)
			truth := edgeFixture(n, edges)
			c, ok := graphCircuit(n, truth, tc.k)
			if !ok || len(c.gates) != tc.k {
				t.Fatalf("expected %d-gate star circuit, got %d, found=%v", tc.k, len(c.gates), ok)
			}
			if x, err := (specification{n: n, labels: truth}).counterexample(context.Background(), tc.k, c); err != nil || x >= 0 {
				t.Fatalf("failed row %d: %v", x, err)
			}
			if _, ok := graphCircuit(n, truth, tc.k-1); ok {
				t.Fatal("returned an over-budget star circuit")
			}
		})
	}
}

func TestEveryFourInputGraph(t *testing.T) {
	const n = 4
	pairs := [][2]int{{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}}
	for graph := 1; graph < 1<<len(pairs); graph++ {
		var edges [][2]int
		for i, edge := range pairs {
			if graph>>i&1 == 1 {
				edges = append(edges, edge)
			}
		}
		tau := n
		for cover := 0; cover < 1<<n; cover++ {
			size := bits.OnesCount(uint(cover))
			all := true
			for _, edge := range edges {
				all = all && cover&(1<<edge[0]|1<<edge[1]) != 0
			}
			if all && size < tau {
				tau = size
			}
		}
		truth := edgeFixture(n, edges)
		want := len(edges) + tau - 1
		c, ok := graphCircuit(n, truth, want)
		if !ok || len(c.gates) != want {
			t.Fatalf("graph %#x: expected %d gates, found=%v, got=%d", graph, want, ok, len(c.gates))
		}
		if row, err := (specification{n: n, labels: truth}).counterexample(context.Background(), want, c); err != nil || row >= 0 {
			t.Fatalf("graph %#x, row %d: %v", graph, row, err)
		}
		// Preserve the two-bit rows but corrupt a larger row.
		truth[15] = false
		if _, ok := graphCircuit(n, truth, 100); ok {
			t.Fatalf("graph %#x: accepted corrupted all-ones row", graph)
		}
	}
}
