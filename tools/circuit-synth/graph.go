package main

import "math/bits"

// graphCircuit recognizes f(x) = OR over edges {u,v} of (x[u] AND x[v]).
// A largest independent vertex set is exactly a false row of largest weight.
// Its complement minimizes the number of nonempty stars in a star cover.
func graphCircuit(n int, truth []bool, maxGates int) (circuit, bool) {
	if n < 2 || n >= bits.UintSize-1 || len(truth) != 1<<n || truth[0] {
		return circuit{}, false
	}
	neighbors := make([]int, n)
	edges := 0
	for v := 0; v < n; v++ {
		for u := 0; u < v; u++ {
			if truth[1<<u|1<<v] {
				neighbors[u] |= 1 << v
				neighbors[v] |= 1 << u
				edges++
			}
		}
	}
	if edges == 0 {
		return circuit{}, false
	}

	independent, alpha := 0, 0
	for row := 1; row < len(truth); row++ {
		v := bits.TrailingZeros(uint(row))
		rest := row & (row - 1)
		// All edges of this row either lie in rest or join v to rest.
		if truth[row] != (truth[rest] || neighbors[v]&rest != 0) {
			return circuit{}, false
		}
		if !truth[row] {
			if size := bits.OnesCount(uint(row)); size > alpha {
				independent, alpha = row, size
			}
		}
	}
	count := edges + (n - alpha) - 1
	if count > maxGates {
		return circuit{}, false
	}

	c := circuit{gates: make([]gate, 0, count), output: -1}
	add := func(op string, a, b int) int {
		if a > b {
			a, b = b, a
		}
		c.gates = append(c.gates, gate{op: op, a: a, b: b})
		return n + len(c.gates) - 1
	}
	// Orient each edge toward one of its covering vertices, assigning
	// edges between two centers to the first center in input order.
	usedCenters := 0
	for center := 0; center < n; center++ {
		if independent&(1<<center) != 0 {
			continue
		}
		leaves := neighbors[center] &^ usedCenters
		usedCenters |= 1 << center
		// Every center has a neighbor in the largest independent set.
		leaf := bits.TrailingZeros(uint(leaves))
		for leaves &= leaves - 1; leaves != 0; leaves &= leaves - 1 {
			leaf = add("or", leaf, bits.TrailingZeros(uint(leaves)))
		}
		star := add("and", center, leaf)
		if c.output < 0 {
			c.output = star
		} else {
			c.output = add("or", c.output, star)
		}
	}
	return c, true
}
