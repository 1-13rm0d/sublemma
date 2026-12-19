package main

import (
	"context"
	"math/bits"
)

// Rows that differ only on one wire force it into every possible support.
// Rows differing on two wires require at least one of the two. In a clique
// of these pairs, at most one vertex can be absent. Disjoint cliques give
// additive lower bounds, regardless of how the unspecified rows are filled.
func (s specification) sparseSupport(ctx context.Context, words []uint64) (int, error) {
	if words == nil {
		return 0, nil
	}
	var required uint64
	var neighbors [64]uint64
	const budget = 1 << 20
	var on []uint64
	for i, w := range words {
		if i%1024 == 0 && ctx.Err() != nil {
			return 0, ctx.Err()
		}
		if s.labels[i] {
			on = append(on, w)
		}
	}
	pairs := 0
scan:
	for a, x := range words {
		if s.labels[a] {
			continue
		}
		for _, y := range on {
			if pairs%1024 == 0 && ctx.Err() != nil {
				return 0, ctx.Err()
			}
			if pairs == budget {
				break scan
			}
			pairs++
			diff := x ^ y
			switch bits.OnesCount64(diff) {
			case 1:
				required |= diff
			case 2:
				lo, hi := bits.TrailingZeros64(diff), bits.Len64(diff)-1
				neighbors[lo] |= uint64(1) << hi
				neighbors[hi] |= uint64(1) << lo
			}
		}
	}
	// Every clique uses only witnessed edges, so a partial scan is sound.
	var cliques []uint64
	for i := range s.n {
		bit := uint64(1) << i
		if required&bit != 0 {
			continue
		}
		placed := false
		for j, c := range cliques {
			if c&^neighbors[i] == 0 {
				cliques[j] |= bit
				placed = true
				break
			}
		}
		if !placed {
			cliques = append(cliques, bit)
		}
	}
	return s.n - len(cliques), nil
}

func (s specification) packedInputs(ctx context.Context) ([]uint64, error) {
	if s.inputs == nil || s.n > 64 {
		return nil, nil
	}
	words := make([]uint64, len(s.inputs))
	for i, input := range s.inputs {
		if i%1024 == 0 && ctx.Err() != nil {
			return nil, ctx.Err()
		}
		for j := range len(input) {
			if input[j] == '1' {
				words[i] |= uint64(1) << j
			}
		}
	}
	return words, nil
}
