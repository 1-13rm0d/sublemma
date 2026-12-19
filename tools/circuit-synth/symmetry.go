package main

import "context"

// Interchangeable columns form equivalence classes: conjugating two verified
// swaps gives the third swap in a triple. Keep a chain, in wire order, rather
// than adding constraints for every pair in a class.
func (s specification) inputOrder(ctx context.Context) ([][2]int, error) {
	if s.n < 2 || s.n > 64 {
		return nil, nil
	}
	var words []uint64
	var care map[uint64]bool
	if s.inputs != nil {
		words = make([]uint64, len(s.inputs))
		care = make(map[uint64]bool, len(words))
		for i, input := range s.inputs {
			if i%1024 == 0 && ctx.Err() != nil {
				return nil, ctx.Err()
			}
			var word uint64
			for j := range len(input) {
				if input[j] == '1' {
					word |= uint64(1) << j
				}
			}
			words[i] = word
			care[word] = s.labels[i]
		}
	}

	var last []int
	var order [][2]int
	remaining := 8 * maxRows // optional discovery work; untested swaps stay unconstrained
	for q := 0; q < s.n; q++ {
		matched := false
		for class, p := range last {
			mask := uint64(1)<<p | uint64(1)<<q
			symmetric := true
			for i, label := range s.labels {
				if i%1024 == 0 && ctx.Err() != nil {
					return nil, ctx.Err()
				}
				if remaining == 0 {
					return order, nil
				}
				remaining--
				word := uint64(i)
				if words != nil {
					word = words[i]
				}
				if word&mask == 0 || word&mask == mask {
					continue // both selected bits agree
				}
				swapped := word ^ mask
				if care != nil {
					other, present := care[swapped]
					symmetric = present && other == label
				} else {
					symmetric = s.labels[swapped] == label
				}
				if !symmetric {
					break
				}
			}
			if symmetric {
				order = append(order, [2]int{p, q})
				last[class] = q
				matched = true
				break
			}
		}
		if !matched {
			last = append(last, q)
		}
	}
	return order, nil
}

// A lexicographically least gate sequence among all symmetric renamings and
// topological orderings uses p no later than q. If q appears first, swapping
// the two inputs decreases that gate's sorted operand key. A gate that first
// uses both is already legal. This also permits an unused suffix of a class.
func (e *encoding) orderInputs(order [][2]int) {
	for _, pair := range order {
		p, q := pair[0], pair[1]
		previous := 0
		for _, g := range e.gates {
			seen := e.variable()
			reason := []int{-seen, g.a[p], g.b[p]}
			if previous != 0 {
				reason = append(reason, previous)
			}
			e.add(reason...)
			e.add(-g.a[q], seen)
			e.add(-g.b[q], seen)
			// We only use the implication seen => p was used. A real
			// first-use history supplies a model for the other direction.
			previous = seen
		}
	}
}
