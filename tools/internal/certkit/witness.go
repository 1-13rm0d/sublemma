package certkit

import "fmt"

// RequireUnique returns an error naming the first repeated entry's index and
// the index where it was first seen. Values are not echoed, so untrusted
// witness contents never reach terminal or log output. An empty slice is
// vacuously unique. Equality is Go ==: floating-point NaN entries never
// compare equal, and an interface element type holding an incomparable
// dynamic value panics, so callers should use concrete key types.
func RequireUnique[T comparable](items []T, field string) error {
	seen := make(map[T]int, len(items))
	for i, item := range items {
		if first, dup := seen[item]; dup {
			return fmt.Errorf("%s: duplicate entry at index %d (first seen at index %d)", field, i, first)
		}
		seen[item] = i
	}
	return nil
}

// RequireContiguousSteps verifies that a step chain is non-empty and that each
// step starts where the previous one ended: pairs[i][1] == pairs[i+1][0].
// An empty chain is rejected so a missing witness is never accepted silently.
func RequireContiguousSteps[T comparable](pairs [][2]T, field string) error {
	if len(pairs) == 0 {
		return fmt.Errorf("%s: empty step chain", field)
	}
	for i := 0; i+1 < len(pairs); i++ {
		if pairs[i][1] != pairs[i+1][0] {
			return fmt.Errorf("%s: step %d does not start where step %d ends", field, i+1, i)
		}
	}
	return nil
}
