package certkern

type errBudget struct{}

// Counted returns a copy of k that counts search nodes (`nodeH` calls) and
// aborts once more than lim nodes are visited (lim <= 0: no limit).  The copy
// shares all read-only constants with k, so it is cheap; use one per goroutine.
func (k *K) Counted(lim int64) (*K, *int64) {
	c := *k
	n := new(int64)
	c.cnt, c.lim = n, lim
	return &c, n
}

// Bounded runs f on a counted copy of k; it returns f's result, the node count,
// and whether the budget was exhausted (then the result is meaningless).
func (k *K) Bounded(lim int64, f func(*K) bool) (res bool, nodes int64, aborted bool) {
	c, n := k.Counted(lim)
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(errBudget); !ok {
				panic(r)
			}
			res, nodes, aborted = true, *n, true
		}
	}()
	res = f(c)
	return res, *n, false
}

// CvT is Lean's `cvT N Ms tt` (exported for generators).
func (k *K) CvT(N int, Ms []MsE, tt [][]int) bool { return k.cvT(N, Ms, tt) }
