package main

import (
	"math/big"
	"slices"
)

const (
	maxRowIntervals = 300
	maxSubsetBytes  = 200 * 1024
	maxDivisors     = 128
)

var divisorCaps = [...]int{112, 120, maxDivisors}

// Keep the smallest proper divisors. Once a partial product is discarded,
// multiplying it by any of the remaining prime powers cannot bring it back
// into the first maxDivisors. A composite coordinate belongs at an N leaf.
func properDivisors(box []SlotBound) ([]*big.Int, *big.Int, bool) {
	n := big.NewInt(1)
	ds := []*big.Int{big.NewInt(1)}
	for _, b := range box {
		if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp {
			return nil, nil, false
		}
	}
	for _, b := range box {
		if smallestDivisor(b.MinPrime) != 0 {
			return nil, nil, false
		}
		p := new(big.Int).SetUint64(b.MinPrime)
		prev := ds
		for e := uint64(1); e <= b.MinExp; e++ {
			n.Mul(n, p)
			// Unique factorization makes the two lists disjoint.
			next := make([]*big.Int, 0, len(prev)+len(ds))
			next = append(next, prev...)
			for _, d := range ds {
				next = append(next, new(big.Int).Mul(d, p))
			}
			slices.SortFunc(next, (*big.Int).Cmp)
			ds = next[:min(maxDivisors, len(next))]
		}
	}
	if ds[len(ds)-1].Cmp(n) == 0 {
		ds = ds[:len(ds)-1]
	}
	return ds, n, true
}

type interval struct{ lo, hi *big.Int }
type sumRow []interval

// Each row is the union of the previous row and its translate by d.
// Coalesce adjacent closed intervals before applying the strict row guard.
// Endpoints are immutable so traceback can reuse the preceding rows.
func sumRows(ds []*big.Int, n *big.Int) []sumRow {
	rows := []sumRow{{{big.NewInt(0), big.NewInt(0)}}}
	for _, d := range ds {
		r := rows[len(rows)-1]
		var next sumRow
		add := func(iv interval) {
			if k := len(next); k > 0 {
				last := &next[k-1]
				if new(big.Int).Sub(iv.lo, last.hi).Cmp(big.NewInt(1)) <= 0 {
					if iv.hi.Cmp(last.hi) > 0 {
						last.hi = iv.hi
					}
					return
				}
			}
			next = append(next, iv)
		}
		i := 0
		for _, iv := range r {
			lo := new(big.Int).Add(iv.lo, d)
			if lo.Cmp(n) > 0 {
				break
			}
			for i < len(r) && r[i].lo.Cmp(lo) <= 0 {
				add(r[i])
				i++
			}
			hi := new(big.Int).Add(iv.hi, d)
			if hi.Cmp(n) > 0 {
				hi = n
			}
			add(interval{lo, hi})
		}
		for _, iv := range r[i:] {
			add(iv)
		}
		if len(next) >= maxRowIntervals {
			return nil
		}
		rows = append(rows, next)
	}
	return rows
}

// recoverSum walks backwards, preferring to omit each divisor. It returns
// the selected divisors in strictly decreasing order.
func recoverSum(ds []*big.Int, rows []sumRow, x *big.Int) []*big.Int {
	var witness []*big.Int
	for i := len(ds) - 1; i >= 0; i-- {
		if !slices.ContainsFunc(rows[i], func(iv interval) bool {
			return iv.lo.Cmp(x) <= 0 && x.Cmp(iv.hi) <= 0
		}) {
			witness = append(witness, ds[i])
			x = new(big.Int).Sub(x, ds[i])
		}
	}
	return witness
}

// Split the divisor list at the cap. Moving the cut right can collapse
// a sparse suffix row while the dense prefix remains cheap to extend.
func subsetWitness(box []SlotBound, limit int) ([]*big.Int, bool) {
	ds, n, ok := properDivisors(box)
	if !ok {
		return nil, false
	}
	cut := min(len(ds), limit)
	a, b := ds[:cut], ds[cut:]
	right := sumRows(b, n)
	if right == nil {
		return nil, false
	}
	left := sumRows(a, n)
	if left == nil {
		return nil, false
	}

	// Intersect the prefix sums with the reflected suffix sums n - y.
	xs, ys := left[len(a)], right[len(b)]
	for i, j := 0, len(ys)-1; i < len(xs) && j >= 0; {
		x, y := xs[i], ys[j]
		if new(big.Int).Add(x.hi, y.hi).Cmp(n) < 0 {
			i++
		} else if new(big.Int).Add(x.lo, y.lo).Cmp(n) > 0 {
			j--
		} else {
			u := new(big.Int).Sub(n, y.hi)
			if u.Cmp(x.lo) < 0 {
				u = x.lo
			}
			v := new(big.Int).Sub(n, u)
			w := append(recoverSum(b, right, v), recoverSum(a, left, u)...)
			// Independently check the same witness predicate as Lean.
			sum, prev := new(big.Int), n
			for _, d := range w {
				if d.Sign() <= 0 || d.Cmp(prev) >= 0 || new(big.Int).Mod(n, d).Sign() != 0 {
					return nil, false
				}
				sum.Add(sum, d)
				prev = d
			}
			return w, sum.Cmp(n) == 0
		}
	}
	return nil, false
}
