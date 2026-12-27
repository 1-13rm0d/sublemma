package main

import (
	"fmt"
	"math/big"
)

func dot(a, x []*big.Rat) *big.Rat {
	r := new(big.Rat)
	for i, v := range a {
		r.Add(r, new(big.Rat).Mul(v, x[i]))
	}
	return r
}

func verifyOptimal(s Spec, rows []normRow, coeff []*big.Rat, rhs *big.Rat, active int, integral, reduce bool) (*VerifiedCert, error) {
	if len(s.Primal) != s.NumVars || len(s.Objective) != s.NumVars || s.Sense != "" || s.Bound != "" {
		return nil, fmt.Errorf("optimality requires primal and objective of length num_vars and no sense or bound")
	}
	x, w := make([]*big.Rat, s.NumVars), make([]*big.Rat, s.NumVars)
	for j := range x {
		var err error
		x[j], err = parseStrictRat(s.Primal[j])
		if err != nil || s.NonnegVars && x[j].Sign() < 0 {
			return nil, fmt.Errorf("invalid primal[%d]", j)
		}
		w[j], err = parseStrictRat(s.Objective[j])
		if err != nil {
			return nil, fmt.Errorf("objective[%d]: %w", j, err)
		}
		if c := coeff[j].Cmp(w[j]); c < 0 || !s.NonnegVars && c != 0 {
			return nil, fmt.Errorf("dual mismatch at coordinate %d", j)
		}
	}
	for i, r := range rows {
		if r.Y.Sign() < 0 {
			return nil, fmt.Errorf("negative normalized dual multiplier %d", i)
		}
		if c := dot(r.Coeffs, x).Cmp(r.RHS); c > 0 || r.Kind == "eq" && c != 0 {
			return nil, fmt.Errorf("primal violates row %d", i)
		}
	}
	if dot(w, x).Cmp(rhs) != 0 {
		return nil, fmt.Errorf("nonzero duality gap")
	}
	if reduce {
		// All positive rows are tight by strong duality. Preserving their
		// weighted normal preserves both the RHS and any column slack.
		t := s
		t.Multipliers = make([]string, len(rows))
		reduced := append([]normRow(nil), rows...)
		reduceSupport(reduced, s.NumVars)
		fractional := false
		for i, r := range reduced {
			fractional = fractional || !r.Y.IsInt()
			y := r.Y
			if s.Constraints[i].Kind == "ge" || s.Constraints[i].Kind == "eq" && s.Multipliers[i][0] == '-' {
				y = negRat(y)
			}
			t.Multipliers[i] = formatRat(y)
		}
		// Recompute from the reduced rationals directly. Derived values can
		// exceed the input token length even for small valid certificates.
		a, b, count := combine(reduced, s.NumVars)
		if count > s.NumVars {
			return nil, fmt.Errorf("support exceeds dimension")
		}
		v, err := verifyOptimal(t, reduced, a, b, count, false, false)
		if err != nil {
			return nil, err
		}
		if integral && fractional {
			v, err = verify(s, true, false)
			if err == nil {
				v.Result.ReductionReverted = true
			}
			return v, err
		}
		v.Result.IntegralDual = integral
		return v, nil
	}
	if integral {
		for i, r := range rows {
			if !r.Y.IsInt() {
				return nil, fmt.Errorf("fractional dual multiplier %d", i)
			}
		}
	}
	res := Result{
		OK: true, Mode: s.Mode, NumVars: s.NumVars, NumRows: len(rows),
		ActiveRows: active, NonnegVars: s.NonnegVars, CombinedRHS: formatRat(rhs),
		Namespace: s.Namespace, Theorem: s.Theorem,
		Multipliers: s.Multipliers, IntegralDual: integral,
	}
	for _, c := range coeff {
		res.ResidualSum = append(res.ResidualSum, formatRat(c))
	}
	return &VerifiedCert{Spec: s, Rows: rows, CombRHS: rhs, CombCoeff: coeff, Objective: w, Primal: x, Result: res}, nil
}

// Track row operations on an identity block. The first row reducing
// to zero gives a dependence with last coefficient +1.
func dependency(rows []normRow, ids []int, n int) []*big.Rat {
	basis := make([][]*big.Rat, n)
	for k, i := range ids {
		a := make([]*big.Rat, n+len(ids))
		for j := range a {
			a[j] = new(big.Rat)
			if j < n {
				a[j].Set(rows[i].Coeffs[j])
			}
		}
		a[n+k].SetInt64(1)
		for j, b := range basis {
			if a[j].Sign() == 0 {
				continue
			}
			p := cloneRat(a[j])
			if b == nil {
				for _, v := range a[j:] {
					v.Quo(v, p)
				}
				basis[j] = a
				a = nil
				break
			}
			for l := j; l < len(a); l++ {
				a[l].Sub(a[l], new(big.Rat).Mul(p, b[l]))
			}
		}
		if a != nil {
			return a[n : n+k+1]
		}
	}
	return nil
}

func reduceSupport(rows []normRow, n int) {
	// Only the first n+1 active rows can be needed for the first
	// dependence. Retain survivors in order and scan each input once.
	ids := make([]int, 0, n+1)
	next := 0
	for {
		for next < len(rows) && len(ids) <= n {
			if rows[next].Y.Sign() > 0 {
				ids = append(ids, next)
			}
			next++
		}
		c := dependency(rows, ids, n)
		if c == nil {
			return
		}
		var theta *big.Rat
		for k, v := range c {
			if v.Sign() > 0 {
				q := new(big.Rat).Quo(rows[ids[k]].Y, v)
				if theta == nil || q.Cmp(theta) < 0 {
					theta = q
				}
			}
		}
		for k, v := range c {
			r := &rows[ids[k]]
			r.Y = new(big.Rat).Sub(r.Y, new(big.Rat).Mul(theta, v))
		}
		live := ids[:0]
		for _, i := range ids {
			if rows[i].Y.Sign() > 0 {
				live = append(live, i)
			}
		}
		ids = live
	}
}
