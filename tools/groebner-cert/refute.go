package main

import "math/big"

func refute(o object) object {
	for k := range o {
		switch k {
		case "version", "field", "n_vars", "generators", "target", "max_bound":
		default:
			panic(failure("unexpected field " + k))
		}
	}
	r := ring{binary: o["field"] == "F2", lex: true, n: unsigned(o["n_vars"], maxVars)}
	require(r.n > 0, "expected positive variable count")
	bound := 2
	if b, ok := o["max_bound"]; ok {
		bound = unsigned(b, 32)
	}
	generators := r.list(o["generators"])
	target := r.unit()
	if raw, ok := o["target"]; ok {
		target = r.parse(raw)
	}
	x := r.findPoint(generators, target, bound)
	if x == nil {
		return object{"status": "NO_WITNESS"}
	}

	// Replay directly on the parsed polynomials, including the implicit 1.
	for _, p := range generators {
		require(r.pointValue(p, x).Sign() == 0, "invalid generator witness")
	}
	v := r.pointValue(target, x)
	require(v.Sign() != 0, "invalid target witness")
	return object{"status": "REFUTED", "witness": x, "target_value": v.RatString()}
}

func (r *ring) pointValue(p poly, x []int) *big.Rat {
	sum := new(big.Rat)
	for a, c := range p {
		term := big.NewInt(1)
		for i, v := range x {
			if a[i] != 0 {
				power := new(big.Int).Exp(big.NewInt(int64(v)), big.NewInt(int64(a[i])), nil)
				term.Mul(term, power)
			}
		}
		t := new(big.Rat).SetInt(term)
		if !r.binary {
			t.Mul(t, c.q)
		}
		sum.Add(sum, t)
	}
	if r.binary {
		return new(big.Rat).SetInt64(int64(sum.Num().Bit(0)))
	}
	return sum
}

func (r *ring) findPoint(g []poly, target poly, bound int) []int {
	x := make([]int, r.n)
	if r.binary {
		possible := r.truthTable(target)
		for _, p := range g {
			values := r.truthTable(p)
			for i := range possible {
				possible[i] = possible[i] && !values[i]
			}
		}
		for mask, ok := range possible {
			if ok {
				for i := range x {
					x[i] = (mask >> i) & 1
				}
				return x
			}
		}
		return nil
	}
	cost := 1 + len(target)
	for _, p := range g {
		cost += 1 + len(p)
	}
	// Enumerate shells of increasing L1 norm, so all axes are sampled
	// even when the full grid would exceed the point budget.
	remaining := min(4096, 16384/cost)
	var search func(int, int) bool
	search = func(i, norm int) bool {
		if i == r.n {
			remaining--
			for _, p := range g {
				if r.pointValue(p, x).Sign() != 0 {
					return false
				}
			}
			return r.pointValue(target, x).Sign() != 0
		}
		lo := max(0, norm-(r.n-i-1)*bound)
		for d := lo; d <= min(bound, norm) && remaining > 0; d++ {
			x[i] = d
			if search(i+1, norm-d) {
				return true
			}
			if d > 0 && remaining > 0 {
				x[i] = -d
				if search(i+1, norm-d) {
					return true
				}
			}
		}
		return false
	}
	for norm := 0; norm <= bound*r.n && remaining > 0; norm++ {
		if search(0, norm) {
			return x
		}
	}
	return nil
}

// Over F2 every positive power agrees with x on points. The subset
// transform sums coefficients whose supports lie in each assignment.
func (r *ring) truthTable(p poly) []bool {
	values := make([]bool, 1<<r.n)
	for a := range p {
		mask := 0
		for i, e := range a {
			if e != 0 {
				mask |= 1 << i
			}
		}
		values[mask] = !values[mask]
	}
	for i := range r.n {
		bit := 1 << i
		for mask := range values {
			if mask&bit != 0 {
				values[mask] = values[mask] != values[mask^bit]
			}
		}
	}
	return values
}
