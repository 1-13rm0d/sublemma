package main

import "math/big"

type upoly = []*big.Rat

func rat(n int64) *big.Rat { return new(big.Rat).SetInt64(n) }

func upolyTrim(p upoly) upoly {
	n := len(p)
	for n > 0 && p[n-1].Sign() == 0 {
		n--
	}
	return p[:n]
}

func upolyDeg(p upoly) int { return len(upolyTrim(p)) - 1 }

func upolyAdd(a, b upoly) upoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	r := make(upoly, n)
	for i := range r {
		r[i] = rat(0)
		if i < len(a) {
			r[i].Add(r[i], a[i])
		}
		if i < len(b) {
			r[i].Add(r[i], b[i])
		}
	}
	return upolyTrim(r)
}

func upolySub(a, b upoly) upoly {
	r := make(upoly, len(b))
	for i := range b {
		r[i] = new(big.Rat).Neg(b[i])
	}
	return upolyAdd(a, r)
}

func upolyMul(a, b upoly) upoly {
	if len(upolyTrim(a)) == 0 || len(upolyTrim(b)) == 0 {
		return nil
	}
	r := make(upoly, len(a)+len(b)-1)
	for i := range r {
		r[i] = rat(0)
	}
	for i := range a {
		for j := range b {
			r[i+j].Add(r[i+j], new(big.Rat).Mul(a[i], b[j]))
		}
	}
	return upolyTrim(r)
}

func upolyDivMod(a, b upoly) (upoly, upoly) {
	b = upolyTrim(b)
	if len(b) == 0 {
		panic("polynomial division by zero")
	}
	r := upolyAdd(a, nil)
	q := make(upoly, max(0, len(r)-len(b)+1))
	for i := range q {
		q[i] = rat(0)
	}
	for len(r) >= len(b) {
		k := len(r) - len(b)
		c := new(big.Rat).Quo(r[len(r)-1], b[len(b)-1])
		q[k] = c
		for i := range b {
			r[i+k].Sub(r[i+k], new(big.Rat).Mul(c, b[i]))
		}
		r = upolyTrim(r)
	}
	return upolyTrim(q), r
}

func upolyDeriv(a upoly) upoly {
	if len(a) < 2 {
		return nil
	}
	r := make(upoly, len(a)-1)
	for i := 1; i < len(a); i++ {
		r[i-1] = new(big.Rat).Mul(a[i], rat(int64(i)))
	}
	return upolyTrim(r)
}

// Dividing remainders by a positive constant controls coefficient growth
// without changing the signs used in the Sturm variation count.
func normalizeRemainder(r upoly) {
	if len(r) == 0 {
		return
	}
	d := new(big.Rat).Abs(r[len(r)-1])
	for _, x := range r {
		x.Quo(x, d)
	}
}

func upolyGCD(a, b upoly) upoly {
	for len(upolyTrim(b)) > 0 {
		_, r := upolyDivMod(a, b)
		normalizeRemainder(r)
		a, b = b, r
	}
	a = upolyTrim(a)
	if len(a) == 0 {
		return nil
	}
	lc := a[len(a)-1]
	r := make(upoly, len(a))
	for i := range a {
		r[i] = new(big.Rat).Quo(a[i], lc)
	}
	return r
}

func upolyEval(p upoly, x *big.Rat) *big.Rat {
	r := rat(0)
	for i := len(p) - 1; i >= 0; i-- {
		r.Mul(r, x)
		r.Add(r, p[i])
	}
	return r
}

// upolySquareFreeDecomp returns monic square-free factors indexed by multiplicity.
func upolySquareFreeDecomp(p upoly) map[int]upoly {
	p = upolyTrim(p)
	out := map[int]upoly{}
	if len(p) < 2 {
		return out
	}
	f := make(upoly, len(p))
	for i := range p {
		f[i] = new(big.Rat).Quo(p[i], p[len(p)-1])
	}
	c := upolyGCD(f, upolyDeriv(f))
	w, _ := upolyDivMod(f, c)
	for m := 1; upolyDeg(w) > 0; m++ {
		y := upolyGCD(w, c)
		z, _ := upolyDivMod(w, y)
		if upolyDeg(z) > 0 {
			out[m] = z
		}
		w = y
		c, _ = upolyDivMod(c, y)
	}
	check := upoly{new(big.Rat).Set(p[len(p)-1])}
	for m, z := range out {
		for i := 0; i < m; i++ {
			check = upolyMul(check, z)
		}
	}
	if len(upolySub(check, p)) != 0 {
		panic("square-free decomposition verification failed")
	}
	return out
}

func sturmSequence(p upoly) []upoly {
	p = upolyTrim(p)
	if len(p) == 0 {
		return nil
	}
	g := upolyGCD(p, upolyDeriv(p))
	if len(g) > 0 {
		p, _ = upolyDivMod(p, g)
	}
	s := []upoly{p}
	d := upolyDeriv(p)
	if len(d) == 0 {
		return s
	}
	s = append(s, d)
	for {
		_, r := upolyDivMod(s[len(s)-2], s[len(s)-1])
		normalizeRemainder(r)
		if len(r) == 0 {
			return s
		}
		for i := range r {
			r[i].Neg(r[i])
		}
		s = append(s, r)
	}
}

func variations(s []upoly, x *big.Rat, infinity int) int {
	prev, n := 0, 0
	for _, p := range s {
		v := 0
		if infinity == 0 {
			v = upolyEval(p, x).Sign()
		} else {
			v = p[len(p)-1].Sign()
			if infinity < 0 && upolyDeg(p)%2 == 1 {
				v = -v
			}
		}
		if v != 0 {
			if prev != 0 && prev != v {
				n++
			}
			prev = v
		}
	}
	return n
}

func sturmRealRootCount(p upoly) int {
	s := sturmSequence(p)
	return variations(s, nil, -1) - variations(s, nil, 1)
}

// Counts distinct roots in (a,b].
func sturmRootsInHalfOpen(p upoly, a, b *big.Rat) int {
	if a.Cmp(b) >= 0 {
		return 0
	}
	s := sturmSequence(p)
	return variations(s, a, 0) - variations(s, b, 0)
}

func upolyIsGloballyNonneg(p upoly) (bool, string) {
	p = upolyTrim(p)
	if len(p) == 0 {
		return true, "ZERO"
	}
	if len(p) == 1 {
		if p[0].Sign() > 0 {
			return true, "POSITIVE_CONST"
		}
		return false, "NEGATIVE_LEADING_COEFF"
	}
	if upolyDeg(p)%2 != 0 {
		return false, "ODD_DEGREE"
	}
	if p[len(p)-1].Sign() < 0 {
		return false, "NEGATIVE_LEADING_COEFF"
	}
	factors := upolySquareFreeDecomp(p)
	for m := 1; m <= upolyDeg(p); m += 2 {
		f := factors[m]
		if len(f) == 0 {
			continue
		}
		if sturmRealRootCount(f) > 0 {
			return false, "ODD_MULTIPLICITY_REAL_ROOT"
		}
	}
	return true, "NONNEG_CERTIFIED"
}

func findNegativeRational(p upoly) *big.Rat {
	w := negativeCandidate(p)
	if w != nil && upolyEval(p, w).Sign() >= 0 {
		panic("invalid negative witness")
	}
	return w
}

func negativeCandidate(p upoly) *big.Rat {
	p = upolyTrim(p)
	if len(p) == 0 {
		return nil
	}
	if len(p) == 1 {
		if p[0].Sign() < 0 {
			return rat(0)
		}
		return nil
	}
	sum := rat(1)
	for _, c := range p[:len(p)-1] {
		sum.Add(sum, new(big.Rat).Abs(c))
	}
	b := new(big.Rat).Quo(sum, new(big.Rat).Abs(p[len(p)-1]))
	if b.Cmp(rat(1)) < 0 {
		b = rat(1)
	}
	if p[len(p)-1].Sign() < 0 {
		return b
	}
	if upolyDeg(p)%2 == 1 {
		return new(big.Rat).Neg(b)
	}
	factors := upolySquareFreeDecomp(p)
	for m := 1; m <= upolyDeg(p); m += 2 {
		f := factors[m]
		if len(f) == 0 {
			continue
		}
		seq := sturmSequence(f)
		if variations(seq, nil, -1) == variations(seq, nil, 1) {
			continue
		}
		a := new(big.Rat).Neg(b)
		z := new(big.Rat).Set(b)
		for {
			mid := new(big.Rat).Quo(new(big.Rat).Add(a, z), rat(2))
			if upolyEval(p, mid).Sign() < 0 {
				return mid
			}
			if upolyEval(f, mid).Sign() == 0 {
				step := new(big.Rat).Quo(new(big.Rat).Sub(z, a), rat(4))
				for {
					left := new(big.Rat).Sub(mid, step)
					right := new(big.Rat).Add(mid, step)
					if upolyEval(p, left).Sign() < 0 {
						return left
					}
					if upolyEval(p, right).Sign() < 0 {
						return right
					}
					step.Quo(step, rat(2))
				}
			}
			if variations(seq, a, 0) > variations(seq, mid, 0) {
				z = mid
			} else {
				a = mid
			}
		}
	}
	return nil
}
