package main

import (
	"fmt"
	"math/big"
	"math/bits"
	"slices"
)

var (
	bigZero  = big.NewInt(0)
	bigOne   = big.NewInt(1)
	bigTwo   = big.NewInt(2)
	bigThree = big.NewInt(3)
)

// isPrimeInt64 performs deterministic trial division for int64 values.
func isPrimeInt64(n int64) bool {
	if n < 2 {
		return false
	}
	if n == 2 || n == 3 {
		return true
	}
	if n%2 == 0 || n%3 == 0 {
		return false
	}
	for d := int64(5); d <= n/d; d += 6 {
		if n%d == 0 || n%(d+2) == 0 {
			return false
		}
	}
	return true
}

// isPrimeUint64 is 100% deterministic for all uint64 values (< 2^64) using
// small-prime trial division and the proven 7-base Miller-Rabin set
// {2, 325, 9375, 28178, 450775, 9780504, 1795265022} (Sinclair 2011).
func isPrimeUint64(n uint64) bool {
	if n < 2 {
		return false
	}
	small := [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
	for _, p := range small {
		if n == p {
			return true
		}
		if n%p == 0 {
			return false
		}
	}
	d := n - 1
	s := bits.TrailingZeros64(d)
	d >>= s
	bases := [...]uint64{2, 325, 9375, 28178, 450775, 9780504, 1795265022}
	for _, a := range bases {
		if a%n == 0 {
			continue
		}
		x := powModUint64(a%n, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		composite := true
		for r := 1; r < s; r++ {
			x = mulModUint64(x, x, n)
			if x == n-1 {
				composite = false
				break
			}
		}
		if composite {
			return false
		}
	}
	return true
}

func mulModUint64(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, rem := bits.Div64(hi, lo, m)
	return rem
}

func powModUint64(base, exp, mod uint64) uint64 {
	res := uint64(1)
	b := base % mod
	for exp > 0 {
		if exp&1 == 1 {
			res = mulModUint64(res, b, mod)
		}
		b = mulModUint64(b, b, mod)
		exp >>= 1
	}
	return res
}

// lehmerCutoff returns Lehmer's exact Lucas index bound K = max(3, (max(S)+1)/2).
func lehmerCutoff(primes []int64) int {
	maxP := primes[len(primes)-1]
	k := int((maxP + 1) / 2)
	if k < 3 {
		k = 3
	}
	return k
}

type discSpec struct {
	D       *big.Int
	Factors []int64
}

// enumerateDiscriminants returns all 2^|S| - 1 non-trivial squarefree S-smooth
// discriminants sorted in strictly increasing order of D.
func enumerateDiscriminants(primes []int64) []discSpec {
	count := (1 << len(primes)) - 1
	out := make([]discSpec, 0, count)
	for mask := 1; mask <= count; mask++ {
		d := big.NewInt(1)
		var factors []int64
		for i, p := range primes {
			if (mask & (1 << i)) != 0 {
				d.Mul(d, big.NewInt(p))
				factors = append(factors, p)
			}
		}
		out = append(out, discSpec{D: d, Factors: factors})
	}
	slices.SortFunc(out, func(a, b discSpec) int {
		return a.D.Cmp(b.D)
	})
	return out
}

// solvePellCF solves X^2 - D Y^2 = 1 for non-square D > 1 using exact *big.Int
// continued fractions (zero float64). Returns the fundamental solution (x1, y1)
// and the complete continued-fraction trace up to the first convergent solving
// X^2 - D Y^2 = 1.
func solvePellCF(d *big.Int) (*big.Int, *big.Int, []cfStep, error) {
	if d == nil || d.Cmp(bigTwo) < 0 {
		return nil, nil, nil, fmt.Errorf("discriminant must be >= 2")
	}
	a0 := new(big.Int).Sqrt(d)
	if new(big.Int).Mul(a0, a0).Cmp(d) == 0 {
		return nil, nil, nil, fmt.Errorf("discriminant %s is a perfect square", d)
	}

	pCurr := big.NewInt(0)
	qCurr := big.NewInt(1)
	aCurr := new(big.Int).Set(a0)

	numPrev := big.NewInt(1)
	numCurr := new(big.Int).Set(a0)
	denPrev := big.NewInt(0)
	denCurr := big.NewInt(1)

	var trace []cfStep
	lhs := new(big.Int)
	rhs := new(big.Int)
	diff := new(big.Int)

	for i := 0; i < maxCFSteps; i++ {
		trace = append(trace, cfStep{
			Index: i,
			A:     new(big.Int).Set(aCurr),
			P:     new(big.Int).Set(pCurr),
			Q:     new(big.Int).Set(qCurr),
			Num:   new(big.Int).Set(numCurr),
			Den:   new(big.Int).Set(denCurr),
		})

		// Check numCurr^2 - D * denCurr^2 == 1.
		lhs.Mul(numCurr, numCurr)
		rhs.Mul(denCurr, denCurr)
		rhs.Mul(rhs, d)
		diff.Sub(lhs, rhs)
		if diff.Cmp(bigOne) == 0 {
			return new(big.Int).Set(numCurr), new(big.Int).Set(denCurr), trace, nil
		}

		// P_{i+1} = a_i * Q_i - P_i
		pNext := new(big.Int).Mul(aCurr, qCurr)
		pNext.Sub(pNext, pCurr)
		// Q_{i+1} = (D - P_{i+1}^2) / Q_i
		numQ := new(big.Int).Mul(pNext, pNext)
		numQ.Sub(d, numQ)
		qNext, rem := new(big.Int).QuoRem(numQ, qCurr, new(big.Int))
		if rem.Sign() != 0 || qNext.Sign() <= 0 {
			return nil, nil, nil, fmt.Errorf("continued fraction invariant broken for D=%s at step %d", d, i)
		}
		// a_{i+1} = (a0 + P_{i+1}) / Q_{i+1}
		aNext := new(big.Int).Add(a0, pNext)
		aNext.Quo(aNext, qNext)

		// Convergent recurrence:
		// num_{i+1} = a_{i+1} * num_i + num_{i-1}
		// den_{i+1} = a_{i+1} * den_i + den_{i-1}
		numNext := new(big.Int).Mul(aNext, numCurr)
		numNext.Add(numNext, numPrev)
		denNext := new(big.Int).Mul(aNext, denCurr)
		denNext.Add(denNext, denPrev)

		pCurr, qCurr, aCurr = pNext, qNext, aNext
		numPrev, numCurr = numCurr, numNext
		denPrev, denCurr = denCurr, denNext
	}
	return nil, nil, nil, fmt.Errorf("continued fraction for D=%s exceeded %d steps", d, maxCFSteps)
}

// factorSmooth divides out all primes in S from m. If m is S-smooth, returns
// (factors, 1); otherwise returns (factors, cofactor > 1) where no prime in S
// divides cofactor.
func factorSmooth(m *big.Int, primes []int64) ([]primePower, *big.Int) {
	rem := new(big.Int).Set(m)
	var factors []primePower
	q := new(big.Int)
	r := new(big.Int)
	for _, p := range primes {
		bp := big.NewInt(p)
		exp := 0
		for {
			q.QuoRem(rem, bp, r)
			if r.Sign() != 0 {
				break
			}
			rem.Set(q)
			exp++
		}
		if exp > 0 {
			factors = append(factors, primePower{Prime: p, Exp: exp})
		}
	}
	return factors, rem
}

// findRejectionWitness returns a deterministic non-smoothness witness wp > 1
// dividing the S-free cofactor n > 1. When a prime factor < 2^64 is found
// (verified deterministically by isPrimeUint64), it returns that prime; if the
// remaining S-free cofactor exceeds 2^64 with no small prime divisor, it
// returns the cofactor itself (which is deterministically coprime to every
// prime in S and > 1, guaranteeing a prime divisor outside S).
func findRejectionWitness(n *big.Int) (*big.Int, error) {
	if n == nil || n.Cmp(bigTwo) < 0 {
		return nil, fmt.Errorf("cannot find witness factor of %v", n)
	}
	if n.IsUint64() && isPrimeUint64(n.Uint64()) {
		return new(big.Int).Set(n), nil
	}
	// Trial division up to 100,000.
	rem := new(big.Int)
	if rem.Mod(n, bigTwo).Sign() == 0 {
		return big.NewInt(2), nil
	}
	for d := int64(3); d <= 100_000; d += 2 {
		bd := big.NewInt(d)
		if rem.Mod(n, bd).Sign() == 0 {
			return bd, nil
		}
		if new(big.Int).Mul(bd, bd).Cmp(n) > 0 {
			return new(big.Int).Set(n), nil
		}
	}
	// For < 2^64 composites, split deterministically via Pollard's rho until a
	// deterministic uint64 prime factor is found.
	if n.IsUint64() {
		cur := new(big.Int).Set(n)
		for !cur.IsUint64() || !isPrimeUint64(cur.Uint64()) {
			f, err := pollardRho(cur)
			if err != nil {
				return nil, err
			}
			cur = f
		}
		return cur, nil
	}
	// For >= 2^64 S-free cofactors with no small prime factor, the cofactor
	// itself is already a deterministic coprime-to-S divisor witness.
	return new(big.Int).Set(n), nil
}

func pollardRho(n *big.Int) (*big.Int, error) {
	if new(big.Int).Mod(n, bigTwo).Sign() == 0 {
		return big.NewInt(2), nil
	}
	x := new(big.Int)
	y := new(big.Int)
	d := new(big.Int)
	diff := new(big.Int)
	for c := int64(1); c <= 64; c++ {
		bc := big.NewInt(c)
		x.SetInt64(2)
		y.SetInt64(2)
		d.SetInt64(1)
		for iter := 0; iter < 200_000 && d.Cmp(bigOne) == 0; iter++ {
			// f(v) = (v^2 + c) mod n
			x.Mul(x, x)
			x.Add(x, bc)
			x.Mod(x, n)

			y.Mul(y, y)
			y.Add(y, bc)
			y.Mod(y, n)
			y.Mul(y, y)
			y.Add(y, bc)
			y.Mod(y, n)

			diff.Sub(x, y)
			diff.Abs(diff)
			d.GCD(nil, nil, diff, n)
		}
		if d.Cmp(bigOne) > 0 && d.Cmp(n) < 0 {
			return new(big.Int).Set(d), nil
		}
	}
	return nil, fmt.Errorf("failed to split composite cofactor %s", n)
}

// solveSpecCertificate solves the Størmer-Lehmer smooth-gap problem for s and
// returns the complete self-verified certificate.
func solveSpecCertificate(s *solveSpec) (*certificate, error) {
	cutoffK := lehmerCutoff(s.Primes)
	if cutoffK > maxCutoff {
		return nil, fmt.Errorf("cutoff_k=%d exceeds maximum %d", cutoffK, maxCutoff)
	}
	discSpecs := enumerateDiscriminants(s.Primes)
	discs := make([]discriminantCert, 0, len(discSpecs))
	solMap := make(map[string]*big.Int)
	totalLucasBits := 0

	for _, ds := range discSpecs {
		x1, y1, trace, err := solvePellCF(ds.D)
		if err != nil {
			return nil, err
		}
		lucas := make([]lucasEntry, 0, cutoffK)
		xk := new(big.Int).Set(x1)
		yk := new(big.Int).Set(y1)
		for k := 1; k <= cutoffK; k++ {
			totalLucasBits += xk.BitLen() + yk.BitLen()
			if totalLucasBits > maxLucasTotalBits {
				return nil, fmt.Errorf("D=%s k=%d: lucas trace exceeds max bit budget (%d bits)", ds.D, k, maxLucasTotalBits)
			}
			entry := lucasEntry{
				K: k,
				X: new(big.Int).Set(xk),
				Y: new(big.Int).Set(yk),
			}
			if xk.Bit(0) == 0 {
				entry.Status = "even_x"
			} else {
				// n = (x_k - 1) / 2
				n := new(big.Int).Sub(xk, bigOne)
				n.Rsh(n, 1)
				nPlus := new(big.Int).Add(n, bigOne)
				nFac, nRem := factorSmooth(n, s.Primes)
				npFac, npRem := factorSmooth(nPlus, s.Primes)
				entry.N = n
				if nRem.Cmp(bigOne) == 0 && npRem.Cmp(bigOne) == 0 {
					entry.Status = "hit"
					entry.NFactors = nFac
					entry.NPlusFactors = npFac
					solMap[n.String()] = new(big.Int).Set(n)
				} else {
					entry.Status = "rejected"
					target := nRem
					if target.Cmp(bigOne) == 0 {
						target = npRem
					}
					wp, err := findRejectionWitness(target)
					if err != nil {
						return nil, fmt.Errorf("D=%s k=%d: %w", ds.D, k, err)
					}
					entry.WitnessPrime = wp
				}
			}
			lucas = append(lucas, entry)

			// Next Lucas step:
			// x_{k+1} = x1 * x_k + D * y1 * y_k
			// y_{k+1} = y1 * x_k + x1 * y_k
			xNext := new(big.Int).Mul(x1, xk)
			tmp := new(big.Int).Mul(ds.D, y1)
			tmp.Mul(tmp, yk)
			xNext.Add(xNext, tmp)

			yNext := new(big.Int).Mul(y1, xk)
			tmp2 := new(big.Int).Mul(x1, yk)
			yNext.Add(yNext, tmp2)

			xk, yk = xNext, yNext
		}

		discs = append(discs, discriminantCert{
			D:       ds.D,
			Factors: ds.Factors,
			X1:      x1,
			Y1:      y1,
			CFTrace: trace,
			Lucas:   lucas,
		})
	}

	sols := make([]*big.Int, 0, len(solMap))
	for _, v := range solMap {
		sols = append(sols, v)
	}
	slices.SortFunc(sols, (*big.Int).Cmp)

	cert := &certificate{
		Version:       schemaVersion,
		ID:            s.ID,
		Primes:        slices.Clone(s.Primes),
		CutoffK:       cutoffK,
		Discriminants: discs,
		Solutions:     sols,
	}
	if err := verifyCertificate(cert); err != nil {
		return nil, fmt.Errorf("internal self-verification failed: %w", err)
	}
	return cert, nil
}
