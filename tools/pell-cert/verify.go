package main

import (
	"fmt"
	"math/big"
	"slices"
)

// verifyCertificate independently validates an untrusted Størmer-Lehmer
// smooth-gap certificate: prime set, Lehmer cutoff, complete 2^|S|-1
// squarefree discriminant partition, exact CF fundamentality trace for each D,
// Lucas power recurrence through K, exact factorizations for hits, prime
// divisor witnesses outside S for rejections, and exact solution set.
func verifyCertificate(cert *certificate) error {
	if cert == nil {
		return fmt.Errorf("certificate is nil")
	}
	if cert.Version != schemaVersion {
		return fmt.Errorf("unsupported certificate version %d (expected %d)", cert.Version, schemaVersion)
	}
	if err := validateLeanID(cert.ID); err != nil {
		return err
	}
	if len(cert.Primes) == 0 || len(cert.Primes) > maxPrimeCount {
		return fmt.Errorf("primes must have between 1 and %d entries", maxPrimeCount)
	}
	primeSet := make(map[int64]struct{}, len(cert.Primes))
	for i, p := range cert.Primes {
		if p < 2 || p > maxPrimeValue || !isPrimeInt64(p) {
			return fmt.Errorf("primes[%d]=%d is not a valid prime in [2, %d]", i, p, maxPrimeValue)
		}
		if i > 0 && p <= cert.Primes[i-1] {
			return fmt.Errorf("primes must be strictly increasing")
		}
		primeSet[p] = struct{}{}
	}

	requiredK := lehmerCutoff(cert.Primes)
	if cert.CutoffK < requiredK {
		return fmt.Errorf("cutoff_k=%d is below Lehmer bound K=%d for max prime %d", cert.CutoffK, requiredK, cert.Primes[len(cert.Primes)-1])
	}
	if cert.CutoffK > maxCutoff {
		return fmt.Errorf("cutoff_k=%d exceeds maximum %d", cert.CutoffK, maxCutoff)
	}

	expectedDiscs := enumerateDiscriminants(cert.Primes)
	if len(cert.Discriminants) != len(expectedDiscs) {
		return fmt.Errorf("discriminants count=%d, expected %d (2^%d - 1)", len(cert.Discriminants), len(expectedDiscs), len(cert.Primes))
	}

	foundSols := make(map[string]*big.Int)
	totalLucasBits := 0
	for i, exp := range expectedDiscs {
		dc := cert.Discriminants[i]
		if dc.D == nil || dc.D.Cmp(exp.D) != 0 {
			return fmt.Errorf("discriminants[%d]: got D=%v, expected D=%s", i, dc.D, exp.D)
		}
		if !slices.Equal(dc.Factors, exp.Factors) {
			return fmt.Errorf("discriminants[%d] (D=%s): factors=%v, expected %v", i, dc.D, dc.Factors, exp.Factors)
		}
		if err := verifyFundamentalCF(dc); err != nil {
			return fmt.Errorf("discriminants[%d] (D=%s): %w", i, dc.D, err)
		}
		if err := verifyLucasTrace(dc, cert.CutoffK, cert.Primes, primeSet, foundSols, &totalLucasBits); err != nil {
			return fmt.Errorf("discriminants[%d] (D=%s): %w", i, dc.D, err)
		}
	}

	// Verify solutions list equals the exact sorted deduplicated set of hits.
	expectedSols := make([]*big.Int, 0, len(foundSols))
	for _, v := range foundSols {
		expectedSols = append(expectedSols, v)
	}
	slices.SortFunc(expectedSols, (*big.Int).Cmp)

	if len(cert.Solutions) != len(expectedSols) {
		return fmt.Errorf("solutions count=%d, expected %d verified hits", len(cert.Solutions), len(expectedSols))
	}
	for i, exp := range expectedSols {
		got := cert.Solutions[i]
		if got == nil || got.Cmp(exp) != 0 {
			return fmt.Errorf("solutions[%d]: got %v, expected %s", i, got, exp)
		}
	}
	return nil
}

// verifyFundamentalCF independently replays the exact continued fraction trace
// of sqrt(D) and verifies that (X1, Y1) is the first convergent solving
// X^2 - D Y^2 = 1 (proving fundamentality and rejecting non-fundamental powers).
func verifyFundamentalCF(dc discriminantCert) error {
	if dc.X1 == nil || dc.Y1 == nil || dc.X1.Cmp(bigTwo) < 0 || dc.Y1.Cmp(bigOne) < 0 {
		return fmt.Errorf("fundamental unit (x1=%v, y1=%v) must satisfy x1 >= 2, y1 >= 1", dc.X1, dc.Y1)
	}
	if len(dc.CFTrace) == 0 || len(dc.CFTrace) > maxCFSteps {
		return fmt.Errorf("cf_trace must have between 1 and %d steps", maxCFSteps)
	}

	a0 := new(big.Int).Sqrt(dc.D)
	if new(big.Int).Mul(a0, a0).Cmp(dc.D) == 0 {
		return fmt.Errorf("discriminant %s is a perfect square", dc.D)
	}

	var pPrev, qPrev, aPrev *big.Int
	numPrev2 := big.NewInt(1)
	denPrev2 := big.NewInt(0)
	var numPrev1, denPrev1 *big.Int

	lhs := new(big.Int)
	rhs := new(big.Int)
	diff := new(big.Int)

	for i, step := range dc.CFTrace {
		if step.Index != i {
			return fmt.Errorf("cf_trace[%d]: index=%d, expected %d", i, step.Index, i)
		}
		if step.A == nil || step.P == nil || step.Q == nil || step.Num == nil || step.Den == nil {
			return fmt.Errorf("cf_trace[%d]: nil field", i)
		}
		var expP, expQ, expA, expNum, expDen *big.Int
		if i == 0 {
			expP = big.NewInt(0)
			expQ = big.NewInt(1)
			expA = new(big.Int).Set(a0)
			expNum = new(big.Int).Set(a0)
			expDen = big.NewInt(1)
		} else {
			expP = new(big.Int).Mul(aPrev, qPrev)
			expP.Sub(expP, pPrev)

			numQ := new(big.Int).Mul(expP, expP)
			numQ.Sub(dc.D, numQ)
			var rem *big.Int
			expQ, rem = new(big.Int).QuoRem(numQ, qPrev, new(big.Int))
			if rem.Sign() != 0 || expQ.Sign() <= 0 {
				return fmt.Errorf("cf_trace[%d]: invalid quadratic remainder Q", i)
			}

			expA = new(big.Int).Add(a0, expP)
			expA.Quo(expA, expQ)

			expNum = new(big.Int).Mul(expA, numPrev1)
			expNum.Add(expNum, numPrev2)
			expDen = new(big.Int).Mul(expA, denPrev1)
			expDen.Add(expDen, denPrev2)
		}

		if step.P.Cmp(expP) != 0 || step.Q.Cmp(expQ) != 0 || step.A.Cmp(expA) != 0 ||
			step.Num.Cmp(expNum) != 0 || step.Den.Cmp(expDen) != 0 {
			return fmt.Errorf("cf_trace[%d]: recurrence mismatch", i)
		}

		lhs.Mul(expNum, expNum)
		rhs.Mul(expDen, expDen)
		rhs.Mul(rhs, dc.D)
		diff.Sub(lhs, rhs)

		isLast := i == len(dc.CFTrace)-1
		if !isLast && diff.Cmp(bigOne) == 0 {
			return fmt.Errorf("cf_trace[%d]: earlier convergent (%s, %s) already solves X^2 - D Y^2 = 1; unit is not fundamental", i, expNum, expDen)
		}
		if isLast {
			if diff.Cmp(bigOne) != 0 {
				return fmt.Errorf("cf_trace[%d]: terminal convergent (%s, %s) does not solve X^2 - D Y^2 = 1", i, expNum, expDen)
			}
			if expNum.Cmp(dc.X1) != 0 || expDen.Cmp(dc.Y1) != 0 {
				return fmt.Errorf("terminal convergent (%s, %s) does not match (x1=%s, y1=%s)", expNum, expDen, dc.X1, dc.Y1)
			}
		}

		pPrev, qPrev, aPrev = expP, expQ, expA
		if i > 0 {
			numPrev2, denPrev2 = numPrev1, denPrev1
		}
		numPrev1, denPrev1 = expNum, expDen
	}
	return nil
}

func verifyLucasTrace(dc discriminantCert, cutoffK int, primes []int64, primeSet map[int64]struct{}, foundSols map[string]*big.Int, totalLucasBits *int) error {
	if len(dc.Lucas) != cutoffK {
		return fmt.Errorf("lucas trace length=%d, expected cutoff_k=%d", len(dc.Lucas), cutoffK)
	}
	xk := new(big.Int).Set(dc.X1)
	yk := new(big.Int).Set(dc.Y1)

	for idx, entry := range dc.Lucas {
		k := idx + 1
		*totalLucasBits += xk.BitLen() + yk.BitLen()
		if *totalLucasBits > maxLucasTotalBits {
			return fmt.Errorf("lucas[%d] (k=%d): lucas trace exceeds max bit budget (%d bits)", idx, k, maxLucasTotalBits)
		}
		if entry.K != k {
			return fmt.Errorf("lucas[%d]: k=%d, expected %d", idx, entry.K, k)
		}
		if entry.X == nil || entry.Y == nil || entry.X.Cmp(xk) != 0 || entry.Y.Cmp(yk) != 0 {
			return fmt.Errorf("lucas[%d] (k=%d): (x,y)=(%v,%v), expected (%s,%s)", idx, k, entry.X, entry.Y, xk, yk)
		}

		if xk.Bit(0) == 0 {
			if entry.Status != "even_x" {
				return fmt.Errorf("lucas[%d] (k=%d): x=%s is even, expected status even_x (got %q)", idx, k, xk, entry.Status)
			}
		} else {
			n := new(big.Int).Sub(xk, bigOne)
			n.Rsh(n, 1)
			if n.Sign() <= 0 {
				return fmt.Errorf("lucas[%d] (k=%d): derived n=%s must be positive", idx, k, n)
			}
			if entry.N == nil || entry.N.Cmp(n) != 0 {
				return fmt.Errorf("lucas[%d] (k=%d): n=%v, expected %s", idx, k, entry.N, n)
			}
			nPlus := new(big.Int).Add(n, bigOne)

			switch entry.Status {
			case "hit":
				if err := verifySmoothFactorization(n, entry.NFactors, primeSet); err != nil {
					return fmt.Errorf("lucas[%d] (k=%d) n_factors: %w", idx, k, err)
				}
				if err := verifySmoothFactorization(nPlus, entry.NPlusFactors, primeSet); err != nil {
					return fmt.Errorf("lucas[%d] (k=%d) n_plus_1_factors: %w", idx, k, err)
				}
				foundSols[n.String()] = new(big.Int).Set(n)
			case "rejected":
				wp := entry.WitnessPrime
				if wp == nil || wp.Cmp(bigTwo) < 0 {
					return fmt.Errorf("lucas[%d] (k=%d): witness_prime must be >= 2", idx, k)
				}
				if wp.IsUint64() {
					if !isPrimeUint64(wp.Uint64()) {
						return fmt.Errorf("lucas[%d] (k=%d): witness_prime=%s is not prime", idx, k, wp)
					}
					if wp.IsInt64() {
						if _, inS := primeSet[wp.Int64()]; inS {
							return fmt.Errorf("lucas[%d] (k=%d): witness_prime=%s belongs to S", idx, k, wp)
						}
					}
				} else {
					// For witnesses >= 2^64, verify deterministically that wp > 1 is coprime to
					// every prime in S (no probabilistic primality needed).
					g := new(big.Int)
					for _, p := range primes {
						g.GCD(nil, nil, wp, big.NewInt(p))
						if g.Cmp(bigOne) != 0 {
							return fmt.Errorf("lucas[%d] (k=%d): witness_prime=%s shares factor %s with S", idx, k, wp, g)
						}
					}
				}
				nn1 := new(big.Int).Mul(n, nPlus)
				if new(big.Int).Mod(nn1, wp).Sign() != 0 {
					return fmt.Errorf("lucas[%d] (k=%d): witness_prime=%s does not divide n*(n+1) for n=%s", idx, k, wp, n)
				}
			default:
				return fmt.Errorf("lucas[%d] (k=%d): x=%s is odd, invalid status %q", idx, k, xk, entry.Status)
			}
		}

		// Advance Lucas recurrence.
		xNext := new(big.Int).Mul(dc.X1, xk)
		tmp := new(big.Int).Mul(dc.D, dc.Y1)
		tmp.Mul(tmp, yk)
		xNext.Add(xNext, tmp)

		yNext := new(big.Int).Mul(dc.Y1, xk)
		tmp2 := new(big.Int).Mul(dc.X1, yk)
		yNext.Add(yNext, tmp2)

		xk, yk = xNext, yNext
	}
	return nil
}

func verifySmoothFactorization(target *big.Int, factors []primePower, primeSet map[int64]struct{}) error {
	prod := big.NewInt(1)
	for i, f := range factors {
		if _, ok := primeSet[f.Prime]; !ok {
			return fmt.Errorf("prime %d is not in S", f.Prime)
		}
		if f.Exp < 1 {
			return fmt.Errorf("exponent for prime %d must be >= 1", f.Prime)
		}
		if i > 0 && f.Prime <= factors[i-1].Prime {
			return fmt.Errorf("factorization primes must be strictly increasing")
		}
		term := new(big.Int).Exp(big.NewInt(f.Prime), big.NewInt(int64(f.Exp)), nil)
		prod.Mul(prod, term)
	}
	if prod.Cmp(target) != 0 {
		return fmt.Errorf("factorization product=%s, expected %s", prod, target)
	}
	return nil
}
