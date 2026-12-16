package main

import (
	"fmt"
	"math"
	"math/big"
	"math/bits"
)

// BlockSummary records the independently verified prime summary for one sieve block.
type BlockSummary struct {
	Lo         uint64 `json:"lo"`
	Hi         uint64 `json:"hi"`
	Count      uint64 `json:"count"`
	FirstPrime uint64 `json:"first_prime"`
	LastPrime  uint64 `json:"last_prime"`
}

// Result summarizes an exact verification or export across any supported mode.
type Result struct {
	OK                      bool                     `json:"ok"`
	Mode                    string                   `json:"mode"`
	TheoremName             string                   `json:"theorem_name"`
	InputSHA256             string                   `json:"input_sha256"`
	CertBytes               int                      `json:"cert_bytes"`
	PrimeN                  string                   `json:"n,omitempty"`
	FactorProdF             string                   `json:"factor_product_f,omitempty"`
	SieveCount              uint64                   `json:"sieve_count,omitempty"`
	MaxGap                  uint64                   `json:"max_gap,omitempty"`
	Blocks                  []BlockSummary           `json:"blocks,omitempty"`
	IntervalRows            []IntervalWitnessRow     `json:"interval_rows,omitempty"`
	SelectedWitnesses       []SelectedWitnessRow     `json:"selected_witnesses,omitempty"`
	WitnessCount            int                      `json:"witness_count,omitempty"`
	CertCount               int                      `json:"cert_count,omitempty"`
	TargetCount             int                      `json:"target_count,omitempty"`
	WindowBits              int                      `json:"window_bits,omitempty"`
	BitmapBound             uint64                   `json:"bitmap_bound,omitempty"`
	Compact                 bool                     `json:"compact,omitempty"`
	EstimatedLeanBytes      int                      `json:"estimated_lean_bytes,omitempty"`
	BytesPerTarget          int                      `json:"bytes_per_target,omitempty"`
	MaxTargetsPer512KiB     int                      `json:"max_targets_per_512kib,omitempty"`
	WeightedStatus          string                   `json:"weighted_status,omitempty"`
	WeightedUpperBound      string                   `json:"weighted_upper_bound,omitempty"`
	WeightedTarget          string                   `json:"weighted_target,omitempty"`
	WeightedNontrivialCount uint64                   `json:"weighted_nontrivial_count,omitempty"`
	ForcedBatchStatus       string                   `json:"forced_batch_status,omitempty"`
	ForcedCollisionPrime    uint64                   `json:"forced_collision_prime,omitempty"`
	ForcedCollisionCap      uint64                   `json:"forced_collision_cap,omitempty"`
	ForcedCollisionIncoming uint64                   `json:"forced_collision_incoming,omitempty"`
	ForcedCollisionSources  []ForcedCollisionSource  `json:"forced_collision_sources,omitempty"`
	CompositeCover          *CompositeCoverResult    `json:"composite_cover,omitempty"`
	SymbolicSeedChain       *SymbolicSeedChainResult `json:"symbolic_seed_chain,omitempty"`
	Reason                  string                   `json:"reason,omitempty"`
	Detail                  string                   `json:"detail,omitempty"`
}

// Verify runs the exact verifier for spec.
func Verify(spec *Spec, rawBytes []byte, shaHex string) Result {
	res := Result{
		Mode:        spec.Mode,
		TheoremName: spec.TheoremName,
		InputSHA256: shaHex,
		CertBytes:   len(rawBytes),
	}
	switch spec.Mode {
	case "pocklington":
		return verifyPocklingtonTop(spec.Pocklington, res)
	case "block_sieve":
		return verifyBlockSieve(spec, res)
	case "prefix_chain":
		return verifyPrefixChain(spec, res)
	case "interval_witnesses":
		return verifyIntervalWitnesses(spec, res)
	case "pocklington_chain":
		return verifyPockChain(spec.PockChain, res)
	case "cheapest_witness":
		return verifyCheapestWitness(spec.CheapestWitness, res)
	case "weighted_product_bound":
		return verifyWeightedProductBound(spec.WeightedProduct, res)
	case modeForcedExponentBatch:
		return verifyForcedExponentBatch(spec.ForcedBatch, res)
	case modeCompositeCover:
		return verifyCompositeCover(spec.CompositeCover, res)
	case modeSymbolicSeedChain:
		return verifySymbolicSeedChain(spec.SymbolicSeedChain, res)
	default:
		res.Reason = "unsupported_mode"
		res.Detail = fmt.Sprintf("unsupported mode %q", spec.Mode)
		return res
	}
}

// mulMod64 computes (a * b) % m without overflow for any uint64 a, b, m > 0.
func mulMod64(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a%m, b%m)
	_, rem := bits.Div64(hi, lo, m)
	return rem
}

// powMod64 computes (base^exp) % mod without overflow for mod > 0.
func powMod64(base, exp, mod uint64) uint64 {
	res := uint64(1) % mod
	b := base % mod
	for exp > 0 {
		if exp&1 == 1 {
			res = mulMod64(res, b, mod)
		}
		b = mulMod64(b, b, mod)
		exp >>= 1
	}
	return res
}

// isPrimeUint64 deterministically tests primality for all 64-bit unsigned integers
// using Miller-Rabin with the proven 7-base witness set for n < 2^64 (Sinclair 2011).
func isPrimeUint64(n uint64) bool {
	if n < 2 {
		return false
	}
	for _, p := range [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} {
		if n == p {
			return true
		}
		if n%p == 0 {
			return false
		}
	}
	d := n - 1
	s := bits.TrailingZeros64(d)
	d >>= uint(s)
	// Proven deterministic Miller-Rabin bases for all n < 2^64 (Jim Sinclair 2011).
	for _, a := range [...]uint64{2, 325, 9375, 28178, 450775, 9780504, 1795265022} {
		if a%n == 0 {
			continue
		}
		x := powMod64(a, d, n)
		if x == 1 || x == n-1 {
			continue
		}
		composite := true
		for r := 1; r < s; r++ {
			x = mulMod64(x, x, n)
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

func verifyPocklingtonTop(cert *PocklingtonCert, res Result) Result {
	res.PrimeN = cert.N.String()
	fProd, reason, detail := verifyPocklingtonRec(cert)
	if reason != "" {
		res.Reason = reason
		res.Detail = detail
		return res
	}
	res.OK = true
	res.FactorProdF = fProd.String()
	return res
}

// powBounded computes base^exp if it is <= limit, returning (nil, false)
// immediately whenever any intermediate product would exceed limit.
func powBounded(base *big.Int, exp int, limit *big.Int) (*big.Int, bool) {
	if exp <= 0 {
		if limit.Cmp(big.NewInt(1)) < 0 {
			return nil, false
		}
		return big.NewInt(1), true
	}
	if base.BitLen() >= 2 && int64(base.BitLen()-1)*int64(exp) >= int64(limit.BitLen()) {
		return nil, false
	}
	res := big.NewInt(1)
	b := new(big.Int).Set(base)
	e := exp
	for e > 0 {
		if e&1 == 1 {
			res.Mul(res, b)
			if res.Cmp(limit) > 0 {
				return nil, false
			}
		}
		e >>= 1
		if e > 0 {
			b.Mul(b, b)
			if b.Cmp(limit) > 0 {
				return nil, false
			}
		}
	}
	return res, true
}

func verifyPocklingtonRec(cert *PocklingtonCert) (*big.Int, string, string) {
	n := cert.N
	a := cert.Base
	two := big.NewInt(2)
	one := big.NewInt(1)
	if n.Cmp(big.NewInt(3)) < 0 {
		return nil, "invalid_n", fmt.Sprintf("n=%s must be >= 3", n.String())
	}
	if a.Cmp(two) < 0 || a.Cmp(n) >= 0 {
		return nil, "invalid_base", fmt.Sprintf("base=%s must satisfy 2 <= a < n", a.String())
	}

	nMinus1 := new(big.Int).Sub(n, one)
	remN := new(big.Int).Set(nMinus1)
	fProd := big.NewInt(1)
	seenQ := make(map[string]bool, len(cert.Factors))
	capInt := big.NewInt(smallPrimeCap)

	for i, pf := range cert.Factors {
		qKey := pf.Q.String()
		if seenQ[qKey] {
			return nil, "duplicate_factor", fmt.Sprintf("duplicate prime factor q=%s", qKey)
		}
		seenQ[qKey] = true

		// Verify q is prime (either recursively via pf.Proof, or deterministically for q <= 10^12).
		if pf.Proof != nil {
			if pf.Proof.N.Cmp(pf.Q) != 0 {
				return nil, "proof_target_mismatch", fmt.Sprintf("factors[%d].proof.n=%s != q=%s", i, pf.Proof.N.String(), qKey)
			}
			if _, reason, detail := verifyPocklingtonRec(pf.Proof); reason != "" {
				return nil, reason, fmt.Sprintf("factors[%d].proof: %s", i, detail)
			}
		} else if pf.Q.Cmp(capInt) <= 0 && pf.Q.IsUint64() {
			if !isPrimeUint64(pf.Q.Uint64()) {
				return nil, "composite_factor", fmt.Sprintf("factors[%d].q=%s is not prime", i, qKey)
			}
		} else {
			return nil, "unverified_large_factor", fmt.Sprintf("factors[%d].q=%s exceeds %d and lacks recursive proof", i, qKey, smallPrimeCap)
		}

		// Accumulate F *= q^exp while enforcing F | (n - 1) incrementally so
		// intermediate powers never exceed n - 1.
		qPow, ok := powBounded(pf.Q, pf.Exp, remN)
		if !ok {
			return nil, "factor_not_dividing", fmt.Sprintf("factors[%d]: %s^%d exceeds remaining n-1 quotient", i, qKey, pf.Exp)
		}
		nextRem, mod := new(big.Int).QuoRem(remN, qPow, new(big.Int))
		if mod.Sign() != 0 {
			return nil, "factor_not_dividing", fmt.Sprintf("factors[%d]: %s^%d does not divide remaining n-1 quotient", i, qKey, pf.Exp)
		}
		remN = nextRem
		fProd.Mul(fProd, qPow)
	}

	// 2. Check Pocklington bound: F^2 > n.
	fSq := new(big.Int).Mul(fProd, fProd)
	if fSq.Cmp(n) <= 0 {
		return nil, "factor_bound_fail", fmt.Sprintf("F^2 <= n (F=%s, n=%s)", fProd.String(), n.String())
	}

	// 3. Check Fermat: a^(n-1) == 1 (mod n).
	fermat := new(big.Int).Exp(a, nMinus1, n)
	if fermat.Cmp(one) != 0 {
		return nil, "fermat_fail", fmt.Sprintf("a^(n-1) mod n = %s != 1", fermat.String())
	}

	// 4. Check Pocklington GCD: for each prime q | F, gcd(a^((n-1)/q) - 1, n) == 1.
	for _, pf := range cert.Factors {
		exp := new(big.Int).Quo(nMinus1, pf.Q)
		val := new(big.Int).Exp(a, exp, n)
		val.Sub(val, one)
		if val.Sign() < 0 {
			val.Add(val, n)
		}
		g := new(big.Int).GCD(nil, nil, val, n)
		if g.Cmp(one) != 0 {
			return nil, "gcd_fail", fmt.Sprintf("gcd(a^((n-1)/%s) - 1, n) = %s != 1", pf.Q.String(), g.String())
		}
	}

	return fProd, "", ""
}

func smallPrimesUpTo(limit uint64) []uint64 {
	if limit < 2 {
		return nil
	}
	comp := make([]bool, limit+1)
	var primes []uint64
	for i := uint64(2); i <= limit; i++ {
		if !comp[i] {
			primes = append(primes, i)
			if i <= limit/i {
				for m := i * i; m <= limit; m += i {
					comp[m] = true
				}
			}
		}
	}
	return primes
}

func verifyBlockSieve(spec *Spec, res Result) Result {
	root := uint64(math.Sqrt(float64(spec.SieveHi)))
	for root*root > spec.SieveHi {
		root--
	}
	for (root+1)*(root+1) <= spec.SieveHi {
		root++
	}
	basePrimes := smallPrimesUpTo(root)

	var summaries []BlockSummary
	var totalCount uint64
	var prevPrime uint64
	var maxGap uint64

	blockIdx := 0
	for lo := spec.SieveLo; lo <= spec.SieveHi; {
		hi := lo + spec.BlockSize - 1
		if hi < lo || hi > spec.SieveHi {
			hi = spec.SieveHi
		}
		span := hi - lo + 1
		isComp := make([]bool, span)
		for _, p := range basePrimes {
			start := p * p
			if start < lo {
				rem := lo % p
				if rem == 0 {
					start = lo
				} else {
					start = lo + (p - rem)
				}
			}
			for m := start; m <= hi; m += p {
				isComp[m-lo] = true
			}
		}
		var bCount, firstP, lastP uint64
		var actualPrimes []uint64
		needList := blockIdx < len(spec.Blocks) && spec.Blocks[blockIdx].HasMarkedPrimes
		for off := uint64(0); off < span; off++ {
			if !isComp[off] {
				val := lo + off
				if firstP == 0 {
					firstP = val
				}
				if prevPrime > 0 && val-prevPrime > maxGap {
					maxGap = val - prevPrime
				}
				prevPrime = val
				lastP = val
				bCount++
				if needList {
					actualPrimes = append(actualPrimes, val)
				}
			}
		}
		sum := BlockSummary{
			Lo:         lo,
			Hi:         hi,
			Count:      bCount,
			FirstPrime: firstP,
			LastPrime:  lastP,
		}
		summaries = append(summaries, sum)
		totalCount += bCount

		if len(spec.Blocks) > 0 {
			if blockIdx >= len(spec.Blocks) {
				res.Reason = "block_count_mismatch"
				res.Detail = fmt.Sprintf("missing block claim at index %d", blockIdx)
				return res
			}
			claim := spec.Blocks[blockIdx]
			if claim.Lo != sum.Lo || claim.Hi != sum.Hi {
				res.Reason = "block_bounds_mismatch"
				res.Detail = fmt.Sprintf("blocks[%d] bounds [%d,%d] != [%d,%d]", blockIdx, claim.Lo, claim.Hi, sum.Lo, sum.Hi)
				return res
			}
			if claim.HasMarkedPrimes {
				for _, mp := range claim.MarkedPrimes {
					if mp < lo || mp > hi || isComp[mp-lo] {
						res.Reason = "composite_in_block"
						res.Detail = fmt.Sprintf("blocks[%d] claims non-prime %d", blockIdx, mp)
						return res
					}
				}
				if len(claim.MarkedPrimes) != len(actualPrimes) {
					res.Reason = "block_mismatch"
					res.Detail = fmt.Sprintf("blocks[%d] marked_primes len %d != %d", blockIdx, len(claim.MarkedPrimes), len(actualPrimes))
					return res
				}
				for k := range actualPrimes {
					if claim.MarkedPrimes[k] != actualPrimes[k] {
						res.Reason = "block_mismatch"
						res.Detail = fmt.Sprintf("blocks[%d] marked_primes[%d]=%d != %d", blockIdx, k, claim.MarkedPrimes[k], actualPrimes[k])
						return res
					}
				}
			}
			if claim.Count != sum.Count || claim.FirstPrime != sum.FirstPrime || claim.LastPrime != sum.LastPrime {
				res.Reason = "block_mismatch"
				res.Detail = fmt.Sprintf("blocks[%d] claim (count=%d,first=%d,last=%d) != actual (count=%d,first=%d,last=%d)",
					blockIdx, claim.Count, claim.FirstPrime, claim.LastPrime, sum.Count, sum.FirstPrime, sum.LastPrime)
				return res
			}
		}

		blockIdx++
		if hi == spec.SieveHi {
			break
		}
		lo = hi + 1
	}

	if len(spec.Blocks) > 0 && len(spec.Blocks) != len(summaries) {
		res.Reason = "block_count_mismatch"
		res.Detail = fmt.Sprintf("claimed %d blocks != %d actual blocks", len(spec.Blocks), len(summaries))
		return res
	}
	if totalCount != spec.ClaimedCount {
		res.Reason = "sieve_count_mismatch"
		res.Detail = fmt.Sprintf("claimed_count=%d != actual=%d", spec.ClaimedCount, totalCount)
		return res
	}

	res.OK = true
	res.SieveCount = totalCount
	res.MaxGap = maxGap
	res.Blocks = summaries
	return res
}

func verifyPrefixChain(spec *Spec, res Result) Result {
	w := spec.WitnessPrimes
	res.WitnessCount = len(w)

	// 1. Strictly increasing and every witness prime.
	for i, p := range w {
		if i > 0 && p <= w[i-1] {
			res.Reason = "unsorted_witnesses"
			res.Detail = fmt.Sprintf("witness_primes[%d]=%d <= witness_primes[%d]=%d", i, p, i-1, w[i-1])
			return res
		}
		if !isPrimeUint64(p) {
			res.Reason = "non_prime_witness"
			res.Detail = fmt.Sprintf("witness_primes[%d]=%d is not prime", i, p)
			return res
		}
	}

	// 2. First witness covers n_min: n_min < p_0 and ratio_den * p_0 < ratio_num * n_min.
	// Use big.Int to avoid uint64 overflow in ratio multiplication.
	rNum := new(big.Int).SetUint64(spec.RatioNum)
	rDen := new(big.Int).SetUint64(spec.RatioDen)
	checkStep := func(nVal, pVal uint64) bool {
		if pVal <= nVal {
			return false
		}
		lhs := new(big.Int).Mul(rDen, new(big.Int).SetUint64(pVal))
		rhs := new(big.Int).Mul(rNum, new(big.Int).SetUint64(nVal))
		return lhs.Cmp(rhs) < 0
	}

	if !checkStep(spec.NMin, w[0]) {
		res.Reason = "gap_uncovered"
		res.Detail = fmt.Sprintf("n_min=%d not covered by first witness p=%d under %d*p < %d*n", spec.NMin, w[0], spec.RatioDen, spec.RatioNum)
		return res
	}

	// 3. Each consecutive pair (p_i, p_{i+1}) covers [p_i, p_{i+1} - 1] via p_{i+1}.
	for i := 0; i+1 < len(w); i++ {
		if !checkStep(w[i], w[i+1]) {
			res.Reason = "gap_uncovered"
			res.Detail = fmt.Sprintf("step n=%d -> p=%d fails %d*p < %d*n", w[i], w[i+1], spec.RatioDen, spec.RatioNum)
			return res
		}
	}

	// 4. Final witness reaches n_cutoff so every n in [n_min, n_cutoff) is covered.
	if w[len(w)-1] < spec.NCutoff {
		res.Reason = "cutoff_unreached"
		res.Detail = fmt.Sprintf("last witness p=%d < n_cutoff=%d", w[len(w)-1], spec.NCutoff)
		return res
	}

	res.OK = true
	return res
}
