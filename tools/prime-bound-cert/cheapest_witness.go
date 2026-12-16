package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"strings"
)

const (
	defaultCandidateLimit     = 16
	maxCandidateLimit         = 256
	defaultPrimorialBound     = 1000
	minPrimorialBound         = 10
	maxPrimorialBound         = 10000
	defaultPollardIters       = 2048
	maxPollardIters           = 8192
	maxAggregatePollardBudget = 2_000_000
	maxCandidateGroups        = 4096
	maxCandidatesPerGroup     = 1024
	maxTotalCandidates        = 16384
	maxCandidateLabelLen      = 64
	maxCandidateDigits        = 256
	maxPockWitnessBase        = 128
	unfactoredPenaltyBase     = 100000
	unfactoredPenaltyPerBit   = 100
	largeFactorPenalty        = 200
	largeFactorBitWeight      = 4
	smallFactorWeight         = 3
)

// WitnessScoreConfig controls bounded N-1 factorability scoring for candidate primes.
type WitnessScoreConfig struct {
	PrimorialBound uint64
	PollardIters   int
}

// WitnessScore captures deterministic Pocklington/Lucas certificate cost metrics for a candidate p.
// ProvenPrime is true only when p is deterministically proved prime (either p < 2^64 via Sinclair's
// deterministic Miller-Rabin set, or via an explicit Pocklington proof with F^2 > p and recursively
// proved prime factors). Probable-prime checks are used only as a fast composite pre-filter and
// never certify primality or Pocklington readiness.
type WitnessScore struct {
	P                *big.Int
	ProvenPrime      bool
	PocklingtonReady bool
	PocklingtonBase  uint64
	Cost             int
	SmallFactorCount int
	SmallSmoothBits  int
	LargeFactorCount int
	LargeFactorBits  int
	PollardSteps     int
	RemainingBits    int
}

// CandidateGroup holds a labeled ordered list of integer candidates for cheapest-witness selection.
type CandidateGroup struct {
	Label      string
	Candidates []*big.Int
}

// CheapestWitnessSpec configures cheapest-to-certify prime witness selection over candidate groups.
type CheapestWitnessSpec struct {
	CandidateLimit int
	PrimorialBound uint64
	PollardIters   int
	Groups         []CandidateGroup
}

// SelectedWitnessRow records the chosen lowest-cost proven prime witness and comparison against first-hit.
type SelectedWitnessRow struct {
	Label            string `json:"label,omitempty"`
	SelectedPrime    string `json:"selected_prime"`
	SelectedIndex    int    `json:"selected_index"`
	SelectedCost     int    `json:"selected_cost"`
	FirstPrime       string `json:"first_prime"`
	FirstIndex       int    `json:"first_index"`
	FirstPrimeCost   int    `json:"first_prime_cost"`
	EvaluatedPrimes  int    `json:"evaluated_primes"`
	PocklingtonReady bool   `json:"pocklington_ready"`
	PocklingtonBase  uint64 `json:"pocklington_base,omitempty"`
	SmallSmoothBits  int    `json:"small_smooth_bits"`
	LargeFactorCount int    `json:"large_factor_count"`
	LargeFactorBits  int    `json:"large_factor_bits"`
	PollardSteps     int    `json:"pollard_steps,omitempty"`
}

type rawCandidateGroup struct {
	Label      *string           `json:"label"`
	Candidates []json.RawMessage `json:"candidates"`
}

func defaultWitnessScoreConfig() WitnessScoreConfig {
	return WitnessScoreConfig{
		PrimorialBound: defaultPrimorialBound,
		PollardIters:   defaultPollardIters,
	}
}

// isProbablePrimeFilter is a fast composite pre-filter only. It never proves primality for n >= 2^64.
func isProbablePrimeFilter(n *big.Int) bool {
	if n == nil || n.Sign() <= 0 {
		return false
	}
	if n.IsUint64() {
		return isPrimeUint64(n.Uint64())
	}
	for _, p := range [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53} {
		if new(big.Int).Mod(n, new(big.Int).SetUint64(p)).Sign() == 0 {
			return false
		}
	}
	return n.ProbablyPrime(32)
}

// findPocklingtonBase searches for a base 2 <= a <= maxPockWitnessBase (with a < n)
// satisfying the Pocklington Fermat and GCD obligations for all distinct proven prime factors of F.
func findPocklingtonBase(n *big.Int, primeFactors []*big.Int) (uint64, bool) {
	if n == nil || n.Cmp(big.NewInt(3)) < 0 || len(primeFactors) == 0 {
		return 0, false
	}
	one := big.NewInt(1)
	nm1 := new(big.Int).Sub(n, one)
	aBig := new(big.Int)
	exp := new(big.Int)
	r := new(big.Int)
	g := new(big.Int)
	for a := uint64(2); a <= maxPockWitnessBase; a++ {
		aBig.SetUint64(a)
		if aBig.Cmp(n) >= 0 {
			break
		}
		if r.Exp(aBig, nm1, n).Cmp(one) != 0 {
			continue
		}
		ok := true
		for _, q := range primeFactors {
			exp.Quo(nm1, q)
			r.Exp(aBig, exp, n)
			if r.Sign() <= 0 {
				ok = false
				break
			}
			r.Sub(r, one)
			if g.GCD(nil, nil, r, n).Cmp(one) != 0 {
				ok = false
				break
			}
		}
		if ok {
			return a, true
		}
	}
	return 0, false
}

func buildPrimorial(bound uint64) (*big.Int, []uint64) {
	primes := smallPrimesUpTo(bound)
	prod := big.NewInt(1)
	for _, p := range primes {
		prod.Mul(prod, new(big.Int).SetUint64(p))
	}
	return prod, primes
}

// pollardBrentSplit attempts to find a non-trivial factor of odd composite n using deterministic
// Brent-Pollard rho within maxIters steps. Returns (factor, stepsUsed); factor is nil if none found.
func pollardBrentSplit(n *big.Int, maxIters int) (*big.Int, int) {
	if maxIters <= 0 || n == nil || n.Cmp(big.NewInt(4)) < 0 {
		return nil, 0
	}
	if n.Bit(0) == 0 {
		return big.NewInt(2), 1
	}
	one := big.NewInt(1)
	diff := new(big.Int)
	g := new(big.Int)
	q := new(big.Int)
	x := new(big.Int)
	y := new(big.Int)
	ys := new(big.Int)
	c := new(big.Int)

	const batchSize = 32
	stepsUsed := 0
	for seed := int64(1); seed <= 3 && stepsUsed < maxIters; seed++ {
		c.SetInt64(seed)
		y.SetInt64(seed + 1)
		g.Set(one)
		q.Set(one)
		r := 1
		for g.Cmp(one) == 0 && stepsUsed < maxIters {
			x.Set(y)
			for i := 0; i < r && stepsUsed < maxIters; i++ {
				y.Mul(y, y)
				y.Add(y, c)
				y.Mod(y, n)
				stepsUsed++
			}
			k := 0
			for k < r && g.Cmp(one) == 0 && stepsUsed < maxIters {
				ys.Set(y)
				lim := batchSize
				if r-k < lim {
					lim = r - k
				}
				for i := 0; i < lim && stepsUsed < maxIters; i++ {
					y.Mul(y, y)
					y.Add(y, c)
					y.Mod(y, n)
					diff.Sub(x, y)
					diff.Abs(diff)
					q.Mul(q, diff)
					q.Mod(q, n)
					stepsUsed++
				}
				g.GCD(nil, nil, q, n)
				k += lim
			}
			r <<= 1
		}
		if g.Cmp(n) == 0 {
			for stepsUsed < maxIters {
				ys.Mul(ys, ys)
				ys.Add(ys, c)
				ys.Mod(ys, n)
				diff.Sub(x, ys)
				diff.Abs(diff)
				g.GCD(nil, nil, diff, n)
				stepsUsed++
				if g.Cmp(one) > 0 {
					break
				}
			}
		}
		if g.Cmp(one) > 0 && g.Cmp(n) < 0 {
			return new(big.Int).Set(g), stepsUsed
		}
	}
	return nil, stepsUsed
}

// ScorePrimeWitness scores a candidate integer p by cheap p-1 factorability using a primorial GCD pass
// followed by bounded Brent-Pollard rho splitting toward a verified Pocklington proof F*F > p.
func ScorePrimeWitness(p *big.Int, cfg WitnessScoreConfig) WitnessScore {
	primBound := cfg.PrimorialBound
	if primBound < minPrimorialBound || primBound > maxPrimorialBound {
		primBound = defaultPrimorialBound
	}
	primorial, smallPrimes := buildPrimorial(primBound)
	globalBudget := maxAggregatePollardBudget
	return scorePrimeWitnessWithPrimorial(p, primorial, smallPrimes, cfg.PollardIters, 0, &globalBudget)
}

func scorePrimeWitnessWithPrimorial(p, primorial *big.Int, smallPrimes []uint64, pollardIters, depth int, globalBudget *int) WitnessScore {
	if pollardIters < 0 {
		pollardIters = 0
	}
	if pollardIters > maxPollardIters {
		pollardIters = maxPollardIters
	}
	one := big.NewInt(1)
	if p == nil || p.Cmp(big.NewInt(2)) < 0 {
		score := WitnessScore{Cost: unfactoredPenaltyBase * 10}
		if p != nil {
			score.P = new(big.Int).Set(p)
		}
		return score
	}
	score := WitnessScore{
		P: new(big.Int).Set(p),
	}
	if p.Cmp(big.NewInt(2)) == 0 {
		score.ProvenPrime = true
		score.PocklingtonReady = true
		score.Cost = 2
		return score
	}
	if !isProbablePrimeFilter(p) {
		score.Cost = unfactoredPenaltyBase * 10
		return score
	}

	rem := new(big.Int).Sub(p, one)
	factored := big.NewInt(1)
	smallSmooth := big.NewInt(1)
	smallCount := 0
	seenFactors := make(map[string]struct{})
	primeFactors := make([]*big.Int, 0, 8)
	recordFactor := func(q *big.Int) {
		key := q.Text(16)
		if _, ok := seenFactors[key]; !ok {
			seenFactors[key] = struct{}{}
			primeFactors = append(primeFactors, new(big.Int).Set(q))
		}
	}

	// Stage 1: primorial GCD pre-screen + trial division over proven small primes dividing the GCD.
	g := new(big.Int).GCD(nil, nil, rem, primorial)
	if g.Cmp(one) > 0 {
		qBig := new(big.Int)
		rBig := new(big.Int)
		for _, sp := range smallPrimes {
			if g.Cmp(one) == 0 {
				break
			}
			qBig.SetUint64(sp)
			rBig.Mod(g, qBig)
			if rBig.Sign() != 0 {
				continue
			}
			g.Quo(g, qBig)
			smallCount++
			recordFactor(qBig)
			for {
				rBig.Mod(rem, qBig)
				if rBig.Sign() != 0 {
					break
				}
				rem.Quo(rem, qBig)
				factored.Mul(factored, qBig)
				smallSmooth.Mul(smallSmooth, qBig)
			}
		}
	}

	score.SmallFactorCount = smallCount
	if smallSmooth.Cmp(one) > 0 {
		score.SmallSmoothBits = smallSmooth.BitLen()
	}

	// Stage 2: bounded Brent-Pollard rho until Pocklington threshold F*F > p or budget exhausted.
	// Only deterministically proved prime factors (< 2^64 Sinclair or recursively Pocklington-proved)
	// are accumulated into factored.
	pockBoundMet := func() bool {
		return new(big.Int).Mul(factored, factored).Cmp(p) > 0
	}

	largeCount := 0
	largeBits := 0
	pollardStepsTotal := 0
	remainingIters := pollardIters
	if globalBudget != nil && remainingIters > *globalBudget {
		remainingIters = *globalBudget
	}
	workQueue := []*big.Int{}
	if rem.Cmp(one) > 0 && !pockBoundMet() {
		workQueue = append(workQueue, new(big.Int).Set(rem))
	}

	unfactored := big.NewInt(1)
	for len(workQueue) > 0 && !pockBoundMet() {
		cur := workQueue[len(workQueue)-1]
		workQueue = workQueue[:len(workQueue)-1]
		if cur.Cmp(one) <= 0 {
			continue
		}
		if cur.IsUint64() && isPrimeUint64(cur.Uint64()) {
			largeCount++
			largeBits += cur.BitLen()
			factored.Mul(factored, cur)
			recordFactor(cur)
			continue
		}
		if !cur.IsUint64() && isProbablePrimeFilter(cur) {
			if depth < maxPockDepth && remainingIters > 0 && (globalBudget == nil || *globalBudget > 0) {
				subBudget := remainingIters / 2
				if subBudget < 1 {
					subBudget = 1
				}
				if globalBudget != nil && subBudget > *globalBudget {
					subBudget = *globalBudget
				}
				beforeGlobal := 0
				if globalBudget != nil {
					beforeGlobal = *globalBudget
				}
				sub := scorePrimeWitnessWithPrimorial(cur, primorial, smallPrimes, subBudget, depth+1, globalBudget)
				pollardStepsTotal += sub.PollardSteps
				if globalBudget != nil {
					spent := beforeGlobal - *globalBudget
					if spent > 0 {
						remainingIters -= spent
						if remainingIters < 0 {
							remainingIters = 0
						}
					}
				}
				if sub.ProvenPrime {
					largeCount += 1 + sub.LargeFactorCount
					largeBits += cur.BitLen() + sub.LargeFactorBits
					factored.Mul(factored, cur)
					recordFactor(cur)
					continue
				}
			}
			// Unproved > 2^64 cofactor is NEVER counted into factored.
			unfactored.Mul(unfactored, cur)
			continue
		}
		if remainingIters <= 0 || (globalBudget != nil && *globalBudget <= 0) {
			unfactored.Mul(unfactored, cur)
			continue
		}
		budget := remainingIters
		if globalBudget != nil && budget > *globalBudget {
			budget = *globalBudget
		}
		if budget > 512 && len(workQueue) > 0 {
			budget = 512
		}
		d, stepsUsed := pollardBrentSplit(cur, budget)
		if stepsUsed < 1 {
			stepsUsed = 1
		}
		pollardStepsTotal += stepsUsed
		remainingIters -= stepsUsed
		if remainingIters < 0 {
			remainingIters = 0
		}
		if globalBudget != nil {
			*globalBudget -= stepsUsed
			if *globalBudget < 0 {
				*globalBudget = 0
			}
		}
		if d == nil {
			unfactored.Mul(unfactored, cur)
			continue
		}
		other := new(big.Int).Quo(cur, d)
		// Process smaller factor first so smooth/medium factors accumulate toward F*F > p quickly.
		if d.Cmp(other) <= 0 {
			workQueue = append(workQueue, other, d)
		} else {
			workQueue = append(workQueue, d, other)
		}
	}
	for _, leftover := range workQueue {
		if leftover.Cmp(one) > 0 {
			unfactored.Mul(unfactored, leftover)
		}
	}

	pockVerified := false
	var witnessBase uint64
	if pockBoundMet() && len(primeFactors) > 0 {
		if base, ok := findPocklingtonBase(p, primeFactors); ok {
			pockVerified = true
			witnessBase = base
		}
	}

	score.LargeFactorCount = largeCount
	score.LargeFactorBits = largeBits
	score.PollardSteps = pollardStepsTotal
	score.PocklingtonReady = pockVerified
	score.PocklingtonBase = witnessBase
	score.ProvenPrime = (p.IsUint64() && isPrimeUint64(p.Uint64())) || pockVerified
	if !score.PocklingtonReady && unfactored.Cmp(one) > 0 {
		score.RemainingBits = unfactored.BitLen()
	}

	cost := largeCount*largeFactorPenalty + largeBits*largeFactorBitWeight + smallCount*smallFactorWeight + pollardStepsTotal + p.BitLen()
	if !score.PocklingtonReady {
		cost += unfactoredPenaltyBase + score.RemainingBits*unfactoredPenaltyPerBit
	}
	score.Cost = cost
	return score
}

func parseCheapestWitness(candidateLimit *int, primorialBound *uint64, pollardIters *int, rawGroups []rawCandidateGroup) (*CheapestWitnessSpec, error) {
	spec := &CheapestWitnessSpec{
		CandidateLimit: defaultCandidateLimit,
		PrimorialBound: defaultPrimorialBound,
		PollardIters:   defaultPollardIters,
	}
	if candidateLimit != nil {
		if *candidateLimit < 1 || *candidateLimit > maxCandidateLimit {
			return nil, fmt.Errorf("candidate_limit %d must be in 1..%d", *candidateLimit, maxCandidateLimit)
		}
		spec.CandidateLimit = *candidateLimit
	}
	if primorialBound != nil {
		if *primorialBound < minPrimorialBound || *primorialBound > maxPrimorialBound {
			return nil, fmt.Errorf("primorial_bound %d must be in %d..%d", *primorialBound, minPrimorialBound, maxPrimorialBound)
		}
		spec.PrimorialBound = *primorialBound
	}
	if pollardIters != nil {
		if *pollardIters < 0 || *pollardIters > maxPollardIters {
			return nil, fmt.Errorf("pollard_iters %d must be in 0..%d", *pollardIters, maxPollardIters)
		}
		spec.PollardIters = *pollardIters
	}
	if len(rawGroups) == 0 || len(rawGroups) > maxCandidateGroups {
		return nil, fmt.Errorf("candidate_groups count %d must be in 1..%d", len(rawGroups), maxCandidateGroups)
	}
	totalCands := 0
	spec.Groups = make([]CandidateGroup, len(rawGroups))
	for i, rg := range rawGroups {
		var label string
		if rg.Label != nil {
			label = strings.TrimSpace(*rg.Label)
			if len(label) > maxCandidateLabelLen {
				return nil, fmt.Errorf("candidate_groups[%d].label exceeds %d bytes", i, maxCandidateLabelLen)
			}
			for j := 0; j < len(label); j++ {
				if label[j] < 0x20 || label[j] > 0x7e {
					return nil, fmt.Errorf("candidate_groups[%d].label must be printable ASCII", i)
				}
			}
		}
		if len(rg.Candidates) == 0 || len(rg.Candidates) > maxCandidatesPerGroup {
			return nil, fmt.Errorf("candidate_groups[%d].candidates count %d must be in 1..%d", i, len(rg.Candidates), maxCandidatesPerGroup)
		}
		totalCands += len(rg.Candidates)
		if totalCands > maxTotalCandidates {
			return nil, fmt.Errorf("total candidates across candidate_groups exceeds cap %d", maxTotalCandidates)
		}
		cands := make([]*big.Int, len(rg.Candidates))
		for j, raw := range rg.Candidates {
			v, err := parseBigUint(raw)
			if err != nil {
				return nil, fmt.Errorf("candidate_groups[%d].candidates[%d]: %w", i, j, err)
			}
			if len(v.String()) > maxCandidateDigits {
				return nil, fmt.Errorf("candidate_groups[%d].candidates[%d] exceeds %d digits", i, j, maxCandidateDigits)
			}
			cands[j] = v
		}
		spec.Groups[i] = CandidateGroup{Label: label, Candidates: cands}
	}
	if int64(totalCands)*int64(spec.PollardIters) > maxAggregatePollardBudget {
		return nil, fmt.Errorf("aggregate Pollard budget %d (%d total candidates * %d pollard_iters) exceeds cap %d",
			int64(totalCands)*int64(spec.PollardIters), totalCands, spec.PollardIters, maxAggregatePollardBudget)
	}
	return spec, nil
}

func verifyCheapestWitness(spec *CheapestWitnessSpec, res Result) Result {
	res.OK = false
	if spec == nil || len(spec.Groups) == 0 {
		res.Reason = "invalid_candidate_groups"
		res.Detail = "cheapest_witness requires at least one candidate group"
		return res
	}
	primBound := spec.PrimorialBound
	if primBound < minPrimorialBound || primBound > maxPrimorialBound {
		primBound = defaultPrimorialBound
	}
	candLimit := spec.CandidateLimit
	if candLimit < 1 {
		candLimit = defaultCandidateLimit
	}
	if candLimit > maxCandidateLimit {
		candLimit = maxCandidateLimit
	}
	primorial, smallPrimes := buildPrimorial(primBound)
	globalBudget := maxAggregatePollardBudget
	rows := make([]SelectedWitnessRow, 0, len(spec.Groups))

	for i, grp := range spec.Groups {
		var firstScore, bestScore WitnessScore
		firstIdx := -1
		bestIdx := -1
		evaluated := 0

		for j, cand := range grp.Candidates {
			if !isProbablePrimeFilter(cand) {
				continue
			}
			sc := scorePrimeWitnessWithPrimorial(cand, primorial, smallPrimes, spec.PollardIters, 0, &globalBudget)
			if !sc.ProvenPrime {
				continue
			}
			evaluated++
			if firstIdx < 0 {
				firstIdx = j
				firstScore = sc
				bestIdx = j
				bestScore = sc
			} else if sc.Cost < bestScore.Cost {
				bestIdx = j
				bestScore = sc
			}
			if evaluated >= candLimit {
				break
			}
		}

		if firstIdx < 0 {
			res.Reason = "no_prime_candidate"
			if grp.Label != "" {
				res.Detail = fmt.Sprintf("candidate_groups[%d] (%s) contains no deterministically proved prime candidate", i, grp.Label)
			} else {
				res.Detail = fmt.Sprintf("candidate_groups[%d] contains no deterministically proved prime candidate", i)
			}
			return res
		}

		rows = append(rows, SelectedWitnessRow{
			Label:            grp.Label,
			SelectedPrime:    bestScore.P.String(),
			SelectedIndex:    bestIdx,
			SelectedCost:     bestScore.Cost,
			FirstPrime:       firstScore.P.String(),
			FirstIndex:       firstIdx,
			FirstPrimeCost:   firstScore.Cost,
			EvaluatedPrimes:  evaluated,
			PocklingtonReady: bestScore.PocklingtonReady,
			PocklingtonBase:  bestScore.PocklingtonBase,
			SmallSmoothBits:  bestScore.SmallSmoothBits,
			LargeFactorCount: bestScore.LargeFactorCount,
			LargeFactorBits:  bestScore.LargeFactorBits,
			PollardSteps:     bestScore.PollardSteps,
		})
	}

	res.OK = true
	res.SelectedWitnesses = rows
	res.WitnessCount = len(rows)
	return res
}
