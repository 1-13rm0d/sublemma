package main

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"
)

var (
	ErrBudgetExceeded = errors.New("certificate tree budget exceeded")
	ErrInconclusive   = errors.New("certificate search inconclusive")
)

// TreeNode is a certificate instruction. Slots are zero-based. SP partitions
// a prime interval at Mid; SE isolates the least admissible exponent.
type TreeNode struct {
	Kind    string    `json:"kind"`
	Slot    int       `json:"slot,omitempty"`
	Divisor uint64    `json:"divisor,omitempty"`
	Primes  []uint64  `json:"primes,omitempty"`
	Mid     uint64    `json:"mid,omitempty"`
	Left    *TreeNode `json:"left,omitempty"`
	Right   *TreeNode `json:"right,omitempty"`
}

// VerifyStats counts logical tree occurrences, including repeated subtrees.
type VerifyStats struct {
	NodeCount  int
	LeafCounts map[string]int
}

// sigmaPrimePower computes the mode's divisor sum and p^e exactly. Invalid
// arguments are rejected before allocating arbitrary-precision integers.
func (s Spec) sigmaPrimePower(p, e uint64) (sigma, pow *big.Int) {
	if p < 2 || p > maxPrimeBound || e > maxExpBound {
		return nil, nil
	}

	base := new(big.Int).SetUint64(p)
	if s.Mode == "unitary_perfect" {
		pow = new(big.Int).Exp(base, new(big.Int).SetUint64(e), nil)
		return new(big.Int).Add(pow, big.NewInt(1)), pow
	}
	sigma = big.NewInt(1)
	pow = big.NewInt(1)
	for i := uint64(0); i < e; i++ {
		pow.Mul(pow, base)
		sigma.Add(sigma, pow)
	}
	return sigma, pow
}

// multiplyRatio multiplies a positive rational by n/d, reducing after each
// slot. The arguments n and d are not modified.
func multiplyRatio(num, den, n, d *big.Int) {
	num.Mul(num, n)
	den.Mul(den, d)
	g := new(big.Int).GCD(nil, nil, num, den)
	num.Quo(num, g)
	den.Quo(den, g)
}

// boxBounds returns exact lower and upper bounds for the abundance ratio.
// Both ratios decrease with the prime. Only the ordinary geometric sum
// increases with the exponent.
func (spec Spec) boxBounds(box []SlotBound) (minNum, minDen, maxNum, maxDen *big.Int) {
	if len(box) == 0 || len(box) > maxPrimeSlots {
		return nil, nil, nil, nil
	}
	for _, b := range box {
		if b.MinPrime < 2 || b.MinPrime > maxPrimeBound ||
			b.MaxPrime > maxPrimeBound ||
			(b.MaxPrime != 0 && b.MaxPrime < b.MinPrime) ||
			b.MinExp < 1 || b.MinExp > maxExpBound ||
			b.MaxExp > maxExpBound ||
			(b.MaxExp != 0 && b.MaxExp < b.MinExp) {
			return nil, nil, nil, nil
		}
	}

	minNum, minDen = big.NewInt(1), big.NewInt(1)
	maxNum, maxDen = big.NewInt(1), big.NewInt(1)

	for _, b := range box {
		if spec.Mode == "unitary_perfect" {
			// 1 + 1/p^e decreases in both coordinates. Either infinite
			// endpoint makes the lower factor one.
			if b.MaxPrime != 0 && b.MaxExp != 0 {
				n, d := spec.sigmaPrimePower(b.MaxPrime, b.MaxExp)
				multiplyRatio(minNum, minDen, n, d)
			}
			n, d := spec.sigmaPrimePower(b.MinPrime, b.MinExp)
			multiplyRatio(maxNum, maxDen, n, d)
			continue
		}
		if b.MaxPrime != 0 {
			n, d := spec.sigmaPrimePower(b.MaxPrime, b.MinExp)
			multiplyRatio(minNum, minDen, n, d)
		}

		if b.MaxExp != 0 {
			n, d := spec.sigmaPrimePower(b.MinPrime, b.MaxExp)
			multiplyRatio(maxNum, maxDen, n, d)
		} else {
			n := new(big.Int).SetUint64(b.MinPrime)
			d := new(big.Int).SetUint64(b.MinPrime - 1)
			multiplyRatio(maxNum, maxDen, n, d)
		}
	}

	return minNum, minDen, maxNum, maxDen
}

// checkLeafU excludes the entire box using an upper abundance bound.
func checkLeafU(spec Spec, box []SlotBound) bool {
	_, _, maxNum, maxDen := spec.boxBounds(box)
	if maxNum == nil {
		return false
	}

	switch spec.Mode {
	case "quasi_perfect":
		return maxNum.Cmp(new(big.Int).Lsh(maxDen, 1)) <= 0
	case "odd_perfect", "odd_weird", "unitary_perfect":
		return maxNum.Cmp(new(big.Int).Lsh(maxDen, 1)) < 0
	case "ratio_window":
		if spec.TargetLoNum == 0 || spec.TargetLoDen == 0 {
			return false
		}
		left := new(big.Int).Mul(maxNum, new(big.Int).SetUint64(spec.TargetLoDen))
		right := new(big.Int).Mul(maxDen, new(big.Int).SetUint64(spec.TargetLoNum))
		return left.Cmp(right) < 0
	default:
		return false
	}
}

// checkLeafL excludes the entire box using a lower abundance bound or a
// proper fixed divisor whose abundance is already at least two.
func checkLeafL(spec Spec, box []SlotBound) bool {
	switch spec.Mode {
	case "odd_perfect", "unitary_perfect":
		minNum, minDen, _, _ := spec.boxBounds(box)
		return minNum != nil && minNum.Cmp(new(big.Int).Lsh(minDen, 1)) > 0

	case "quasi_perfect":
		minNum, minDen, _, _ := spec.boxBounds(box)
		if minNum == nil {
			return false
		}
		minN := big.NewInt(1)
		for _, b := range box {
			_, pow := spec.sigmaPrimePower(b.MinPrime, b.MinExp)
			if pow == nil {
				return false
			}
			minN.Mul(minN, pow)
		}

		left := new(big.Int).Mul(minNum, minN)
		right := new(big.Int).Lsh(minN, 1)
		right.Add(right, big.NewInt(1))
		right.Mul(right, minDen)
		return left.Cmp(right) > 0

	case "odd_weird":
		if len(box) < minPrimeSlots || len(box) > maxPrimeSlots {
			return false
		}
		count := 0
		for _, b := range box {
			if b.MinPrime == b.MaxPrime && b.MinExp == b.MaxExp {
				count++
			}
		}
		if count == 0 || count == len(box) {
			return false
		}

		fixedNum, fixedDen := big.NewInt(1), big.NewInt(1)
		for _, b := range box {
			if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp {
				continue
			}
			if b.MinExp == 0 {
				return false
			}
			n, d := spec.sigmaPrimePower(b.MinPrime, b.MinExp)
			if n == nil {
				return false
			}
			multiplyRatio(fixedNum, fixedDen, n, d)
		}
		return fixedNum.Cmp(new(big.Int).Lsh(fixedDen, 1)) >= 0

	case "ratio_window":
		if spec.TargetHiNum == 0 || spec.TargetHiDen == 0 {
			return false
		}
		minNum, minDen, _, _ := spec.boxBounds(box)
		if minNum == nil {
			return false
		}
		left := new(big.Int).Mul(minNum, new(big.Int).SetUint64(spec.TargetHiDen))
		right := new(big.Int).Mul(minDen, new(big.Int).SetUint64(spec.TargetHiNum))
		return left.Cmp(right) > 0

	default:
		return false
	}
}

// checkLeafN witnesses that a fixed prime coordinate is composite.
func checkLeafN(box []SlotBound, slot int, divisor uint64) bool {
	if slot < 0 || slot >= len(box) {
		return false
	}
	b := box[slot]
	return b.MinPrime == b.MaxPrime &&
		divisor > 1 && divisor < b.MinPrime &&
		b.MinPrime%divisor == 0
}

// checkLeafX witnesses the forbidden divisibility of a fixed sigma factor.
func checkLeafX(spec Spec, box []SlotBound, slot int) bool {
	if slot < 0 || slot >= len(box) {
		return false
	}
	b := box[slot]
	if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp || b.MinExp == 0 {
		return false
	}
	sigma, _ := spec.sigmaPrimePower(b.MinPrime, b.MinExp)
	if sigma == nil {
		return false
	}
	if spec.Mode == "odd_perfect" {
		if new(big.Int).Mod(sigma, big.NewInt(4)).Sign() == 0 {
			return true
		}
		for _, m := range spec.ForbiddenSigmaMods {
			if m >= 2 && m <= maxModulus && new(big.Int).Mod(sigma, new(big.Int).SetUint64(m)).Sign() == 0 {
				return true
			}
		}
		return false
	}
	if spec.ForbiddenSigmaMod < 2 || spec.ForbiddenSigmaMod > maxModulus {
		return false
	}
	mod := new(big.Int).SetUint64(spec.ForbiddenSigmaMod)
	return new(big.Int).Mod(sigma, mod).Sign() == 0
}

// checkLeafF witnesses an odd prime divisor r of sigma(p^e) at a fixed slot
// that cannot fit into any other slot's prime interval or Euler parity.
func checkLeafF(spec Spec, box []SlotBound, slot int, r uint64) bool {
	if spec.Mode != "odd_perfect" || slot < 0 || slot >= len(box) {
		return false
	}
	if r < 3 || r > maxPrimeBound || r%2 == 0 || smallestDivisor(r) != 0 {
		return false
	}
	b := box[slot]
	if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp || b.MinExp == 0 {
		return false
	}
	if r == b.MinPrime {
		return false
	}
	sigma, _ := spec.sigmaPrimePower(b.MinPrime, b.MinExp)
	if sigma == nil || new(big.Int).Mod(sigma, new(big.Int).SetUint64(r)).Sign() != 0 {
		return false
	}
	for j, other := range box {
		if j == slot {
			continue
		}
		if r < other.MinPrime {
			continue
		}
		if other.MaxPrime != 0 && r > other.MaxPrime {
			continue
		}
		if spec.EulerSlot != nil && j == *spec.EulerSlot && r%4 != 1 {
			continue
		}
		return false
	}
	return true
}

func findForcingPrime(spec Spec, box []SlotBound) (int, uint64, bool) {
	if spec.Mode != "odd_perfect" {
		return 0, 0, false
	}
	for i, b := range box {
		if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp || b.MinExp == 0 {
			continue
		}
		sigma, _ := spec.sigmaPrimePower(b.MinPrime, b.MinExp)
		if sigma == nil {
			continue
		}
		// Bounded trial division for small forced odd prime divisors of sigma(p^e).
		rem := new(big.Int).Set(sigma)
		for rem.Bit(0) == 0 {
			rem.Rsh(rem, 1)
		}
		for r := uint64(3); r <= 10000 && rem.Cmp(big.NewInt(1)) > 0; r += 2 {
			if smallestDivisor(r) != 0 {
				continue
			}
			rb := new(big.Int).SetUint64(r)
			if new(big.Int).Mod(rem, rb).Sign() == 0 {
				for new(big.Int).Mod(rem, rb).Sign() == 0 {
					rem.Quo(rem, rb)
				}
				if checkLeafF(spec, box, i, r) {
					return i, r, true
				}
			}
		}
		if rem.Cmp(big.NewInt(1)) > 0 && rem.IsUint64() {
			r := rem.Uint64()
			if r <= maxPrimeBound && checkLeafF(spec, box, i, r) {
				return i, r, true
			}
		}
	}
	return 0, 0, false
}

// checkLeafJ verifies the joint prime multiplicity upper bound at recipient slot r
// in odd_perfect mode: every other slot must have finite prime/exponent upper bounds,
// Q = box[r].MinPrime >= 3, and the sum of individual multiplicity caps
// b_i = max { b >= 0 : Q^b <= sigma(P_i^{E_i}) } (geometric sum 1 + P_i + ... + P_i^{E_i})
// minus (m - 1) for each (e, b_i) group of m > 0 sources with fixed even exponent
// e >= 4 and positive cap b_i must be strictly less than box[r].MinExp. Small-root
// counting gives (e/2+2)*(e/2+1)/2 > e+1 (e=2 is excluded because 7,11 both send 19^1).
func checkLeafJ(spec Spec, box []SlotBound, r int) bool {
	if spec.Mode != "odd_perfect" || r < 0 || r >= len(box) {
		return false
	}
	qMin := box[r].MinPrime
	if qMin < 3 {
		return false
	}
	qb := new(big.Int).SetUint64(qMin)
	type groupKey struct {
		e uint64
		b uint64
	}
	groups := make(map[groupKey]uint64)
	var totalCap uint64
	for i, s := range box {
		if i == r {
			continue
		}
		if s.MaxPrime == 0 || s.MaxExp == 0 {
			return false
		}
		sigma, _ := spec.sigmaPrimePower(s.MaxPrime, s.MaxExp)
		if sigma == nil {
			return false
		}
		b := rawCap(sigma, qb)
		totalCap += b
		if b > 0 && s.MinExp == s.MaxExp && s.MinExp >= 4 && s.MinExp%2 == 0 {
			groups[groupKey{e: s.MinExp, b: b}]++
		}
	}
	var discount uint64
	for _, count := range groups {
		if count > 1 {
			discount += count - 1
		}
	}
	return totalCap-discount < box[r].MinExp
}

func findJointMultiplicityRecipient(spec Spec, box []SlotBound) (int, bool) {
	if spec.Mode != "odd_perfect" {
		return 0, false
	}
	for r := range box {
		if checkLeafJ(spec, box, r) {
			return r, true
		}
	}
	return 0, false
}

const maxOrderPrimes = 8

// orderSupportMask returns the bitmask of primes in hs dividing t = e + 1 when
// every prime divisor of t belongs to hs (and 0 otherwise, meaning unfiltered).
func orderSupportMask(t uint64, hs []uint64) uint64 {
	if t <= 1 {
		return 0
	}
	rem := t
	var mask uint64
	for k, h := range hs {
		if rem%h == 0 {
			mask |= 1 << uint(k)
			for rem%h == 0 {
				rem /= h
			}
		}
	}
	if rem != 1 {
		return 0
	}
	return mask
}

// checkLeafO combines order restrictions across fixed positive even-exponent
// sources at a single variable odd recipient slot r (3 <= Q <= q <= R) with
// J's valuation caps and (e, b_i) group discounts.
func checkLeafO(spec Spec, box []SlotBound, r int, hs []uint64) bool {
	if spec.Mode != "odd_perfect" || r < 0 || r >= len(box) {
		return false
	}
	qMin := box[r].MinPrime
	qMax := box[r].MaxPrime
	minExp := box[r].MinExp
	if qMin < 3 || qMax == 0 || qMax < qMin || minExp == 0 {
		return false
	}
	if len(hs) == 0 || len(hs) > maxOrderPrimes {
		return false
	}
	for i, h := range hs {
		if h < 3 || h >= qMin || h > maxPrimeBound || h%2 == 0 || smallestDivisor(h) != 0 {
			return false
		}
		if i > 0 && h <= hs[i-1] {
			return false
		}
	}

	type sourceInfo struct {
		cap         uint64
		exp         uint64
		isGroup     bool
		supportMask uint64
	}
	qb := new(big.Int).SetUint64(qMin)
	sources := make([]sourceInfo, 0, len(box)-1)
	for i, s := range box {
		if i == r {
			continue
		}
		if s.MaxPrime == 0 || s.MaxExp == 0 {
			return false
		}
		sigma, _ := spec.sigmaPrimePower(s.MaxPrime, s.MaxExp)
		if sigma == nil {
			return false
		}
		b := rawCap(sigma, qb)
		var sup uint64
		fixedEven := s.MinExp == s.MaxExp && s.MaxExp > 0 && s.MaxExp%2 == 0
		if fixedEven {
			sup = orderSupportMask(s.MaxExp+1, hs)
		}
		isGroup := b > 0 && fixedEven && s.MaxExp >= 4
		sources = append(sources, sourceInfo{
			cap:         b,
			exp:         s.MaxExp,
			isGroup:     isGroup,
			supportMask: sup,
		})
	}

	type groupKey struct {
		e uint64
		b uint64
	}
	rMinus1 := qMax - 1
	qMinus2 := qMin - 2
	totalSubsets := 1 << uint(len(hs))
	retained := false
	var maxCap uint64

	for mask := 0; mask < totalSubsets; mask++ {
		// Compute m = 2 * prod_{k in mask} hs[k] with capping against R - 1.
		m := uint64(2)
		overflow := m > rMinus1
		if !overflow {
			for k, h := range hs {
				if (mask>>uint(k))&1 == 0 {
					continue
				}
				if m > rMinus1/h {
					overflow = true
					break
				}
				m *= h
			}
		}
		if overflow || (rMinus1/m) <= (qMinus2/m) {
			continue
		}
		retained = true
		var total uint64
		groups := make(map[groupKey]uint64)
		for _, src := range sources {
			if src.supportMask != 0 && (src.supportMask&uint64(mask)) == 0 {
				continue
			}
			total += src.cap
			if src.isGroup {
				groups[groupKey{e: src.exp, b: src.cap}]++
			}
		}
		var discount uint64
		for _, count := range groups {
			if count > 1 {
				discount += count - 1
			}
		}
		capVal := total - discount
		if capVal > maxCap {
			maxCap = capVal
		}
	}
	return retained && maxCap < minExp
}

func findOrderRestrictedRecipient(spec Spec, box []SlotBound) (int, []uint64, bool) {
	if spec.Mode != "odd_perfect" {
		return 0, nil, false
	}
	for r, sr := range box {
		qMin := sr.MinPrime
		qMax := sr.MaxPrime
		if qMin < 3 || qMax == 0 || qMax < qMin || sr.MinExp == 0 {
			continue
		}
		// Require finite upper bounds on every other slot before scanning divisors.
		allFinite := true
		qb := new(big.Int).SetUint64(qMin)
		freq := make(map[uint64]int)
		for i, s := range box {
			if i == r {
				continue
			}
			if s.MaxPrime == 0 || s.MaxExp == 0 {
				allFinite = false
				break
			}
			if s.MinExp != s.MaxExp || s.MaxExp == 0 || s.MaxExp%2 != 0 {
				continue
			}
			sigma, _ := spec.sigmaPrimePower(s.MaxPrime, s.MaxExp)
			if sigma == nil || sigma.Cmp(qb) < 0 {
				continue
			}
			t := s.MaxExp + 1
			for d := uint64(3); d <= t/d; d += 2 {
				if t%d == 0 {
					if d < qMin && smallestDivisor(d) == 0 {
						freq[d]++
					}
					for t%d == 0 {
						t /= d
					}
				}
			}
			if t >= 3 && t < qMin && t%2 != 0 && t <= maxPrimeBound && smallestDivisor(t) == 0 {
				freq[t]++
			}
		}
		if !allFinite || len(freq) == 0 {
			continue
		}
		cands := make([]uint64, 0, len(freq))
		for p := range freq {
			cands = append(cands, p)
		}
		sort.Slice(cands, func(i, j int) bool {
			if freq[cands[i]] != freq[cands[j]] {
				return freq[cands[i]] > freq[cands[j]]
			}
			return cands[i] < cands[j]
		})
		if len(cands) > maxOrderPrimes {
			cands = cands[:maxOrderPrimes]
		}
		sort.Slice(cands, func(i, j int) bool { return cands[i] < cands[j] })
		if checkLeafO(spec, box, r, cands) {
			return r, cands, true
		}
	}
	return 0, nil, false
}

func orderHitsInterval(l, h, d uint64) bool {
	if l <= d && d <= h {
		return true
	}
	twoD := 2 * d
	return (h-1)/twoD > (l-2)/twoD
}

// orderAllowsInterval returns true if a source with fixed positive even exponent e
// could have an odd prime divisor q in [l, h] dividing sigma(p^e). By order theory
// (Nielsen 2006), either q | (e+1) or some odd prime l_p | (e+1) satisfies 2*l_p | (q-1).
// Returns true (edge preserved) on any invalid/unbounded input.
func orderAllowsInterval(e, l, h uint64) bool {
	if e == 0 || e%2 != 0 || l < 2 || h == 0 || h < l || e >= maxExpBound {
		return true
	}
	rem := e + 1
	for d := uint64(3); d <= rem/d; d += 2 {
		if rem%d == 0 {
			if orderHitsInterval(l, h, d) {
				return true
			}
			for rem%d == 0 {
				rem /= d
			}
		}
	}
	if rem > 1 {
		return orderHitsInterval(l, h, rem)
	}
	return false
}

// canExcludeEdgeWithSigma returns true if the directed divisor-sum edge src -> dst
// is provably impossible over the box via either:
//  1. size bound: finite src upper bounds satisfy sigma(P, E) < L, or
//  2. order bound: fixed positive even src exponent and finite dst interval [L, H]
//     where no odd prime factor l | (e+1) satisfies l in [L, H] or q = 1 (mod 2l).
//
// Any missing bound or failed arithmetic preserves the edge (returns false).
func canExcludeEdgeWithSigma(src, dst SlotBound, sigma *big.Int) bool {
	if sigma != nil && dst.MinPrime > 0 && sigma.Cmp(new(big.Int).SetUint64(dst.MinPrime)) < 0 {
		return true
	}
	if src.MinExp == src.MaxExp && src.MaxExp > 0 && src.MaxExp%2 == 0 &&
		dst.MinPrime >= 2 && dst.MaxPrime > 0 && dst.MaxPrime >= dst.MinPrime {
		if !orderAllowsInterval(src.MaxExp, dst.MinPrime, dst.MaxPrime) {
			return true
		}
	}
	return false
}

// checkLeafC verifies that cut is a nonempty proper strictly-increasing list of
// slot indices in bounds with no possible incoming divisor-sum edge from outside.
func checkLeafC(spec Spec, box []SlotBound, cut []uint64) bool {
	n := len(box)
	if spec.Mode != "odd_perfect" || n < 2 || len(cut) == 0 || len(cut) >= n {
		return false
	}
	inCut := make([]bool, n)
	for k, j := range cut {
		if j >= uint64(n) {
			return false
		}
		if k > 0 && j <= cut[k-1] {
			return false
		}
		inCut[j] = true
	}
	for i, src := range box {
		if inCut[i] {
			continue
		}
		var sigma *big.Int
		if src.MaxPrime > 0 && src.MaxExp > 0 {
			sigma, _ = spec.sigmaPrimePower(src.MaxPrime, src.MaxExp)
		}
		for _, j := range cut {
			if !canExcludeEdgeWithSigma(src, box[j], sigma) {
				return false
			}
		}
	}
	return true
}

// findDirectedCut computes the overestimate divisor-sum graph once per box and
// returns a deterministic source SCC (least minimum slot among source SCCs) when
// the condensation graph has more than one SCC.
func findDirectedCut(spec Spec, box []SlotBound) ([]uint64, bool) {
	n := len(box)
	if spec.Mode != "odd_perfect" || n < 2 {
		return nil, false
	}
	sigmas := make([]*big.Int, n)
	for i, src := range box {
		if src.MaxPrime > 0 && src.MaxExp > 0 {
			sigmas[i], _ = spec.sigmaPrimePower(src.MaxPrime, src.MaxExp)
		}
	}
	reach := make([][]bool, n)
	for i := range box {
		row := make([]bool, n)
		row[i] = true
		for j := range box {
			if i == j {
				continue
			}
			if !canExcludeEdgeWithSigma(box[i], box[j], sigmas[i]) {
				row[j] = true
			}
		}
		reach[i] = row
	}
	for k := 0; k < n; k++ {
		for i := 0; i < n; i++ {
			if !reach[i][k] {
				continue
			}
			for j := 0; j < n; j++ {
				if reach[k][j] {
					reach[i][j] = true
				}
			}
		}
	}
	for v := 0; v < n; v++ {
		inSCC := make([]bool, n)
		var cut []uint64
		for u := 0; u < n; u++ {
			if reach[v][u] && reach[u][v] {
				inSCC[u] = true
				cut = append(cut, uint64(u))
			}
		}
		if len(cut) == n {
			return nil, false
		}
		isSource := true
		for i := 0; i < n; i++ {
			if !inSCC[i] && reach[i][v] {
				isSource = false
				break
			}
		}
		if isSource {
			return cut, true
		}
	}
	return nil, false
}

// checkLeafV witnesses an odd prime r whose forced total multiplicity D across
// positive fixed slots' sigma(p^e) strictly exceeds the maximum exponent C
// among all slots whose prime interval and Euler parity permit r.
func checkLeafV(spec Spec, box []SlotBound, r uint64) bool {
	if spec.Mode != "odd_perfect" {
		return false
	}
	if r < 3 || r > maxPrimeBound || r%2 == 0 || smallestDivisor(r) != 0 {
		return false
	}
	rb := new(big.Int).SetUint64(r)
	demand := 0
	rem := new(big.Int)
	for _, s := range box {
		if s.MinPrime != s.MaxPrime || s.MinExp != s.MaxExp || s.MinExp == 0 {
			continue
		}
		sigma, _ := spec.sigmaPrimePower(s.MinPrime, s.MinExp)
		if sigma == nil {
			continue
		}
		cur := new(big.Int).Set(sigma)
		for {
			cur.QuoRem(cur, rb, rem)
			if rem.Sign() != 0 {
				break
			}
			demand++
		}
	}
	var maxCap uint64
	for j, s := range box {
		if r < s.MinPrime || (s.MaxPrime != 0 && r > s.MaxPrime) {
			continue
		}
		if spec.EulerSlot != nil && j == *spec.EulerSlot && r%4 != 1 {
			continue
		}
		if s.MaxExp == 0 {
			return false
		}
		if s.MaxExp > maxCap {
			maxCap = s.MaxExp
		}
	}
	return uint64(demand) > maxCap
}

func forcedOddPrimeDemand(spec Spec, box []SlotBound, r uint64) uint64 {
	rb := new(big.Int).SetUint64(r)
	var demand uint64
	rem := new(big.Int)
	for _, s := range box {
		if s.MinPrime != s.MaxPrime || s.MinExp != s.MaxExp || s.MinExp == 0 {
			continue
		}
		sigma, _ := spec.sigmaPrimePower(s.MinPrime, s.MinExp)
		if sigma == nil {
			continue
		}
		cur := new(big.Int).Set(sigma)
		for {
			cur.QuoRem(cur, rb, rem)
			if rem.Sign() != 0 {
				break
			}
			demand++
		}
	}
	return demand
}

// checkLeafP certifies in odd_perfect mode that a strictly increasing list of
// distinct forced odd primes (each with positive total valuation demand across
// fixed positive slots) cannot be greedily placed into strictly increasing
// compatible slots. Because true slot positions strictly increase and every
// true solution contains each forced prime with exponent >= demand, failure of
// the forward greedy cursor excludes the entire box.
func checkLeafP(spec Spec, box []SlotBound, primes []uint64) bool {
	if spec.Mode != "odd_perfect" {
		return false
	}
	if len(primes) == 0 || len(primes) > len(box)+1 {
		return false
	}
	demands := make([]uint64, len(primes))
	for i, r := range primes {
		if r < 3 || r > maxPrimeBound || r%2 == 0 || smallestDivisor(r) != 0 {
			return false
		}
		if i > 0 && r <= primes[i-1] {
			return false
		}
		d := forcedOddPrimeDemand(spec, box, r)
		if d == 0 {
			return false
		}
		demands[i] = d
	}
	cursor := 0
	for i, r := range primes {
		d := demands[i]
		placed := false
		for cursor < len(box) {
			s := box[cursor]
			j := cursor
			cursor++
			if r < s.MinPrime || (s.MaxPrime != 0 && r > s.MaxPrime) {
				continue
			}
			if spec.EulerSlot != nil && j == *spec.EulerSlot && r%4 != 1 {
				continue
			}
			if s.MaxExp != 0 && d > s.MaxExp {
				continue
			}
			placed = true
			break
		}
		if !placed {
			return true
		}
	}
	return false
}

func findOrderedPlacementPrimes(spec Spec, box []SlotBound) ([]uint64, bool) {
	if spec.Mode != "odd_perfect" || len(box) == 0 {
		return nil, false
	}
	seen := make(map[uint64]bool)
	var candidates []uint64
	for _, b := range box {
		if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp || b.MinExp == 0 {
			continue
		}
		sigma, _ := spec.sigmaPrimePower(b.MinPrime, b.MaxExp)
		if sigma == nil {
			continue
		}
		rem := new(big.Int).Set(sigma)
		for rem.Bit(0) == 0 {
			rem.Rsh(rem, 1)
		}
		for r := uint64(3); r <= 10000 && rem.Cmp(big.NewInt(1)) > 0; r += 2 {
			if smallestDivisor(r) != 0 {
				continue
			}
			rb := new(big.Int).SetUint64(r)
			if new(big.Int).Mod(rem, rb).Sign() == 0 {
				for new(big.Int).Mod(rem, rb).Sign() == 0 {
					rem.Quo(rem, rb)
				}
				if !seen[r] {
					seen[r] = true
					candidates = append(candidates, r)
				}
			}
		}
		if rem.Cmp(big.NewInt(1)) > 0 && rem.IsUint64() {
			r := rem.Uint64()
			if r >= 3 && r <= maxPrimeBound && r%2 != 0 && smallestDivisor(r) == 0 && !seen[r] {
				seen[r] = true
				candidates = append(candidates, r)
			}
		}
	}
	if len(candidates) == 0 {
		return nil, false
	}
	sort.Slice(candidates, func(i, j int) bool { return candidates[i] < candidates[j] })
	limit := len(box) + 1
	if len(candidates) > limit {
		candidates = candidates[:limit]
	}
	if checkLeafP(spec, box, candidates) {
		return candidates, true
	}
	return nil, false
}

func findForcedMultiplicityPrime(spec Spec, box []SlotBound) (uint64, bool) {
	if spec.Mode != "odd_perfect" {
		return 0, false
	}
	seen := make(map[uint64]bool)
	var candidates []uint64
	for _, b := range box {
		if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp || b.MinExp == 0 {
			continue
		}
		sigma, _ := spec.sigmaPrimePower(b.MinPrime, b.MinExp)
		if sigma == nil {
			continue
		}
		rem := new(big.Int).Set(sigma)
		for rem.Bit(0) == 0 {
			rem.Rsh(rem, 1)
		}
		for r := uint64(3); r <= 10000 && rem.Cmp(big.NewInt(1)) > 0; r += 2 {
			if smallestDivisor(r) != 0 {
				continue
			}
			rb := new(big.Int).SetUint64(r)
			if new(big.Int).Mod(rem, rb).Sign() == 0 {
				for new(big.Int).Mod(rem, rb).Sign() == 0 {
					rem.Quo(rem, rb)
				}
				if !seen[r] {
					seen[r] = true
					candidates = append(candidates, r)
				}
			}
		}
		if rem.Cmp(big.NewInt(1)) > 0 && rem.IsUint64() {
			r := rem.Uint64()
			if r <= maxPrimeBound && !seen[r] {
				seen[r] = true
				candidates = append(candidates, r)
			}
		}
	}
	sort.Slice(candidates, func(i, j int) bool { return candidates[i] < candidates[j] })
	for _, r := range candidates {
		if checkLeafV(spec, box, r) {
			return r, true
		}
	}
	return 0, false
}

func powCapped(base, exp, limit uint64) (uint64, bool) {
	if limit == 0 {
		return 0, false
	}
	res := uint64(1)
	for exp > 0 {
		if exp&1 == 1 {
			if res > limit/base {
				return 0, false
			}
			res *= base
		}
		exp >>= 1
		if exp > 0 {
			if base > limit/base {
				return 0, false
			}
			base *= base
		}
	}
	return res, true
}

// checkLeafG excludes odd_perfect or unitary_perfect boxes when an unbounded
// component i < j is omitted and the suffix starting at j has min_prime
// m > 4 * (n - j) * B, where B is the product of max_prime^max_exp over
// all slots l < j except l == i.
func checkLeafG(spec Spec, box []SlotBound, i, j int) bool {
	if spec.Mode != "odd_perfect" && spec.Mode != "unitary_perfect" {
		return false
	}
	if i < 0 || i >= j || j >= len(box) {
		return false
	}
	m := box[j].MinPrime
	r := uint64(len(box) - j)
	if m <= 4*r {
		return false
	}
	limit := (m - 1) / (4 * r)
	prodB := uint64(1)
	for l := 0; l < j; l++ {
		if l == i {
			continue
		}
		s := box[l]
		if s.MaxPrime == 0 || s.MaxExp == 0 {
			return false
		}
		factor, ok := powCapped(s.MaxPrime, s.MaxExp, limit)
		if !ok || prodB > limit/factor {
			return false
		}
		prodB *= factor
	}
	return true
}

func findSuffixGap(spec Spec, box []SlotBound) (int, int, bool) {
	if spec.Mode != "odd_perfect" && spec.Mode != "unitary_perfect" {
		return 0, 0, false
	}
	for j := 1; j < len(box); j++ {
		for i := 0; i < j; i++ {
			if checkLeafG(spec, box, i, j) {
				return i, j, true
			}
		}
	}
	return 0, 0, false
}

// propagateBox makes a private copy and enforces strict prime ordering.
// A forward pass tightens lower endpoints; a backward pass tightens upper
// endpoints. Zero upper endpoints remain infinite unless bounded by a later
// coordinate. The emitted Lean checker performs these same two passes.
func propagateBox(box []SlotBound, oddOnly bool) ([]SlotBound, bool) {
	if len(box) == 0 || len(box) > maxPrimeSlots {
		return nil, false
	}

	out := append([]SlotBound(nil), box...)
	step := uint64(1)
	if oddOnly {
		step = 2
	}

	for i := range out {
		b := &out[i]
		if b.MinPrime < 2 || b.MinPrime > maxPrimeBound ||
			b.MaxPrime > maxPrimeBound {
			return nil, false
		}
		if i > 0 {
			floor := out[i-1].MinPrime + step
			if b.MinPrime < floor {
				b.MinPrime = floor
			}
		}
		if oddOnly && b.MinPrime%2 == 0 {
			b.MinPrime++
		}
		if b.MinPrime > maxPrimeBound ||
			(b.MaxPrime != 0 && b.MinPrime > b.MaxPrime) {
			return nil, false
		}
	}

	for i := len(out) - 1; i >= 0; i-- {
		b := &out[i]
		if i+1 < len(out) && out[i+1].MaxPrime != 0 {
			next := out[i+1].MaxPrime
			if next <= step {
				return nil, false
			}
			ceiling := next - step
			if b.MaxPrime == 0 || b.MaxPrime > ceiling {
				b.MaxPrime = ceiling
			}
		}
		if oddOnly && b.MaxPrime != 0 && b.MaxPrime%2 == 0 {
			b.MaxPrime--
		}
		if b.MaxPrime != 0 && b.MinPrime > b.MaxPrime {
			return nil, false
		}
	}

	return out, true
}

func exponentStep(spec Spec, slot int) uint64 {
	if spec.Mode == "odd_perfect" {
		if spec.EulerSlot != nil && slot == *spec.EulerSlot {
			return 4
		}
		return 2
	}
	if spec.EvenExps {
		return 2
	}
	return 1
}

// splitPrime constructs both children from the parent, never from one
// another. Empty children and endpoints outside the arithmetic cap fail
// closed rather than being silently removed from the certificate.
func splitPrime(spec Spec, box []SlotBound, slot int, mid uint64) ([]SlotBound, []SlotBound, bool) {
	if slot < 0 || slot >= len(box) {
		return nil, nil, false
	}
	b := box[slot]
	if mid < b.MinPrime || mid >= maxPrimeBound ||
		(b.MaxPrime != 0 && mid >= b.MaxPrime) {
		return nil, nil, false
	}

	left := append([]SlotBound(nil), box...)
	right := append([]SlotBound(nil), box...)
	left[slot].MaxPrime = mid
	right[slot].MinPrime = mid + 1

	left, leftOK := propagateBox(left, spec.OddOnly)
	right, rightOK := propagateBox(right, spec.OddOnly)
	if !leftOK || !rightOK {
		return nil, nil, false
	}
	return left, right, true
}

// splitExponent isolates the least permitted exponent. In an unbounded
// interval the search may stop at the cap, but it may never truncate the
// remaining interval to manufacture a closed leaf.
func splitExponent(spec Spec, box []SlotBound, slot int) ([]SlotBound, []SlotBound, bool) {
	if slot < 0 || slot >= len(box) {
		return nil, nil, false
	}
	b := box[slot]
	step := exponentStep(spec, slot)
	if b.MinExp < 1 || b.MinExp > maxExpBound-step {
		return nil, nil, false
	}
	next := b.MinExp + step
	if b.MaxExp != 0 && next > b.MaxExp {
		return nil, nil, false
	}

	left := append([]SlotBound(nil), box...)
	right := append([]SlotBound(nil), box...)
	left[slot].MaxExp = b.MinExp
	right[slot].MinExp = next
	return left, right, true
}

// smallestDivisor returns zero for a prime. The quotient comparison avoids
// overflow and trial division is bounded by sqrt(maxPrimeBound).
func smallestDivisor(p uint64) uint64 {
	if p < 4 || p > maxPrimeBound {
		return 0
	}
	if p%2 == 0 {
		return 2
	}
	for d := uint64(3); d <= p/d; d += 2 {
		if p%d == 0 {
			return d
		}
	}
	return 0
}

func searchLeaf(spec Spec, box []SlotBound) *TreeNode {
	for i, b := range box {
		if b.MinPrime == b.MaxPrime {
			d := smallestDivisor(b.MinPrime)
			if d != 0 && checkLeafN(box, i, d) {
				return &TreeNode{Kind: "N", Slot: i, Divisor: d}
			}
		}
	}
	if spec.ForbiddenSigmaMod >= 2 || spec.Mode == "odd_perfect" {
		for i := range box {
			if checkLeafX(spec, box, i) {
				return &TreeNode{Kind: "X", Slot: i}
			}
		}
	}
	if slot, r, ok := findForcingPrime(spec, box); ok {
		return &TreeNode{Kind: "F", Slot: slot, Divisor: r}
	}
	if r, ok := findForcedMultiplicityPrime(spec, box); ok {
		return &TreeNode{Kind: "V", Divisor: r}
	}
	if primes, ok := findOrderedPlacementPrimes(spec, box); ok {
		return &TreeNode{Kind: "P", Primes: primes}
	}
	if i, j, ok := findSuffixGap(spec, box); ok {
		return &TreeNode{Kind: "G", Slot: i, Divisor: uint64(j)}
	}
	if checkLeafU(spec, box) {
		return &TreeNode{Kind: "U"}
	}
	if checkLeafL(spec, box) {
		return &TreeNode{Kind: "L"}
	}
	if r, ok := findJointMultiplicityRecipient(spec, box); ok {
		return &TreeNode{Kind: "J", Slot: r}
	}
	if r, hs, ok := findOrderRestrictedRecipient(spec, box); ok {
		return &TreeNode{Kind: "O", Slot: r, Primes: hs}
	}
	if cut, ok := findDirectedCut(spec, box); ok {
		return &TreeNode{Kind: "C", Primes: cut}
	}
	if m, ok := competingCaps(spec, box); ok {
		if js := m.minCut(); js != nil {
			return &TreeNode{Kind: "M", Primes: js}
		}
	}
	if spec.SubsetSum && hasSubset(box) {
		return &TreeNode{Kind: "S"}
	}
	return nil
}

func hasSubset(box []SlotBound) bool {
	for _, limit := range divisorCaps {
		if _, ok := subsetWitness(box, limit); ok {
			return true
		}
	}
	return false
}

// Range checks partition the smallest remaining prime, regardless of which
// coordinate scored highest. A fully fixed prime vector is one singleton run.
func rangeSlot(box []SlotBound) int {
	for i, b := range box {
		if b.MinPrime != b.MaxPrime {
			return i
		}
	}
	return -1
}

// harmonicMidpoint computes floor(2PQ/(P+Q)) using bounded uint64
// arithmetic. The largest possible numerator is 2*10^18.
func harmonicMidpoint(b SlotBound, oddOnly bool) uint64 {
	p, q := b.MinPrime, b.MaxPrime
	var mid uint64
	if q == 0 {
		mid = 2 * p
	} else {
		mid = (2 * p * q) / (p + q)
		if mid >= q {
			mid = q - 1
		}
	}
	if mid >= maxPrimeBound {
		mid = maxPrimeBound - 1
	}
	if mid < p {
		mid = p
	}
	if oddOnly && mid%2 == 0 && mid > p {
		mid--
	}
	return mid
}

type splitChoice struct {
	kind  string
	slot  int
	mid   uint64
	score float64
	left  []SlotBound
	right []SlotBound
}

func primePartition(spec Spec, box []SlotBound, i int) (uint64, []SlotBound, []SlotBound, bool) {
	b := box[i]
	p := b.MinPrime
	mid := harmonicMidpoint(b, spec.OddOnly)

	// Reserve sufficient room for all later lower endpoints.
	// This matters when an unbounded tail approaches the cap.
	step := uint64(1)
	if spec.OddOnly {
		step = 2
	}
	room := uint64(len(box)-1-i) * step
	limit := maxPrimeBound - room
	if spec.OddOnly && limit%2 == 0 {
		limit--
	}
	if limit >= step && mid > limit-step {
		mid = limit - step
	}
	if spec.OddOnly && mid%2 == 0 && mid > p {
		mid--
	}

	left, right, ok := splitPrime(spec, box, i, mid)
	if !ok && mid > p {
		// Isolating P is the smallest possible partition.
		// If this fails there is no smaller valid midpoint.
		mid = p
		left, right, ok = splitPrime(spec, box, i, mid)
	}
	return mid, left, right, ok
}

// chooseSplit compares logarithms of the uncertainty scores. In particular,
// -(Emin+1)*log(P) stays finite even when P^(Emin+1) would overflow a
// float64. Floating-point arithmetic only influences search order, never
// certificate acceptance.
func chooseSplit(spec Spec, box []SlotBound) (splitChoice, bool) {
	best := splitChoice{score: math.Inf(-1)}
	found := false

	for i, b := range box {
		p, q := b.MinPrime, b.MaxPrime
		if q == 0 || p < q {
			score := -math.Log(float64(p))
			if q != 0 {
				// (Q-P)/(PQ) avoids cancellation for adjacent endpoints.
				score = math.Log(float64(q-p)) -
					math.Log(float64(p)) - math.Log(float64(q))
			}

			if score > best.score {
				mid, left, right, ok := primePartition(spec, box, i)
				if ok {
					best = splitChoice{
						kind:  "SP",
						slot:  i,
						mid:   mid,
						score: score,
						left:  left,
						right: right,
					}
					found = true
				}
			}
		}

		if b.MaxExp == 0 || b.MinExp < b.MaxExp {
			score := -float64(b.MinExp+1) * math.Log(float64(p))
			if score > best.score {
				left, right, ok := splitExponent(spec, box, i)
				if ok {
					best = splitChoice{
						kind:  "SE",
						slot:  i,
						score: score,
						left:  left,
						right: right,
					}
					found = true
				}
			}
		}
	}

	return best, found
}

func newVerifyStats() VerifyStats {
	return VerifyStats{LeafCounts: make(map[string]int)}
}

// SearchTree generates a certificate using exact leaf predicates and a
// heuristic split order. A supplied certificate bypasses search, but never
// bypasses independent verification.
func SearchTree(spec Spec) (*TreeNode, VerifyStats, error) {
	stats := newVerifyStats()
	if err := spec.Validate(); err != nil {
		return nil, stats, err
	}
	if spec.Tree != nil {
		verified, err := VerifyTree(spec, spec.Tree)
		if err != nil {
			return nil, verified, err
		}
		return spec.Tree, verified, nil
	}

	initial, ok := propagateBox(spec.Slots, spec.OddOnly)
	if !ok {
		return nil, stats, fmt.Errorf("%w: empty initial box", ErrInconclusive)
	}

	var search func([]SlotBound, int) (*TreeNode, error)
	search = func(box []SlotBound, depth int) (*TreeNode, error) {
		if depth > maxVerifyDepth {
			return nil, fmt.Errorf("%w: depth exceeds %d",
				ErrBudgetExceeded, maxVerifyDepth)
		}
		if stats.NodeCount >= spec.MaxNodes {
			return nil, fmt.Errorf("%w: max_nodes is %d",
				ErrBudgetExceeded, spec.MaxNodes)
		}
		stats.NodeCount++

		var choice splitChoice
		var found bool
		if i := rangeSlot(box); depth == 0 && spec.RangeSplit && i >= 0 {
			choice = splitChoice{kind: "SP", slot: i}
			choice.mid, choice.left, choice.right, found = primePartition(spec, box, i)
		} else {
			if leaf := searchLeaf(spec, box); leaf != nil {
				stats.LeafCounts[leaf.Kind]++
				return leaf, nil
			}
			choice, found = chooseSplit(spec, box)
		}
		if !found {
			return nil, fmt.Errorf("%w: no admissible split at depth %d",
				ErrInconclusive, depth)
		}
		if depth == maxVerifyDepth {
			return nil, fmt.Errorf("%w: depth exceeds %d",
				ErrBudgetExceeded, maxVerifyDepth)
		}
		if spec.MaxNodes-stats.NodeCount < 2 {
			return nil, fmt.Errorf("%w: insufficient budget for two children",
				ErrBudgetExceeded)
		}

		left, err := search(choice.left, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := search(choice.right, depth+1)
		if err != nil {
			return nil, err
		}

		return &TreeNode{
			Kind:  choice.kind,
			Slot:  choice.slot,
			Mid:   choice.mid,
			Left:  left,
			Right: right,
		}, nil
	}

	root, err := search(initial, 0)
	if err != nil {
		return nil, stats, err
	}

	verified, err := VerifyTree(spec, root)
	if err != nil {
		return nil, verified, fmt.Errorf("generated certificate failed verification: %w", err)
	}
	return root, verified, nil
}

// VerifyTree reconstructs all boxes from the initial specification and the
// certificate alone. It does not trust the searcher's choices, cached bounds,
// leaf counts, or claimed divisors.
func VerifyTree(spec Spec, root *TreeNode) (VerifyStats, error) {
	return verifyTree(spec, root, hasSubset)
}

func verifyTree(spec Spec, root *TreeNode, checkSubset func([]SlotBound) bool) (VerifyStats, error) {
	stats := newVerifyStats()
	if err := spec.Validate(); err != nil {
		return stats, err
	}
	if root == nil {
		return stats, fmt.Errorf("missing certificate root")
	}
	initial, ok := propagateBox(spec.Slots, spec.OddOnly)
	if !ok {
		return stats, fmt.Errorf("empty initial box")
	}
	if i := rangeSlot(initial); spec.RangeSplit && i >= 0 && (root.Kind != "SP" || root.Slot != i) {
		return stats, fmt.Errorf("range_split requires a prime split at slot %d", i)
	}

	var verify func(*TreeNode, []SlotBound, int) error
	verify = func(node *TreeNode, box []SlotBound, depth int) error {
		if depth > maxVerifyDepth {
			return fmt.Errorf("%w: depth exceeds %d", ErrBudgetExceeded, maxVerifyDepth)
		}
		if node == nil {
			return fmt.Errorf("missing node at depth %d", depth)
		}
		if stats.NodeCount >= spec.MaxNodes {
			return fmt.Errorf("%w: max_nodes is %d", ErrBudgetExceeded, spec.MaxNodes)
		}
		stats.NodeCount++
		index := stats.NodeCount

		switch node.Kind {
		case "L", "U", "N", "X", "F", "V", "P", "G", "J", "O", "C", "M", "S":
			if node.Left != nil || node.Right != nil || node.Mid != 0 {
				return fmt.Errorf("node %d: %s leaf has children or midpoint",
					index, node.Kind)
			}
			if node.Kind != "P" && node.Kind != "O" && node.Kind != "C" && node.Kind != "M" && len(node.Primes) != 0 {
				return fmt.Errorf("node %d: unused %s primes must be empty", index, node.Kind)
			}

			valid := false
			switch node.Kind {
			case "S":
				valid = spec.SubsetSum && node.Slot == 0 && node.Divisor == 0 && checkSubset(box)
			case "L":
				if node.Slot != 0 || node.Divisor != 0 {
					return fmt.Errorf("node %d: unused L fields must be zero", index)
				}
				valid = checkLeafL(spec, box)
			case "U":
				if node.Slot != 0 || node.Divisor != 0 {
					return fmt.Errorf("node %d: unused U fields must be zero", index)
				}
				valid = checkLeafU(spec, box)
			case "N":
				valid = checkLeafN(box, node.Slot, node.Divisor)
			case "X":
				if node.Divisor != 0 {
					return fmt.Errorf("node %d: unused X divisor must be zero", index)
				}
				valid = checkLeafX(spec, box, node.Slot)
			case "F":
				valid = checkLeafF(spec, box, node.Slot, node.Divisor)
			case "V":
				if node.Slot != 0 {
					return fmt.Errorf("node %d: unused V slot must be zero", index)
				}
				valid = checkLeafV(spec, box, node.Divisor)
			case "P":
				if node.Slot != 0 || node.Divisor != 0 {
					return fmt.Errorf("node %d: unused P fields must be zero", index)
				}
				valid = checkLeafP(spec, box, node.Primes)
			case "G":
				if node.Divisor == 0 || node.Divisor >= uint64(len(box)) {
					return fmt.Errorf("node %d: invalid G suffix slot %d", index, node.Divisor)
				}
				valid = checkLeafG(spec, box, node.Slot, int(node.Divisor))
			case "J":
				if node.Divisor != 0 {
					return fmt.Errorf("node %d: unused J divisor must be zero", index)
				}
				valid = checkLeafJ(spec, box, node.Slot)
			case "O":
				if node.Divisor != 0 {
					return fmt.Errorf("node %d: unused O divisor must be zero", index)
				}
				valid = checkLeafO(spec, box, node.Slot, node.Primes)
			case "M":
				valid = node.Slot == 0 && node.Divisor == 0 && checkLeafM(spec, box, node.Primes)
			case "C":
				if node.Slot != 0 || node.Divisor != 0 {
					return fmt.Errorf("node %d: unused C fields must be zero", index)
				}
				valid = checkLeafC(spec, box, node.Primes)
			}

			if !valid {
				return fmt.Errorf("node %d: invalid %s leaf", index, node.Kind)
			}
			stats.LeafCounts[node.Kind]++
			return nil

		case "SP", "SE":
			if node.Left == nil || node.Right == nil {
				return fmt.Errorf("node %d: %s requires two children", index, node.Kind)
			}
			if node.Divisor != 0 || len(node.Primes) != 0 {
				return fmt.Errorf("node %d: unused %s divisor or primes must be empty",
					index, node.Kind)
			}
			if node.Slot < 0 || node.Slot >= len(box) {
				return fmt.Errorf("node %d: invalid split slot %d", index, node.Slot)
			}

			var left, right []SlotBound
			var valid bool
			if node.Kind == "SP" {
				left, right, valid = splitPrime(spec, box, node.Slot, node.Mid)
			} else {
				if node.Mid != 0 {
					return fmt.Errorf("node %d: unused SE midpoint must be zero", index)
				}
				left, right, valid = splitExponent(spec, box, node.Slot)
			}
			if !valid {
				return fmt.Errorf("node %d: invalid or empty %s split",
					index, node.Kind)
			}

			if err := verify(node.Left, left, depth+1); err != nil {
				return err
			}
			return verify(node.Right, right, depth+1)

		default:
			return fmt.Errorf("node %d: unknown kind %q", index, node.Kind)
		}
	}

	if err := verify(root, initial, 0); err != nil {
		return stats, err
	}
	return stats, nil
}
