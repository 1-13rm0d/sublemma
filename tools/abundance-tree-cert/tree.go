package main

import (
	"errors"
	"fmt"
	"math"
	"math/big"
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
	Mid     uint64    `json:"mid,omitempty"`
	Left    *TreeNode `json:"left,omitempty"`
	Right   *TreeNode `json:"right,omitempty"`
}

// VerifyStats counts logical tree occurrences, including repeated subtrees.
type VerifyStats struct {
	NodeCount  int
	LeafCounts map[string]int
}

// sigmaPrimePower computes (1 + p + ... + p^e, p^e) exactly. Invalid
// arguments are rejected before allocating arbitrary-precision integers.
func sigmaPrimePower(p, e uint64) (sigma, pow *big.Int) {
	if p < 2 || p > maxPrimeBound || e > maxExpBound {
		return nil, nil
	}

	base := new(big.Int).SetUint64(p)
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
// The finite geometric sum increases with the exponent and decreases with
// the prime. Infinite endpoints use the corresponding limiting bounds.
func boxBounds(box []SlotBound) (minNum, minDen, maxNum, maxDen *big.Int) {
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
		if b.MaxPrime != 0 {
			n, d := sigmaPrimePower(b.MaxPrime, b.MinExp)
			multiplyRatio(minNum, minDen, n, d)
		}

		if b.MaxExp != 0 {
			n, d := sigmaPrimePower(b.MinPrime, b.MaxExp)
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
	_, _, maxNum, maxDen := boxBounds(box)
	if maxNum == nil {
		return false
	}

	switch spec.Mode {
	case "quasi_perfect":
		return maxNum.Cmp(new(big.Int).Lsh(maxDen, 1)) <= 0
	case "odd_weird":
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
	case "quasi_perfect":
		minNum, minDen, _, _ := boxBounds(box)
		if minNum == nil {
			return false
		}
		minN := big.NewInt(1)
		for _, b := range box {
			_, pow := sigmaPrimePower(b.MinPrime, b.MinExp)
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
			n, d := sigmaPrimePower(b.MinPrime, b.MinExp)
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
		minNum, minDen, _, _ := boxBounds(box)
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
	if spec.ForbiddenSigmaMod < 2 || spec.ForbiddenSigmaMod > maxModulus ||
		slot < 0 || slot >= len(box) {
		return false
	}
	b := box[slot]
	if b.MinPrime != b.MaxPrime || b.MinExp != b.MaxExp || b.MinExp == 0 {
		return false
	}
	sigma, _ := sigmaPrimePower(b.MinPrime, b.MinExp)
	if sigma == nil {
		return false
	}
	mod := new(big.Int).SetUint64(spec.ForbiddenSigmaMod)
	return new(big.Int).Mod(sigma, mod).Sign() == 0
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

func exponentStep(spec Spec) uint64 {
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
	step := exponentStep(spec)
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
	if spec.ForbiddenSigmaMod >= 2 {
		for i := range box {
			if checkLeafX(spec, box, i) {
				return &TreeNode{Kind: "X", Slot: i}
			}
		}
	}
	if checkLeafU(spec, box) {
		return &TreeNode{Kind: "U"}
	}
	if checkLeafL(spec, box) {
		return &TreeNode{Kind: "L"}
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
		case "L", "U", "N", "X", "S":
			if node.Left != nil || node.Right != nil || node.Mid != 0 {
				return fmt.Errorf("node %d: %s leaf has children or midpoint",
					index, node.Kind)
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
			if node.Divisor != 0 {
				return fmt.Errorf("node %d: unused %s divisor must be zero",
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
