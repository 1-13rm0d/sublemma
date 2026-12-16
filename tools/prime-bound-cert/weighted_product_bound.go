package main

import (
	"fmt"
	"math/big"
	"sort"
)

// ExactRat represents a reduced rational number with a positive denominator.
type ExactRat struct {
	Num *big.Int
	Den *big.Int
}

// newExactRat canonicalizes its arguments without retaining aliases to them.
func newExactRat(num, den *big.Int) (ExactRat, error) {
	if num == nil || den == nil || den.Sign() <= 0 {
		return ExactRat{}, fmt.Errorf("invalid rational numerator or denominator")
	}
	r := new(big.Rat).SetFrac(num, den)
	return ExactRat{
		Num: new(big.Int).Set(r.Num()),
		Den: new(big.Int).Set(r.Denom()),
	}, nil
}

func weightedRatUint(num, den uint64) ExactRat {
	r, err := newExactRat(new(big.Int).SetUint64(num), new(big.Int).SetUint64(den))
	if err != nil {
		panic(err)
	}
	return r
}

func weightedRatOne() ExactRat {
	return weightedRatUint(1, 1)
}

func weightedRatValid(r ExactRat) bool {
	if r.Num == nil || r.Den == nil || r.Den.Sign() <= 0 {
		return false
	}
	gcd := new(big.Int).GCD(nil, nil, r.Num, r.Den)
	return gcd.Cmp(big.NewInt(1)) == 0
}

const (
	maxWeightedCutoff              uint64 = 1_000_000
	maxWeightedBudget              uint64 = 4096
	maxWeightedExp                 uint64 = 1024
	maxWeightedRatBits             int    = 8192
	maxWeightedIntermediateRatBits int    = 65536
)

func weightedRatWithinBits(r ExactRat, maxBits int) bool {
	return r.Num != nil && r.Den != nil &&
		r.Num.BitLen() <= maxBits && r.Den.BitLen() <= maxBits
}

func weightedRatPositive(r ExactRat) bool {
	return weightedRatValid(r) && r.Num.Sign() > 0
}

func weightedRatPositiveBounded(r ExactRat, maxBits int) bool {
	return weightedRatWithinBits(r, maxBits) && weightedRatPositive(r)
}

func weightedRatUnset(r ExactRat) bool {
	return r.Num == nil && r.Den == nil
}

func weightedRatClone(r ExactRat) ExactRat {
	var result ExactRat
	if r.Num != nil {
		result.Num = new(big.Int).Set(r.Num)
	}
	if r.Den != nil {
		result.Den = new(big.Int).Set(r.Den)
	}
	return result
}

func weightedRatEqual(a, b ExactRat) bool {
	return a.Num.Cmp(b.Num) == 0 && a.Den.Cmp(b.Den) == 0
}

// exactRatLess deliberately uses a strict comparison: equality never proves
// exclusion. Its operands must have positive denominators.
func exactRatLess(a, b ExactRat) bool {
	left := new(big.Int).Mul(a.Num, b.Den)
	right := new(big.Int).Mul(b.Num, a.Den)
	return left.Cmp(right) < 0
}

func exactRatGreaterOrEqual(a, b ExactRat) bool {
	left := new(big.Int).Mul(a.Num, b.Den)
	right := new(big.Int).Mul(b.Num, a.Den)
	return left.Cmp(right) >= 0
}

func exactRatMul(a, b ExactRat) ExactRat {
	num := new(big.Int).Mul(a.Num, b.Num)
	den := new(big.Int).Mul(a.Den, b.Den)
	r, err := newExactRat(num, den)
	if err != nil {
		panic(err)
	}
	return r
}

func exactRatDiv(a, b ExactRat) ExactRat {
	if b.Num.Sign() == 0 {
		panic("exact rational division by zero")
	}
	num := new(big.Int).Mul(a.Num, b.Den)
	den := new(big.Int).Mul(a.Den, b.Num)
	if den.Sign() < 0 {
		num.Neg(num)
		den.Neg(den)
	}
	r, err := newExactRat(num, den)
	if err != nil {
		panic(err)
	}
	return r
}

// A power of a reduced fraction is already reduced, including exponent zero.
func exactRatPow(a ExactRat, exponent uint64) ExactRat {
	e := new(big.Int).SetUint64(exponent)
	return ExactRat{
		Num: new(big.Int).Exp(a.Num, e, nil),
		Den: new(big.Int).Exp(a.Den, e, nil),
	}
}

func exactRatPowBounded(a ExactRat, exponent uint64, maxBits int) (ExactRat, error) {
	if !weightedRatWithinBits(a, maxBits) {
		return ExactRat{}, fmt.Errorf("rational base exceeds %d-bit cap", maxBits)
	}
	if exponent > 0 {
		baseBits := a.Num.BitLen()
		if d := a.Den.BitLen(); d > baseBits {
			baseBits = d
		}
		// Exact bit-length upper bound check before allocating a.Num^exponent.
		if baseBits > 1 && uint64(baseBits-1) > uint64(maxBits)/exponent {
			return ExactRat{}, fmt.Errorf("rational power exceeds %d-bit intermediate cap", maxBits)
		}
	}
	res := exactRatPow(a, exponent)
	if !weightedRatWithinBits(res, maxBits) {
		return ExactRat{}, fmt.Errorf("rational power exceeds %d-bit intermediate cap", maxBits)
	}
	return res, nil
}

func exactRatMulBounded(a, b ExactRat, maxBits int) (ExactRat, error) {
	if !weightedRatWithinBits(a, maxBits) || !weightedRatWithinBits(b, maxBits) {
		return ExactRat{}, fmt.Errorf("rational operand exceeds %d-bit intermediate cap", maxBits)
	}
	res := exactRatMul(a, b)
	if !weightedRatWithinBits(res, maxBits) {
		return ExactRat{}, fmt.Errorf("rational product exceeds %d-bit intermediate cap", maxBits)
	}
	return res, nil
}

type MandatoryPrimeConstraint struct {
	Prime                uint64
	AllowedExps          []uint64
	DividesTwoPowPlusOne *uint64
}

type OptionalPrimeOverride struct {
	Prime         uint64
	ForbiddenExp1 bool
}

type WeightedProductSpec struct {
	Cutoff            uint64
	Price             ExactRat
	Budget            uint64
	Prefactor         ExactRat
	Target            ExactRat
	Mandatory         []MandatoryPrimeConstraint
	OptionalOverrides []OptionalPrimeOverride
}

type WeightedPrimeFactor struct {
	Prime          uint64
	Mandatory      bool
	SelectedExp    uint64
	Weight         uint64
	AdjustedFactor ExactRat
}

type WeightedProductReceipt struct {
	WeightedProductSpec
	Factors         []WeightedPrimeFactor
	NontrivialCount uint64
	UpperBound      ExactRat
	Status          string
}

// weightedIsPrime uses the deterministic Miller-Rabin witness set for the
// complete uint64 range. Modular products are evaluated with big.Int, so no
// intermediate multiplication can wrap around.
func weightedIsPrime(n uint64) bool {
	if n < 2 {
		return false
	}
	for _, p := range []uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} {
		if n%p == 0 {
			return n == p
		}
	}

	d := n - 1
	var s uint64
	for d%2 == 0 {
		d /= 2
		s++
	}

	modulus := new(big.Int).SetUint64(n)
	minusOne := new(big.Int).SetUint64(n - 1)
	exponent := new(big.Int).SetUint64(d)
	one := big.NewInt(1)

	for _, witness := range []uint64{
		2, 325, 9375, 28178, 450775, 9780504, 1795265022,
	} {
		base := witness % n
		if base == 0 {
			continue
		}
		x := new(big.Int).Exp(new(big.Int).SetUint64(base), exponent, modulus)
		if x.Cmp(one) == 0 || x.Cmp(minusOne) == 0 {
			continue
		}

		passed := false
		for j := uint64(1); j < s; j++ {
			x.Mul(x, x)
			x.Mod(x, modulus)
			if x.Cmp(minusOne) == 0 {
				passed = true
				break
			}
			if x.Cmp(one) == 0 {
				return false
			}
		}
		if !passed {
			return false
		}
	}
	return true
}

// weightedSieve visits the primes in [5, cutoff) in ascending order. Each
// scheduled composite retains one prime's sieve step. When schedules collide,
// advancing to the next unoccupied multiple preserves coverage. The sparse
// sieve avoids allocating an array indexed by an untrusted uint64 cutoff.
func weightedSieve(cutoff uint64, visit func(uint64) error) error {
	composites := make(map[uint64]uint64)
	for n := uint64(3); n < cutoff; {
		step, composite := composites[n]
		if composite {
			delete(composites, n)
			next := n
			for step < cutoff-next {
				next += step
				if _, occupied := composites[next]; !occupied {
					composites[next] = step
					break
				}
			}
		} else {
			if n >= 5 {
				if err := visit(n); err != nil {
					return err
				}
			}
			// Only schedule a square when it is below the cutoff. This
			// division check also prevents overflow in n*n and 2*n.
			if n <= (cutoff-1)/n {
				composites[n*n] = 2 * n
			}
		}
		if cutoff-n <= 2 {
			break
		}
		n += 2
	}
	return nil
}

func weightedTailPrice(cutoff uint64) ExactRat {
	den := new(big.Int).SetUint64(cutoff)
	return ExactRat{
		Num: new(big.Int).Add(den, big.NewInt(1)),
		Den: den,
	}
}

func weightedDividesTwoPowPlusOne(prime, exponent uint64) bool {
	modulus := new(big.Int).SetUint64(prime)
	residue := new(big.Int).Exp(
		big.NewInt(2),
		new(big.Int).SetUint64(exponent),
		modulus,
	)
	want := new(big.Int).Sub(modulus, big.NewInt(1))
	return residue.Cmp(want) == 0
}

// weightedNormalizeSpec owns its output. A nil exponent slice denotes an
// omitted input and receives the branch default. An explicitly empty slice
// is invalid. Receipts always contain explicit, nonempty exponent lists.
func weightedNormalizeSpec(spec WeightedProductSpec) WeightedProductSpec {
	out := spec
	out.Price = weightedRatClone(spec.Price)
	out.Prefactor = weightedRatClone(spec.Prefactor)
	out.Target = weightedRatClone(spec.Target)

	if weightedRatUnset(out.Price) ||
		(weightedRatWithinBits(out.Price, maxWeightedRatBits) && out.Price.Num.Sign() == 0 && weightedRatValid(out.Price)) {
		out.Price = weightedTailPrice(spec.Cutoff)
	}
	if weightedRatUnset(out.Prefactor) {
		out.Prefactor = weightedRatOne()
	}

	out.Mandatory = make([]MandatoryPrimeConstraint, len(spec.Mandatory))
	for i, constraint := range spec.Mandatory {
		c := constraint
		if constraint.AllowedExps == nil {
			if constraint.Prime%3 == 2 {
				c.AllowedExps = []uint64{2}
			} else {
				c.AllowedExps = []uint64{1, 2}
			}
		} else {
			c.AllowedExps = make([]uint64, len(constraint.AllowedExps))
			copy(c.AllowedExps, constraint.AllowedExps)
		}
		if constraint.DividesTwoPowPlusOne != nil {
			a := *constraint.DividesTwoPowPlusOne
			c.DividesTwoPowPlusOne = &a
		}
		out.Mandatory[i] = c
	}
	out.OptionalOverrides = append(
		[]OptionalPrimeOverride(nil), spec.OptionalOverrides...,
	)
	return out
}

type weightedProductConstraints struct {
	mandatory map[uint64]MandatoryPrimeConstraint
	overrides map[uint64]OptionalPrimeOverride
	tail      []uint64
}

// weightedValidateSpec does not supply defaults. In particular, the verifier
// must reject missing receipt fields rather than silently repairing them.
func weightedValidateSpec(spec WeightedProductSpec) (*weightedProductConstraints, error) {
	if spec.Cutoff < 5 || spec.Cutoff > maxWeightedCutoff {
		return nil, fmt.Errorf("weighted product cutoff must be in 5..%d", maxWeightedCutoff)
	}
	if spec.Budget > maxWeightedBudget {
		return nil, fmt.Errorf("weighted product budget exceeds %d", maxWeightedBudget)
	}
	if !weightedRatPositiveBounded(spec.Price, maxWeightedRatBits) {
		return nil, fmt.Errorf("invalid or non-canonical price")
	}

	// For each omitted optional prime p >= L and every positive exponent e,
	// w = v_2(1+p^e) >= 1. Consequently
	//
	// (1+1/p^e)/T^w <= (1+1/p)/T <= (1+1/L)/T <= 1.
	//
	// Mandatory primes in this range are not omitted: they appear below in
	// the sorted tail and must select a positive exponent.
	if exactRatLess(spec.Price, weightedTailPrice(spec.Cutoff)) {
		return nil, fmt.Errorf("price is below the proved tail threshold")
	}
	if !weightedRatPositiveBounded(spec.Prefactor, maxWeightedRatBits) ||
		exactRatLess(spec.Prefactor, weightedRatOne()) {
		return nil, fmt.Errorf("prefactor must be canonical and at least one")
	}
	if !weightedRatPositiveBounded(spec.Target, maxWeightedRatBits) {
		return nil, fmt.Errorf("target must be canonical and positive")
	}

	constraints := &weightedProductConstraints{
		mandatory: make(map[uint64]MandatoryPrimeConstraint, len(spec.Mandatory)),
		overrides: make(map[uint64]OptionalPrimeOverride, len(spec.OptionalOverrides)),
	}

	for _, c := range spec.Mandatory {
		p := c.Prime
		if p < 5 || p%2 == 0 || !weightedIsPrime(p) {
			return nil, fmt.Errorf("invalid mandatory prime %d", p)
		}
		if _, exists := constraints.mandatory[p]; exists {
			return nil, fmt.Errorf("duplicate mandatory prime %d", p)
		}
		if len(c.AllowedExps) == 0 {
			return nil, fmt.Errorf("mandatory prime %d has no allowed exponents", p)
		}
		for i, e := range c.AllowedExps {
			if e == 0 || e > maxWeightedExp || (i > 0 && e <= c.AllowedExps[i-1]) {
				return nil, fmt.Errorf("invalid allowed exponents for mandatory prime %d", p)
			}
		}
		if c.DividesTwoPowPlusOne != nil &&
			!weightedDividesTwoPowPlusOne(p, *c.DividesTwoPowPlusOne) {
			return nil, fmt.Errorf("%d does not divide 2^%d + 1",
				p, *c.DividesTwoPowPlusOne)
		}
		constraints.mandatory[p] = c
		if p >= spec.Cutoff {
			constraints.tail = append(constraints.tail, p)
		}
	}

	for _, override := range spec.OptionalOverrides {
		p := override.Prime
		if p < 5 || p >= spec.Cutoff || p%2 == 0 || !weightedIsPrime(p) {
			return nil, fmt.Errorf("invalid optional override prime %d", p)
		}
		if _, exists := constraints.mandatory[p]; exists {
			return nil, fmt.Errorf("optional override overlaps mandatory prime %d", p)
		}
		if _, exists := constraints.overrides[p]; exists {
			return nil, fmt.Errorf("duplicate optional override for prime %d", p)
		}
		constraints.overrides[p] = override
	}

	sort.Slice(constraints.tail, func(i, j int) bool {
		return constraints.tail[i] < constraints.tail[j]
	})
	return constraints, nil
}

// weightedVisitPrimes enumerates precisely the sieved primes and all mandatory
// primes outside the sieve, with no duplicate at the cutoff.
func weightedVisitPrimes(
	cutoff uint64,
	constraints *weightedProductConstraints,
	visit func(uint64) error,
) error {
	if err := weightedSieve(cutoff, visit); err != nil {
		return err
	}
	for _, p := range constraints.tail {
		if err := visit(p); err != nil {
			return err
		}
	}
	return nil
}

func weightedPrimePowerState(prime, exponent uint64, price ExactRat) (WeightedPrimeFactor, error) {
	power := new(big.Int).Exp(
		new(big.Int).SetUint64(prime),
		new(big.Int).SetUint64(exponent),
		nil,
	)
	successor := new(big.Int).Add(power, big.NewInt(1))
	weight := uint64(successor.TrailingZeroBits())

	// Consecutive integers are coprime, so this factor is already reduced.
	unadjusted := ExactRat{Num: successor, Den: power}
	if !weightedRatWithinBits(unadjusted, maxWeightedIntermediateRatBits) {
		return WeightedPrimeFactor{}, fmt.Errorf("prime %d^%d exceeds %d-bit intermediate cap", prime, exponent, maxWeightedIntermediateRatBits)
	}
	pricePow, err := exactRatPowBounded(price, weight, maxWeightedIntermediateRatBits)
	if err != nil {
		return WeightedPrimeFactor{}, fmt.Errorf("prime %d weight %d: %w", prime, weight, err)
	}
	adjusted := exactRatDiv(unadjusted, pricePow)
	if !weightedRatWithinBits(adjusted, maxWeightedIntermediateRatBits) {
		return WeightedPrimeFactor{}, fmt.Errorf("adjusted factor for prime %d exceeds %d-bit intermediate cap", prime, maxWeightedIntermediateRatBits)
	}
	return WeightedPrimeFactor{
		Prime:          prime,
		SelectedExp:    exponent,
		Weight:         weight,
		AdjustedFactor: adjusted,
	}, nil
}

// weightedBestFactor breaks ties by retaining the first state. Optional
// absence comes first; positive exponents are considered in ascending order.
func weightedBestFactor(
	prime uint64,
	price ExactRat,
	constraints *weightedProductConstraints,
) (WeightedPrimeFactor, error) {
	mandatory, forced := constraints.mandatory[prime]
	var best WeightedPrimeFactor
	var exponents []uint64

	if forced {
		// No absent state is available, even when every adjusted factor
		// is strictly less than one.
		exponents = mandatory.AllowedExps
	} else {
		best = WeightedPrimeFactor{
			Prime:          prime,
			AdjustedFactor: weightedRatOne(),
		}
		switch {
		case prime%3 != 1:
			exponents = []uint64{2}
		case constraints.overrides[prime].ForbiddenExp1:
			exponents = []uint64{2, 3}
		default:
			exponents = []uint64{1, 2}
		}
	}

	for _, exponent := range exponents {
		candidate, err := weightedPrimePowerState(prime, exponent, price)
		if err != nil {
			return WeightedPrimeFactor{}, err
		}
		candidate.Mandatory = forced
		if best.AdjustedFactor.Num == nil ||
			exactRatLess(best.AdjustedFactor, candidate.AdjustedFactor) {
			best = candidate
		}
	}
	return best, nil
}

func weightedProductStatus(upperBound, target ExactRat) string {
	if exactRatLess(upperBound, target) {
		return "excluded"
	}
	return "inconclusive"
}

// CertifyWeightedProductBound constructs a separable, one-resource upper
// bound. The budget is charged exactly once, through T^B.
func CertifyWeightedProductBound(spec WeightedProductSpec) (*WeightedProductReceipt, error) {
	if spec.Cutoff < 5 {
		return nil, fmt.Errorf("weighted product cutoff must be at least 5")
	}
	normalized := weightedNormalizeSpec(spec)
	constraints, err := weightedValidateSpec(normalized)
	if err != nil {
		return nil, err
	}

	rec := &WeightedProductReceipt{WeightedProductSpec: normalized}
	pricePow, err := exactRatPowBounded(normalized.Price, normalized.Budget, maxWeightedIntermediateRatBits)
	if err != nil {
		return nil, err
	}
	product, err := exactRatMulBounded(normalized.Prefactor, pricePow, maxWeightedIntermediateRatBits)
	if err != nil {
		return nil, err
	}
	one := weightedRatOne()

	err = weightedVisitPrimes(normalized.Cutoff, constraints, func(p uint64) error {
		factor, ferr := weightedBestFactor(p, normalized.Price, constraints)
		if ferr != nil {
			return ferr
		}
		rec.Factors = append(rec.Factors, factor)
		if exactRatLess(one, factor.AdjustedFactor) {
			rec.NontrivialCount++
		}
		if !weightedRatEqual(one, factor.AdjustedFactor) {
			product, ferr = exactRatMulBounded(product, factor.AdjustedFactor, maxWeightedIntermediateRatBits)
			if ferr != nil {
				return ferr
			}
		}
		return nil
	})
	if err != nil {
		return nil, err
	}

	rec.UpperBound = product
	rec.Status = weightedProductStatus(product, normalized.Target)
	return rec, nil
}

// VerifyWeightedProductBoundReceipt independently reconstructs prime coverage,
// the maximizing state at every prime, and the exact aggregate. No recorded
// weight, factor, count, bound, or status is used as an arithmetic premise.
func VerifyWeightedProductBoundReceipt(rec *WeightedProductReceipt) error {
	if rec == nil {
		return fmt.Errorf("nil weighted product receipt")
	}
	constraints, err := weightedValidateSpec(rec.WeightedProductSpec)
	if err != nil {
		return err
	}
	if !weightedRatPositiveBounded(rec.UpperBound, maxWeightedIntermediateRatBits) {
		return fmt.Errorf("invalid or non-canonical upper bound")
	}
	if rec.Status != "excluded" && rec.Status != "inconclusive" {
		return fmt.Errorf("invalid weighted product status %q", rec.Status)
	}

	one := weightedRatOne()
	pricePow, err := exactRatPowBounded(rec.Price, rec.Budget, maxWeightedIntermediateRatBits)
	if err != nil {
		return err
	}
	product, err := exactRatMulBounded(rec.Prefactor, pricePow, maxWeightedIntermediateRatBits)
	if err != nil {
		return err
	}
	var count uint64
	index := 0

	err = weightedVisitPrimes(rec.Cutoff, constraints, func(p uint64) error {
		if index >= len(rec.Factors) {
			return fmt.Errorf("missing factor for prime %d", p)
		}
		got := rec.Factors[index]
		if got.Prime != p {
			return fmt.Errorf("factor %d: got prime %d, expected %d",
				index, got.Prime, p)
		}
		if index > 0 && rec.Factors[index-1].Prime >= got.Prime {
			return fmt.Errorf("unsorted or duplicate prime %d", got.Prime)
		}
		if !weightedRatPositiveBounded(got.AdjustedFactor, maxWeightedIntermediateRatBits) {
			return fmt.Errorf("invalid adjusted factor for prime %d", p)
		}
		_, mandatory := constraints.mandatory[p]
		if got.Mandatory != mandatory {
			return fmt.Errorf("incorrect mandatory flag for prime %d", p)
		}
		if mandatory && got.SelectedExp == 0 {
			return fmt.Errorf("mandatory prime %d cannot be absent", p)
		}

		want, ferr := weightedBestFactor(p, rec.Price, constraints)
		if ferr != nil {
			return ferr
		}
		if got.SelectedExp != want.SelectedExp {
			return fmt.Errorf("incorrect maximizing exponent for prime %d: got %d, expected %d",
				p, got.SelectedExp, want.SelectedExp)
		}
		if got.Weight != want.Weight {
			return fmt.Errorf("incorrect weight for prime %d: got %d, expected %d",
				p, got.Weight, want.Weight)
		}
		if !weightedRatEqual(got.AdjustedFactor, want.AdjustedFactor) {
			return fmt.Errorf("incorrect adjusted factor for prime %d", p)
		}
		if exactRatLess(one, want.AdjustedFactor) {
			count++
		}
		if !weightedRatEqual(one, want.AdjustedFactor) {
			product, ferr = exactRatMulBounded(product, want.AdjustedFactor, maxWeightedIntermediateRatBits)
			if ferr != nil {
				return ferr
			}
		}
		index++
		return nil
	})
	if err != nil {
		return err
	}
	if index != len(rec.Factors) {
		return fmt.Errorf("unexpected extra prime factors: got %d, expected %d",
			len(rec.Factors), index)
	}
	if count != rec.NontrivialCount {
		return fmt.Errorf("incorrect nontrivial count: got %d, expected %d",
			rec.NontrivialCount, count)
	}
	if !weightedRatEqual(rec.UpperBound, product) {
		return fmt.Errorf("incorrect weighted product upper bound")
	}
	if rec.Status != weightedProductStatus(product, rec.Target) {
		return fmt.Errorf("weighted product status does not match strict target comparison")
	}
	return nil
}

type ForcedExponentProposal struct {
	Prime      uint64
	ForcedExp  uint64
	BestFactor ExactRat
	AltFactor  ExactRat
}

type ForcedExponentBatchSpec struct {
	CommonUpperBound ExactRat
	Target           ExactRat
	Proposals        []ForcedExponentProposal
}

type ForcedExponentBatchReceipt struct {
	ForcedExponentBatchSpec
	Status string
}

// weightedIndependentDiscountLess tests U*h/g < target directly by integer
// cross-products. In particular, no discount from another proposal enters
// either side of this comparison.
func weightedIndependentDiscountLess(u, h, g, target ExactRat) bool {
	left := new(big.Int).Mul(u.Num, h.Num)
	left.Mul(left, g.Den)
	left.Mul(left, target.Den)

	right := new(big.Int).Mul(target.Num, u.Den)
	right.Mul(right, h.Den)
	right.Mul(right, g.Num)
	return left.Cmp(right) < 0
}

func weightedUnadjustedPrimePowerFactor(prime, exponent uint64) (ExactRat, error) {
	power := new(big.Int).Exp(
		new(big.Int).SetUint64(prime),
		new(big.Int).SetUint64(exponent),
		nil,
	)
	successor := new(big.Int).Add(power, big.NewInt(1))
	f := ExactRat{Num: successor, Den: power}
	if !weightedRatWithinBits(f, maxWeightedRatBits) {
		return ExactRat{}, fmt.Errorf("prime %d^%d factor exceeds %d-bit cap", prime, exponent, maxWeightedRatBits)
	}
	return f, nil
}

func weightedCheckForcedExponentBatch(spec ForcedExponentBatchSpec) error {
	if !weightedRatPositiveBounded(spec.CommonUpperBound, maxWeightedRatBits) {
		return fmt.Errorf("common upper bound must be canonical and positive")
	}
	if !weightedRatPositiveBounded(spec.Target, maxWeightedRatBits) {
		return fmt.Errorf("batch target must be canonical and positive")
	}
	if len(spec.Proposals) == 0 {
		return fmt.Errorf("forced-exponent batch has no proposals")
	}

	seen := make(map[uint64]struct{}, len(spec.Proposals))
	for i, proposal := range spec.Proposals {
		p := proposal.Prime
		if !weightedIsPrime(p) {
			return fmt.Errorf("proposal %d has invalid prime %d", i, p)
		}
		if _, exists := seen[p]; exists {
			return fmt.Errorf("duplicate forced-exponent proposal for prime %d", p)
		}
		seen[p] = struct{}{}
		if proposal.ForcedExp == 0 || proposal.ForcedExp >= maxWeightedExp {
			return fmt.Errorf("invalid forced exponent for prime %d", p)
		}
		if !weightedRatPositiveBounded(proposal.BestFactor, maxWeightedRatBits) ||
			!weightedRatPositiveBounded(proposal.AltFactor, maxWeightedRatBits) {
			return fmt.Errorf("invalid proposal factors for prime %d", p)
		}
		wantBest, err := weightedUnadjustedPrimePowerFactor(p, proposal.ForcedExp)
		if err != nil {
			return err
		}
		wantAlt, err := weightedUnadjustedPrimePowerFactor(p, proposal.ForcedExp+1)
		if err != nil {
			return err
		}
		if !weightedRatEqual(proposal.BestFactor, wantBest) {
			return fmt.Errorf("best factor for prime %d does not match 1 + %d^(-%d)", p, p, proposal.ForcedExp)
		}
		if !weightedRatEqual(proposal.AltFactor, wantAlt) {
			return fmt.Errorf("alternative factor for prime %d does not match 1 + %d^(-%d)", p, p, proposal.ForcedExp+1)
		}
		if !weightedIndependentDiscountLess(
			spec.CommonUpperBound,
			wantAlt,
			wantBest,
			spec.Target,
		) {
			return fmt.Errorf("prime %d fails independent strict exclusion", p)
		}
	}
	return nil
}

// CertifyForcedExponentBatch succeeds only if every alternative is excluded
// independently against the same original common upper bound.
func CertifyForcedExponentBatch(spec ForcedExponentBatchSpec) (*ForcedExponentBatchReceipt, error) {
	if err := weightedCheckForcedExponentBatch(spec); err != nil {
		return nil, err
	}

	owned := ForcedExponentBatchSpec{
		CommonUpperBound: weightedRatClone(spec.CommonUpperBound),
		Target:           weightedRatClone(spec.Target),
		Proposals:        make([]ForcedExponentProposal, len(spec.Proposals)),
	}
	for i, proposal := range spec.Proposals {
		owned.Proposals[i] = ForcedExponentProposal{
			Prime:      proposal.Prime,
			ForcedExp:  proposal.ForcedExp,
			BestFactor: weightedRatClone(proposal.BestFactor),
			AltFactor:  weightedRatClone(proposal.AltFactor),
		}
	}

	return &ForcedExponentBatchReceipt{
		ForcedExponentBatchSpec: owned,
		Status:                  "excluded",
	}, nil
}

func VerifyForcedExponentBatchReceipt(rec *ForcedExponentBatchReceipt) error {
	if rec == nil {
		return fmt.Errorf("nil forced-exponent batch receipt")
	}
	if rec.Status != "excluded" {
		return fmt.Errorf("invalid forced-exponent batch status %q", rec.Status)
	}
	return weightedCheckForcedExponentBatch(rec.ForcedExponentBatchSpec)
}

type PrimePowerSource struct {
	BasePrime uint64
	Exp       uint64
}

// VerifySuccessorValuationCollision checks that distinct prime-power sources
// contribute strictly more than forcedExp copies of targetPrime. Distinctness
// is by base prime: two exponents of one prime are not independent sources.
func VerifySuccessorValuationCollision(
	targetPrime uint64,
	forcedExp uint64,
	sources []PrimePowerSource,
) error {
	if !weightedIsPrime(targetPrime) {
		return fmt.Errorf("invalid collision target prime %d", targetPrime)
	}
	if len(sources) == 0 {
		return fmt.Errorf("valuation collision has no sources")
	}

	target := new(big.Int).SetUint64(targetPrime)
	total := new(big.Int)
	one := big.NewInt(1)
	seen := make(map[uint64]struct{}, len(sources))

	for i, source := range sources {
		if !weightedIsPrime(source.BasePrime) {
			return fmt.Errorf("source %d has invalid base prime %d", i, source.BasePrime)
		}
		if source.Exp == 0 || source.Exp > maxWeightedExp {
			return fmt.Errorf("source %d has invalid exponent %d", i, source.Exp)
		}
		if _, exists := seen[source.BasePrime]; exists {
			return fmt.Errorf("duplicate valuation source prime %d", source.BasePrime)
		}
		seen[source.BasePrime] = struct{}{}

		successor := new(big.Int).Exp(
			new(big.Int).SetUint64(source.BasePrime),
			new(big.Int).SetUint64(source.Exp),
			nil,
		)
		successor.Add(successor, one)

		quotient := new(big.Int)
		remainder := new(big.Int)
		for {
			quotient.QuoRem(successor, target, remainder)
			if remainder.Sign() != 0 {
				break
			}
			total.Add(total, one)
			successor.Set(quotient)
		}
	}

	if total.Cmp(new(big.Int).SetUint64(forcedExp)) <= 0 {
		return fmt.Errorf("valuation sum %s does not strictly exceed forced exponent %d",
			total.String(), forcedExp)
	}
	return nil
}
