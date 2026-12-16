package main

import (
	"fmt"
	"math/big"
	"math/bits"
	"slices"
	"strings"
)

const (
	modeForcedExponentBatch = "forced_exponent_batch"
	maxForcedBatchFactors   = 256
	maxForcedBatchTags      = 128
	maxForcedBatchExp       = 256
	maxForcedBatchPowBits   = 2048
	maxForcedBatchPrime     = 1_000_000_000
)

// powUpperBitLen returns a sound O(1) upper bound on the bit length of p^e
// without allocating big.Int, used to fail closed before big.Int.Exp or Lean emission.
func powUpperBitLen(p, e uint64) uint64 {
	if p <= 1 || e == 0 {
		return 1
	}
	if p == 2 {
		return e + 1
	}
	return e * uint64(bits.Len64(p))
}

// ForcedBatchInputFactor is one factor in the separable product envelope U.
// Prime == 0 denotes a non-prime remainder/tail factor.
type ForcedBatchInputFactor struct {
	Prime  uint64
	Factor ExactRat
}

// ForcedBatchTag is an exact prime-power tag p^e || n.
type ForcedBatchTag struct {
	Prime    uint64
	Exponent uint64
}

// ForcedBatchProposal is a candidate forced tag p^e justified independently
// against the separable pre-wave upper bound U via U * h / g < target.
type ForcedBatchProposal struct {
	Prime          uint64
	ForcedExponent uint64
	BestFactor     ExactRat
	AltFactor      ExactRat
}

// ForcedBatchCLISpec is the parsed CLI spec for mode="forced_exponent_batch".
type ForcedBatchCLISpec struct {
	Target           ExactRat
	CommonUpperBound ExactRat
	InputFactors     []ForcedBatchInputFactor
	FixedTags        []ForcedBatchTag
	Proposals        []ForcedBatchProposal
	CollisionPrime   uint64 // optional; 0 means auto-detect first exceeded tag
}

// ForcedCollisionSource records one fixed/forced tag contributing v_q(p^e + 1) > 0.
type ForcedCollisionSource struct {
	Prime     uint64 `json:"prime"`
	Exponent  uint64 `json:"exponent"`
	Valuation uint64 `json:"valuation"`
}

type rawForcedBatchInputFactor struct {
	Prime  *uint64      `json:"prime"`
	Factor *rawExactRat `json:"factor"`
}

type rawForcedBatchTag struct {
	Prime    *uint64 `json:"prime"`
	Exponent *uint64 `json:"exponent"`
}

type rawForcedBatchProposal struct {
	Prime          *uint64      `json:"prime"`
	ForcedExponent *uint64      `json:"forced_exponent"`
	BestFactor     *rawExactRat `json:"best_factor"`
	AltFactor      *rawExactRat `json:"alt_factor"`
}

func exactRatString(r ExactRat) string {
	if r.Num == nil || r.Den == nil {
		return ""
	}
	if r.Den.Cmp(big.NewInt(1)) == 0 {
		return r.Num.String()
	}
	return r.Num.String() + "/" + r.Den.String()
}

func parseForcedExponentBatchSpec(rs *rawSpec) (*ForcedBatchCLISpec, error) {
	target, err := parseExactRatJSON(rs.Target, "target")
	if err != nil {
		return nil, err
	}
	uBound, err := parseExactRatJSON(rs.CommonUpperBound, "common_upper_bound")
	if err != nil {
		return nil, err
	}
	if len(rs.InputFactors) == 0 || len(rs.InputFactors) > maxForcedBatchFactors {
		return nil, fmt.Errorf("input_factors must have 1..%d entries", maxForcedBatchFactors)
	}
	inputFactors := make([]ForcedBatchInputFactor, 0, len(rs.InputFactors))
	seenFactorPrimes := make(map[uint64]bool, len(rs.InputFactors))
	for i, rf := range rs.InputFactors {
		fRat, err := parseExactRatJSON(rf.Factor, fmt.Sprintf("input_factors[%d].factor", i))
		if err != nil {
			return nil, err
		}
		var p uint64
		if rf.Prime != nil {
			p = *rf.Prime
			if p < 2 || p > maxForcedBatchPrime || !weightedIsPrime(p) {
				return nil, fmt.Errorf("input_factors[%d].prime=%d must be a prime in [2, %d]", i, p, maxForcedBatchPrime)
			}
			if seenFactorPrimes[p] {
				return nil, fmt.Errorf("duplicate prime %d in input_factors", p)
			}
			seenFactorPrimes[p] = true
		}
		inputFactors = append(inputFactors, ForcedBatchInputFactor{Prime: p, Factor: fRat})
	}

	if len(rs.FixedTags) == 0 || len(rs.FixedTags) > maxForcedBatchTags {
		return nil, fmt.Errorf("fixed_tags must have 1..%d entries", maxForcedBatchTags)
	}
	fixedTags := make([]ForcedBatchTag, 0, len(rs.FixedTags))
	seenFixed := make(map[uint64]bool, len(rs.FixedTags))
	for i, rt := range rs.FixedTags {
		if rt.Prime == nil || rt.Exponent == nil {
			return nil, fmt.Errorf("fixed_tags[%d]: prime and exponent are required", i)
		}
		p := *rt.Prime
		e := *rt.Exponent
		if p < 2 || p > maxForcedBatchPrime || !weightedIsPrime(p) {
			return nil, fmt.Errorf("fixed_tags[%d].prime=%d must be a prime in [2, %d]", i, p, maxForcedBatchPrime)
		}
		if e < 1 || e > maxForcedBatchExp {
			return nil, fmt.Errorf("fixed_tags[%d].exponent=%d must be in [1, %d]", i, e, maxForcedBatchExp)
		}
		if bl := powUpperBitLen(p, e); bl > maxForcedBatchPowBits {
			return nil, fmt.Errorf("fixed_tags[%d] %d^%d bit-length upper bound %d exceeds cap %d", i, p, e, bl, maxForcedBatchPowBits)
		}
		if seenFixed[p] {
			return nil, fmt.Errorf("duplicate prime %d in fixed_tags", p)
		}
		seenFixed[p] = true
		fixedTags = append(fixedTags, ForcedBatchTag{Prime: p, Exponent: e})
	}

	if len(rs.Proposals) > maxForcedBatchTags {
		return nil, fmt.Errorf("proposals exceeds cap %d", maxForcedBatchTags)
	}
	proposals := make([]ForcedBatchProposal, 0, len(rs.Proposals))
	seenProp := make(map[uint64]bool, len(rs.Proposals))
	for i, rp := range rs.Proposals {
		if rp.Prime == nil || rp.ForcedExponent == nil {
			return nil, fmt.Errorf("proposals[%d]: prime and forced_exponent are required", i)
		}
		p := *rp.Prime
		e := *rp.ForcedExponent
		if p < 2 || p > maxForcedBatchPrime || !weightedIsPrime(p) {
			return nil, fmt.Errorf("proposals[%d].prime=%d must be a prime in [2, %d]", i, p, maxForcedBatchPrime)
		}
		if e < 1 || e > maxForcedBatchExp {
			return nil, fmt.Errorf("proposals[%d].forced_exponent=%d must be in [1, %d]", i, e, maxForcedBatchExp)
		}
		if bl := powUpperBitLen(p, e+1); bl > maxForcedBatchPowBits {
			return nil, fmt.Errorf("proposals[%d] %d^(%d+1) bit-length upper bound %d exceeds cap %d", i, p, e, bl, maxForcedBatchPowBits)
		}
		if seenFixed[p] {
			return nil, fmt.Errorf("proposals[%d].prime=%d already appears in fixed_tags", i, p)
		}
		if seenProp[p] {
			return nil, fmt.Errorf("duplicate prime %d in proposals", p)
		}
		seenProp[p] = true
		bestF, err := parseExactRatJSON(rp.BestFactor, fmt.Sprintf("proposals[%d].best_factor", i))
		if err != nil {
			return nil, err
		}
		altF, err := parseExactRatJSON(rp.AltFactor, fmt.Sprintf("proposals[%d].alt_factor", i))
		if err != nil {
			return nil, err
		}
		proposals = append(proposals, ForcedBatchProposal{
			Prime:          p,
			ForcedExponent: e,
			BestFactor:     bestF,
			AltFactor:      altF,
		})
	}

	var colPrime uint64
	if rs.CollisionPrime != nil {
		colPrime = *rs.CollisionPrime
		if colPrime < 2 || colPrime > maxForcedBatchPrime || !weightedIsPrime(colPrime) {
			return nil, fmt.Errorf("collision_prime=%d must be a prime in [2, %d]", colPrime, maxForcedBatchPrime)
		}
		if !seenFixed[colPrime] && !seenProp[colPrime] {
			return nil, fmt.Errorf("collision_prime=%d must appear in fixed_tags or proposals", colPrime)
		}
	}

	return &ForcedBatchCLISpec{
		Target:           target,
		CommonUpperBound: uBound,
		InputFactors:     inputFactors,
		FixedTags:        fixedTags,
		Proposals:        proposals,
		CollisionPrime:   colPrime,
	}, nil
}

func exactRatEqual(a, b ExactRat) bool {
	lhs := new(big.Int).Mul(a.Num, b.Den)
	rhs := new(big.Int).Mul(b.Num, a.Den)
	return lhs.Cmp(rhs) == 0
}

func exactRatMulReduced(a, b ExactRat) ExactRat {
	num := new(big.Int).Mul(a.Num, b.Num)
	den := new(big.Int).Mul(a.Den, b.Den)
	g := new(big.Int).GCD(nil, nil, num, den)
	if g.Sign() > 0 && g.Cmp(big.NewInt(1)) != 0 {
		num.Quo(num, g)
		den.Quo(den, g)
	}
	return ExactRat{Num: num, Den: den}
}

func exactRatPrimePowerFactor(p, e uint64) ExactRat {
	pe := new(big.Int).Exp(new(big.Int).SetUint64(p), new(big.Int).SetUint64(e), nil)
	num := new(big.Int).Add(pe, big.NewInt(1))
	return ExactRat{Num: num, Den: pe}
}

func primeValuationOfSucc(p, e, q uint64) uint64 {
	pe := new(big.Int).Exp(new(big.Int).SetUint64(p), new(big.Int).SetUint64(e), nil)
	succ := new(big.Int).Add(pe, big.NewInt(1))
	qBig := new(big.Int).SetUint64(q)
	rem := new(big.Int)
	var v uint64
	for {
		quo, _ := new(big.Int).QuoRem(succ, qBig, rem)
		if rem.Sign() != 0 {
			break
		}
		v++
		succ = quo
	}
	return v
}

func verifyForcedExponentBatch(spec *ForcedBatchCLISpec, res Result) Result {
	if spec == nil {
		res.Reason = "invalid_spec"
		res.Detail = "missing forced_exponent_batch spec"
		res.ForcedBatchStatus = "rejected"
		return res
	}
	res.WeightedUpperBound = exactRatString(spec.CommonUpperBound)
	res.WeightedTarget = exactRatString(spec.Target)

	// 1. Verify separable envelope: prod(input_factors) <= common_upper_bound.
	prod := ExactRat{Num: big.NewInt(1), Den: big.NewInt(1)}
	factorByPrime := make(map[uint64]ExactRat, len(spec.InputFactors))
	for _, f := range spec.InputFactors {
		prod = exactRatMulReduced(prod, f.Factor)
		if f.Prime != 0 {
			factorByPrime[f.Prime] = f.Factor
		}
	}
	// Check prod <= common_upper_bound by exact cross-product.
	prodLHS := new(big.Int).Mul(prod.Num, spec.CommonUpperBound.Den)
	prodRHS := new(big.Int).Mul(spec.CommonUpperBound.Num, prod.Den)
	if prodLHS.Cmp(prodRHS) > 0 {
		res.Reason = "envelope_bound_invalid"
		res.Detail = fmt.Sprintf("product of input_factors (%s) exceeds common_upper_bound (%s)", exactRatString(prod), exactRatString(spec.CommonUpperBound))
		res.ForcedBatchStatus = "rejected"
		return res
	}

	// 2. Verify each proposed forced tag INDEPENDENTLY:
	//    - best_factor == (p^e + 1) / p^e
	//    - 0 < alt_factor < best_factor
	//    - p appears in input_factors with exact factor best_factor (separability)
	//    - U * alt_factor < target * best_factor (exact cross-product; NO combined discounts!)
	for _, prop := range spec.Proposals {
		expectedBest := exactRatPrimePowerFactor(prop.Prime, prop.ForcedExponent)
		if !exactRatEqual(prop.BestFactor, expectedBest) {
			res.Reason = "invalid_best_factor"
			res.Detail = fmt.Sprintf("proposal p=%d e=%d: best_factor %s != (p^e+1)/p^e (%s)",
				prop.Prime, prop.ForcedExponent, exactRatString(prop.BestFactor), exactRatString(expectedBest))
			res.ForcedBatchStatus = "rejected"
			return res
		}
		expectedAlt := exactRatPrimePowerFactor(prop.Prime, prop.ForcedExponent+1)
		if !exactRatEqual(prop.AltFactor, expectedAlt) {
			res.Reason = "invalid_alt_factor"
			res.Detail = fmt.Sprintf("proposal p=%d e=%d: alt_factor %s != (p^(e+1)+1)/p^(e+1) (%s)",
				prop.Prime, prop.ForcedExponent, exactRatString(prop.AltFactor), exactRatString(expectedAlt))
			res.ForcedBatchStatus = "rejected"
			return res
		}
		inFactor, hasInFactor := factorByPrime[prop.Prime]
		if !hasInFactor || !exactRatEqual(inFactor, prop.BestFactor) {
			res.Reason = "non_separable_proposal"
			res.Detail = fmt.Sprintf("proposal p=%d: best_factor %s must appear explicitly in input_factors for separability",
				prop.Prime, exactRatString(prop.BestFactor))
			res.ForcedBatchStatus = "rejected"
			return res
		}
		// Exact independent cross-product: U.Num * h.Num * T.Den * g.Den < T.Num * g.Num * U.Den * h.Den
		if !weightedIndependentDiscountLess(spec.CommonUpperBound, prop.AltFactor, prop.BestFactor, spec.Target) {
			res.Reason = "proposal_not_independently_forced"
			res.Detail = fmt.Sprintf("proposal p=%d failed independent check U*h < target*g (cannot combine discounts across primes)", prop.Prime)
			res.ForcedBatchStatus = "rejected"
			return res
		}
	}

	// 3. Impose all fixed + forced tags and check incoming successor valuations.
	allTags := make([]ForcedBatchTag, 0, len(spec.FixedTags)+len(spec.Proposals))
	allTags = append(allTags, spec.FixedTags...)
	for _, prop := range spec.Proposals {
		allTags = append(allTags, ForcedBatchTag{Prime: prop.Prime, Exponent: prop.ForcedExponent})
	}
	slices.SortFunc(allTags, func(a, b ForcedBatchTag) int {
		if a.Prime < b.Prime {
			return -1
		}
		if a.Prime > b.Prime {
			return 1
		}
		return 0
	})

	checkCollisionFor := func(q, capExp uint64) (uint64, []ForcedCollisionSource) {
		var total uint64
		var sources []ForcedCollisionSource
		for _, tag := range allTags {
			v := primeValuationOfSucc(tag.Prime, tag.Exponent, q)
			if v > 0 {
				total += v
				sources = append(sources, ForcedCollisionSource{
					Prime:     tag.Prime,
					Exponent:  tag.Exponent,
					Valuation: v,
				})
			}
		}
		return total, sources
	}

	if spec.CollisionPrime != 0 {
		var capExp uint64
		for _, tag := range allTags {
			if tag.Prime == spec.CollisionPrime {
				capExp = tag.Exponent
				break
			}
		}
		total, sources := checkCollisionFor(spec.CollisionPrime, capExp)
		res.ForcedCollisionPrime = spec.CollisionPrime
		res.ForcedCollisionCap = capExp
		res.ForcedCollisionIncoming = total
		res.ForcedCollisionSources = sources
		if total > capExp {
			res.OK = true
			res.ForcedBatchStatus = "contradiction"
			return res
		}
		res.Reason = "inconclusive"
		res.Detail = fmt.Sprintf("collision_prime=%d incoming valuation %d does not exceed cap %d", spec.CollisionPrime, total, capExp)
		res.ForcedBatchStatus = "inconclusive"
		return res
	}

	for _, tag := range allTags {
		total, sources := checkCollisionFor(tag.Prime, tag.Exponent)
		if total > tag.Exponent {
			res.OK = true
			res.ForcedBatchStatus = "contradiction"
			res.ForcedCollisionPrime = tag.Prime
			res.ForcedCollisionCap = tag.Exponent
			res.ForcedCollisionIncoming = total
			res.ForcedCollisionSources = sources
			return res
		}
	}

	res.Reason = "inconclusive"
	res.Detail = "no fixed or forced tag had incoming successor valuation exceeding its exact exponent"
	res.ForcedBatchStatus = "inconclusive"
	return res
}

func emitForcedExponentBatchLean(spec *Spec, res Result) string {
	if spec == nil || spec.ForcedBatch == nil || !res.OK || res.ForcedBatchStatus != "contradiction" {
		return ""
	}
	fb := spec.ForcedBatch
	if res.ForcedCollisionPrime == 0 || len(res.ForcedCollisionSources) == 0 {
		return ""
	}

	var b strings.Builder
	b.WriteString("import Init\n\n")
	fmt.Fprintf(&b, "-- Generated by tools/prime-bound-cert (forced_exponent_batch, input sha256: %s)\n", res.InputSHA256)
	b.WriteString("-- Standard axioms only (Bare Init).\n\n")
	b.WriteString("namespace PrimeBoundCert\n\n")

	b.WriteString(`private def feBatch_mulRed (a b c d : Nat) : Prod Nat Nat :=
  let num := a * c
  let den := b * d
  let g := Nat.gcd num den
  if g == 0 then (num, den) else (num / g, den / g)

private def feBatch_prodFactors : List (Prod Nat (Prod Nat Nat)) -> Prod Nat Nat
  | [] => (1, 1)
  | (_, (n, d)) :: rest =>
    let r := feBatch_prodFactors rest
    feBatch_mulRed n d r.1 r.2

private def feBatch_checkFactors : List (Prod Nat (Prod Nat Nat)) -> Bool
  | [] => true
  | (_, (n, d)) :: rest => decide (0 < n) && decide (0 < d) && feBatch_checkFactors rest

private def feBatch_hasPrimeFactor (p gN gD : Nat) : List (Prod Nat (Prod Nat Nat)) -> Bool
  | [] => false
  | (q, (n, d)) :: rest =>
    (q == p && n * gD == gN * d) || feBatch_hasPrimeFactor p gN gD rest

private def feBatch_checkProposals (uN uD tN tD : Nat)
    (factors : List (Prod Nat (Prod Nat Nat))) :
    List (Prod Nat (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat))))) -> Bool
  | [] => true
  | (p, (e, (gN, (gD, (hN, hD))))) :: rest =>
    decide (1 < p) && decide (0 < e) &&
    decide (0 < gD) && decide (0 < hN) && decide (0 < hD) &&
    (gN * (p ^ e) == (p ^ e + 1) * gD) &&
    (hN * (p ^ (e + 1)) == (p ^ (e + 1) + 1) * hD) &&
    feBatch_hasPrimeFactor p gN gD factors &&
    decide (uN * hN * tD * gD < tN * gN * uD * hD) &&
    feBatch_checkProposals uN uD tN tD factors rest

private def feBatch_hasTag (p e : Nat) : List (Prod Nat Nat) -> Bool
  | [] => false
  | (q, f) :: rest => (q == p && f == e) || feBatch_hasTag p e rest

private def feBatch_memPrime (p : Nat) : List (Prod Nat (Prod Nat Nat)) -> Bool
  | [] => false
  | (q, _) :: rest => (q == p) || feBatch_memPrime p rest

private def feBatch_distinctSources : List (Prod Nat (Prod Nat Nat)) -> Bool
  | [] => true
  | (p, _) :: rest => (!feBatch_memPrime p rest) && feBatch_distinctSources rest

private def feBatch_checkSources (q : Nat) (tags : List (Prod Nat Nat)) :
    List (Prod Nat (Prod Nat Nat)) -> Bool
  | [] => true
  | (p, (e, v)) :: rest =>
    feBatch_hasTag p e tags &&
    decide (0 < v) &&
    ((p ^ e + 1) % (q ^ v) == 0) &&
    feBatch_checkSources q tags rest

private def feBatch_sumVals : List (Prod Nat (Prod Nat Nat)) -> Nat
  | [] => 0
  | (_, (_, v)) :: rest => v + feBatch_sumVals rest

private theorem feBatch_checkProposals_sound (uN uD tN tD : Nat)
    (factors : List (Prod Nat (Prod Nat Nat))) :
    forall props, feBatch_checkProposals uN uD tN tD factors props = true ->
      forall prop, List.Mem prop props ->
        uN * prop.2.2.2.2.1 * tD * prop.2.2.2.1 < tN * prop.2.2.1 * uD * prop.2.2.2.2.2 := by
  intro props
  induction props with
  | nil => intro _ _ hm; exact nomatch hm
  | cons hd rest ih =>
    cases hd with
    | mk p r1 =>
      cases r1 with
      | mk e r2 =>
        cases r2 with
        | mk gN r3 =>
          cases r3 with
          | mk gD r4 =>
            cases r4 with
            | mk hN hD =>
              intro h prop hm
              simp only [feBatch_checkProposals] at h
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  Bool.and_eq_true] at h
              cases hm with
              | head => exact of_decide_eq_true h.1.2
              | tail _ ht => exact ih h.2 prop ht

private theorem feBatch_checkSources_sound (q : Nat) (tags : List (Prod Nat Nat)) :
    forall srcs, feBatch_checkSources q tags srcs = true ->
      forall src, List.Mem src srcs ->
        0 < src.2.2 /\ (src.1 ^ src.2.1 + 1) % (q ^ src.2.2) = 0 := by
  intro srcs
  induction srcs with
  | nil => intro _ _ hm; exact nomatch hm
  | cons hd rest ih =>
    cases hd with
    | mk p r1 =>
      cases r1 with
      | mk e v =>
        intro h src hm
        simp only [feBatch_checkSources] at h
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
        cases hm with
        | head => exact And.intro (of_decide_eq_true h.1.1.2) (beq_iff_eq.mp h.1.2)
        | tail _ ht => exact ih h.2 src ht

`)

	// Emit data tables as private noncomputable defs.
	b.WriteString("private noncomputable def feBatch_factors : List (Prod Nat (Prod Nat Nat)) := [\n")
	for i, f := range fb.InputFactors {
		fmt.Fprintf(&b, "  (%d, (%s, %s))", f.Prime, f.Factor.Num.String(), f.Factor.Den.String())
		if i+1 != len(fb.InputFactors) {
			b.WriteByte(',')
		}
		b.WriteByte('\n')
	}
	b.WriteString("]\n\n")

	b.WriteString("private noncomputable def feBatch_proposals : List (Prod Nat (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat))))) := [\n")
	for i, p := range fb.Proposals {
		fmt.Fprintf(&b, "  (%d, (%d, (%s, (%s, (%s, %s)))))",
			p.Prime, p.ForcedExponent,
			p.BestFactor.Num.String(), p.BestFactor.Den.String(),
			p.AltFactor.Num.String(), p.AltFactor.Den.String())
		if i+1 != len(fb.Proposals) {
			b.WriteByte(',')
		}
		b.WriteByte('\n')
	}
	b.WriteString("]\n\n")

	allTags := make([]ForcedBatchTag, 0, len(fb.FixedTags)+len(fb.Proposals))
	allTags = append(allTags, fb.FixedTags...)
	for _, prop := range fb.Proposals {
		allTags = append(allTags, ForcedBatchTag{Prime: prop.Prime, Exponent: prop.ForcedExponent})
	}
	slices.SortFunc(allTags, func(a, b ForcedBatchTag) int {
		if a.Prime < b.Prime {
			return -1
		}
		if a.Prime > b.Prime {
			return 1
		}
		return 0
	})

	b.WriteString("private noncomputable def feBatch_allTags : List (Prod Nat Nat) := [\n")
	for i, tag := range allTags {
		fmt.Fprintf(&b, "  (%d, %d)", tag.Prime, tag.Exponent)
		if i+1 != len(allTags) {
			b.WriteByte(',')
		}
		b.WriteByte('\n')
	}
	b.WriteString("]\n\n")

	b.WriteString("private noncomputable def feBatch_sources : List (Prod Nat (Prod Nat Nat)) := [\n")
	for i, src := range res.ForcedCollisionSources {
		fmt.Fprintf(&b, "  (%d, (%d, %d))", src.Prime, src.Exponent, src.Valuation)
		if i+1 != len(res.ForcedCollisionSources) {
			b.WriteByte(',')
		}
		b.WriteByte('\n')
	}
	b.WriteString("]\n\n")

	uN := fb.CommonUpperBound.Num.String()
	uD := fb.CommonUpperBound.Den.String()
	tN := fb.Target.Num.String()
	tD := fb.Target.Den.String()

	fmt.Fprintf(&b, `private def feBatch_checkAll
    (factors : List (Prod Nat (Prod Nat Nat)))
    (props : List (Prod Nat (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat))))))
    (tags : List (Prod Nat Nat))
    (srcs : List (Prod Nat (Prod Nat Nat))) : Bool :=
  let env := feBatch_prodFactors factors
  feBatch_checkFactors factors &&
  decide (0 < env.2) &&
  decide (env.1 * %s <= %s * env.2) &&
  feBatch_checkProposals %s %s %s %s factors props &&
  feBatch_hasTag %d %d tags &&
  feBatch_distinctSources srcs &&
  feBatch_checkSources %d tags srcs &&
  decide (%d < feBatch_sumVals srcs)

theorem %s :
    (forall prop, List.Mem prop feBatch_proposals ->
      %s * prop.2.2.2.2.1 * %s * prop.2.2.2.1 < %s * prop.2.2.1 * %s * prop.2.2.2.2.2) /\
    (forall src, List.Mem src feBatch_sources ->
      0 < src.2.2 /\ (src.1 ^ src.2.1 + 1) %% (%d ^ src.2.2) = 0) /\
    %d < feBatch_sumVals feBatch_sources := by
  have h : feBatch_checkAll feBatch_factors feBatch_proposals feBatch_allTags feBatch_sources = true := by
    decide +kernel
  unfold feBatch_checkAll at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact And.intro
    (feBatch_checkProposals_sound %s %s %s %s feBatch_factors feBatch_proposals h.1.1.1.1.2)
    (And.intro
      (feBatch_checkSources_sound %d feBatch_allTags feBatch_sources h.1.2)
      (of_decide_eq_true h.2))

end PrimeBoundCert
`,
		uD, uN,
		uN, uD, tN, tD,
		res.ForcedCollisionPrime, res.ForcedCollisionCap,
		res.ForcedCollisionPrime,
		res.ForcedCollisionCap,
		spec.TheoremName,
		uN, tD, tN, uD,
		res.ForcedCollisionPrime,
		res.ForcedCollisionCap,
		uN, uD, tN, tD,
		res.ForcedCollisionPrime,
	)

	return b.String()
}
