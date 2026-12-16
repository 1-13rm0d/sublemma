package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type rawExactRat struct {
	Num json.RawMessage `json:"num"`
	Den json.RawMessage `json:"den"`
}

type rawMandatoryPrime struct {
	Prime                *uint64           `json:"prime"`
	AllowedExps          []json.RawMessage `json:"allowed_exps"`
	DividesTwoPowPlusOne *uint64           `json:"divides_two_pow_plus_one"`
}

type rawOptionalOverride struct {
	Prime         *uint64 `json:"prime"`
	ForbiddenExp1 *bool   `json:"forbidden_exp1"`
}

func parseExactRatJSON(raw *rawExactRat, field string) (ExactRat, error) {
	if raw == nil {
		return ExactRat{}, fmt.Errorf("missing required rational field %q", field)
	}
	num, err := parseBigUint(raw.Num)
	if err != nil {
		return ExactRat{}, fmt.Errorf("%s.num: %w", field, err)
	}
	if num.Sign() <= 0 {
		return ExactRat{}, fmt.Errorf("%s.num must be strictly positive", field)
	}
	den, err := parseBigUint(raw.Den)
	if err != nil {
		return ExactRat{}, fmt.Errorf("%s.den: %w", field, err)
	}
	if den.Sign() <= 0 {
		return ExactRat{}, fmt.Errorf("%s.den must be strictly positive", field)
	}
	if num.BitLen() > maxWeightedRatBits || den.BitLen() > maxWeightedRatBits {
		return ExactRat{}, fmt.Errorf("%s exceeds %d-bit rational cap", field, maxWeightedRatBits)
	}
	r, err := newExactRat(num, den)
	if err != nil {
		return ExactRat{}, fmt.Errorf("%s: %w", field, err)
	}
	return r, nil
}

func parseWeightedProductSpec(
	cutoff *uint64,
	price *rawExactRat,
	budget *uint64,
	prefactor *rawExactRat,
	target *rawExactRat,
	rawMandatory []rawMandatoryPrime,
	rawOverrides []rawOptionalOverride,
) (*WeightedProductSpec, error) {
	if cutoff == nil {
		return nil, fmt.Errorf("weighted_product_bound requires field \"cutoff\"")
	}
	if budget == nil {
		return nil, fmt.Errorf("weighted_product_bound requires field \"budget\"")
	}
	priceRat, err := parseExactRatJSON(price, "price")
	if err != nil {
		return nil, err
	}
	targetRat, err := parseExactRatJSON(target, "target")
	if err != nil {
		return nil, err
	}
	prefRat := weightedRatOne()
	if prefactor != nil {
		prefRat, err = parseExactRatJSON(prefactor, "prefactor")
		if err != nil {
			return nil, err
		}
	}

	if len(rawMandatory) > maxFactors {
		return nil, fmt.Errorf("mandatory count %d exceeds cap %d", len(rawMandatory), maxFactors)
	}
	mandatory := make([]MandatoryPrimeConstraint, len(rawMandatory))
	for i, rm := range rawMandatory {
		if rm.Prime == nil {
			return nil, fmt.Errorf("mandatory[%d] requires field \"prime\"", i)
		}
		if len(rm.AllowedExps) == 0 || len(rm.AllowedExps) > 32 {
			return nil, fmt.Errorf("mandatory[%d].allowed_exps count %d must be in 1..32", i, len(rm.AllowedExps))
		}
		exps := make([]uint64, len(rm.AllowedExps))
		for j, re := range rm.AllowedExps {
			v, err := parseUint64JSON(re)
			if err != nil {
				return nil, fmt.Errorf("mandatory[%d].allowed_exps[%d]: %w", i, j, err)
			}
			exps[j] = v
		}
		var divPtr *uint64
		if rm.DividesTwoPowPlusOne != nil {
			v := *rm.DividesTwoPowPlusOne
			divPtr = &v
		}
		mandatory[i] = MandatoryPrimeConstraint{
			Prime:                *rm.Prime,
			AllowedExps:          exps,
			DividesTwoPowPlusOne: divPtr,
		}
	}

	if len(rawOverrides) > maxFactors {
		return nil, fmt.Errorf("optional_overrides count %d exceeds cap %d", len(rawOverrides), maxFactors)
	}
	overrides := make([]OptionalPrimeOverride, len(rawOverrides))
	for i, ro := range rawOverrides {
		if ro.Prime == nil || ro.ForbiddenExp1 == nil {
			return nil, fmt.Errorf("optional_overrides[%d] requires prime and forbidden_exp1", i)
		}
		overrides[i] = OptionalPrimeOverride{
			Prime:         *ro.Prime,
			ForbiddenExp1: *ro.ForbiddenExp1,
		}
	}

	return &WeightedProductSpec{
		Cutoff:            *cutoff,
		Price:             priceRat,
		Budget:            *budget,
		Prefactor:         prefRat,
		Target:            targetRat,
		Mandatory:         mandatory,
		OptionalOverrides: overrides,
	}, nil
}

func formatExactRat(r ExactRat) string {
	if r.Num == nil || r.Den == nil {
		return ""
	}
	return r.Num.String() + "/" + r.Den.String()
}

func verifyWeightedProductBound(spec *WeightedProductSpec, res Result) Result {
	res.OK = false
	if spec == nil {
		res.Reason = "invalid_weighted_product_spec"
		res.Detail = "missing weighted_product_bound specification"
		return res
	}
	receipt, err := CertifyWeightedProductBound(*spec)
	if err != nil {
		res.Reason = "weighted_product_rejected"
		res.Detail = err.Error()
		return res
	}
	if err := VerifyWeightedProductBoundReceipt(receipt); err != nil {
		res.Reason = "weighted_product_verify_failed"
		res.Detail = err.Error()
		return res
	}
	res.WeightedStatus = receipt.Status
	res.WeightedUpperBound = formatExactRat(receipt.UpperBound)
	res.WeightedTarget = formatExactRat(receipt.Target)
	res.WeightedNontrivialCount = receipt.NontrivialCount
	if receipt.Status != "excluded" {
		res.Reason = "inconclusive"
		res.Detail = fmt.Sprintf("upper bound %s is not strictly below target %s", res.WeightedUpperBound, res.WeightedTarget)
		return res
	}
	res.OK = true
	return res
}

func emitWeightedProductBoundLean(spec *Spec, res Result) string {
	if spec == nil || spec.WeightedProduct == nil || !res.OK || !isValidIdent(spec.TheoremName) {
		return ""
	}
	receipt, err := CertifyWeightedProductBound(*spec.WeightedProduct)
	if err != nil || receipt.Status != "excluded" {
		return ""
	}
	if err := VerifyWeightedProductBoundReceipt(receipt); err != nil {
		return ""
	}

	// Collect nontrivial factors (selectedExp > 0) for exact Lean kernel product verification.
	type leanFactorRow struct {
		prime uint64
		exp   uint64
		w     uint64
		num   *big.Int
		den   *big.Int
	}
	var rows []leanFactorRow
	for _, f := range receipt.Factors {
		if f.SelectedExp == 0 {
			continue
		}
		rows = append(rows, leanFactorRow{
			prime: f.Prime,
			exp:   f.SelectedExp,
			w:     f.Weight,
			num:   f.AdjustedFactor.Num,
			den:   f.AdjustedFactor.Den,
		})
	}

	type mandatoryDivRow struct {
		prime uint64
		expA  uint64
	}
	var divRows []mandatoryDivRow
	for _, m := range receipt.Mandatory {
		if m.DividesTwoPowPlusOne != nil {
			divRows = append(divRows, mandatoryDivRow{
				prime: m.Prime,
				expA:  *m.DividesTwoPowPlusOne,
			})
		}
	}
	sort.Slice(divRows, func(i, j int) bool {
		if divRows[i].prime != divRows[j].prime {
			return divRows[i].prime < divRows[j].prime
		}
		return divRows[i].expA < divRows[j].expA
	})

	var out strings.Builder
	out.WriteString(`import Init

namespace PrimeBoundCert

private def wpPowMod2Bin (m : Nat) : Nat -> Nat -> Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let half := wpPowMod2Bin m fuel (e / 2)
    let sq := half * half % m
    if e % 2 == 0 then sq else (2 * sq) % m

private theorem wpPowMod2Bin_eq (m : Nat) :
    forall fuel e, e < 2 ^ fuel -> wpPowMod2Bin m fuel e = 2 ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have h0 : e = 0 := by
      simp only [Nat.pow_zero] at he
      omega
    subst e
    rfl
  | succ k ih =>
    intro e he
    have hq : e / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      rw [Nat.pow_succ] at he
      exact he
    have hhalf := ih (e / 2) hq
    unfold wpPowMod2Bin
    rw [hhalf]
    dsimp only
    have hsq : (2 ^ (e / 2) % m) * (2 ^ (e / 2) % m) % m = 2 ^ (2 * (e / 2)) % m := by
      rw [<- Nat.mul_mod, <- Nat.pow_add]
      have h2 : e / 2 + e / 2 = 2 * (e / 2) := by omega
      rw [h2]
    cases hpar : (e % 2 == 0)
    . rw [hsq]
      simp only [Bool.false_eq_true, ite_false]
      have hodd : e % 2 = 1 := by
        have hlt : e % 2 < 2 := Nat.mod_lt e (by decide)
        have hne : Not (e % 2 = 0) := by
          intro hz
          rw [hz] at hpar
          contradiction
        omega
      have hsplit : 2 * (e / 2) + 1 = e := by
        have hdm := Nat.div_add_mod e 2
        omega
      rw [Nat.mul_mod, Nat.mod_mod, <- Nat.mul_mod, Nat.mul_comm 2, <- Nat.pow_succ, Nat.succ_eq_add_one, hsplit]
    . rw [hsq]
      simp only [ite_true]
      have heven : e % 2 = 0 := beq_iff_eq.mp hpar
      have hsplit : 2 * (e / 2) = e := by
        have hdm := Nat.div_add_mod e 2
        omega
      rw [hsplit]

private def wpV2Aux : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 || n % 2 != 0 then 0
    else 1 + wpV2Aux fuel (n / 2)

private def wpRatMulRed (a b : Prod Nat Nat) : Prod Nat Nat :=
  let num := a.1 * b.1
  let den := a.2 * b.2
  let g := Nat.gcd num den
  if g == 0 then (num, den) else (num / g, den / g)

private theorem wpRatMulRed_spec (a b : Prod Nat Nat) (ha : 0 < a.2) (hb : 0 < b.2) :
    (wpRatMulRed a b).1 * (a.2 * b.2) = (a.1 * b.1) * (wpRatMulRed a b).2 /\
    0 < (wpRatMulRed a b).2 := by
  unfold wpRatMulRed
  dsimp only
  have hden_pos : 0 < a.2 * b.2 := Nat.mul_pos ha hb
  have hg_pos : 0 < Nat.gcd (a.1 * b.1) (a.2 * b.2) :=
    Nat.gcd_pos_of_pos_right (a.1 * b.1) hden_pos
  have hg_ne : (Nat.gcd (a.1 * b.1) (a.2 * b.2) == 0) = false := by
    cases h : (Nat.gcd (a.1 * b.1) (a.2 * b.2) == 0)
    . rfl
    . have hz : Nat.gcd (a.1 * b.1) (a.2 * b.2) = 0 := beq_iff_eq.mp h
      omega
  rw [hg_ne]
  have hdvd1 : Nat.gcd (a.1 * b.1) (a.2 * b.2) ∣ a.1 * b.1 := Nat.gcd_dvd_left _ _
  have hdvd2 : Nat.gcd (a.1 * b.1) (a.2 * b.2) ∣ a.2 * b.2 := Nat.gcd_dvd_right _ _
  have h1 : a.1 * b.1 / Nat.gcd (a.1 * b.1) (a.2 * b.2) * Nat.gcd (a.1 * b.1) (a.2 * b.2) = a.1 * b.1 :=
    Nat.div_mul_cancel hdvd1
  have h2 : a.2 * b.2 / Nat.gcd (a.1 * b.1) (a.2 * b.2) * Nat.gcd (a.1 * b.1) (a.2 * b.2) = a.2 * b.2 :=
    Nat.div_mul_cancel hdvd2
  apply And.intro
  . have hmul : (a.1 * b.1 / Nat.gcd (a.1 * b.1) (a.2 * b.2) * (a.2 * b.2)) * Nat.gcd (a.1 * b.1) (a.2 * b.2) =
        ((a.1 * b.1) * (a.2 * b.2 / Nat.gcd (a.1 * b.1) (a.2 * b.2))) * Nat.gcd (a.1 * b.1) (a.2 * b.2) := by
      calc (a.1 * b.1 / Nat.gcd (a.1 * b.1) (a.2 * b.2) * (a.2 * b.2)) * Nat.gcd (a.1 * b.1) (a.2 * b.2)
          = (a.1 * b.1 / Nat.gcd (a.1 * b.1) (a.2 * b.2) * Nat.gcd (a.1 * b.1) (a.2 * b.2)) * (a.2 * b.2) := by
            rw [Nat.mul_assoc, Nat.mul_comm (a.2 * b.2), <- Nat.mul_assoc]
        _ = (a.1 * b.1) * (a.2 * b.2) := by rw [h1]
        _ = (a.1 * b.1) * (a.2 * b.2 / Nat.gcd (a.1 * b.1) (a.2 * b.2) * Nat.gcd (a.1 * b.1) (a.2 * b.2)) := by rw [h2]
        _ = ((a.1 * b.1) * (a.2 * b.2 / Nat.gcd (a.1 * b.1) (a.2 * b.2))) * Nat.gcd (a.1 * b.1) (a.2 * b.2) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
  . have hle : Nat.gcd (a.1 * b.1) (a.2 * b.2) <= a.2 * b.2 := Nat.le_of_dvd hden_pos hdvd2
    exact Nat.div_pos hle hg_pos

private def wpRawProd : List (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))) -> Prod Nat Nat
  | [] => (1, 1)
  | (_, (_, (_, (aNum, aDen)))) :: rest =>
    let r := wpRawProd rest
    (aNum * r.1, aDen * r.2)

private def wpCheckFactors (pNum pDen : Nat)
    (rows : List (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))))
    (acc : Prod Nat Nat) : Option (Prod Nat Nat) :=
  match rows with
  | [] => some acc
  | (p, (e, (w, (aNum, aDen)))) :: rest =>
    let pe := p ^ e
    let lhs := aNum * (pe * pNum ^ w)
    let rhs := (pe + 1) * pDen ^ w * aDen
    if decide (0 < aDen) && (wpV2Aux 128 (pe + 1) == w) && (lhs == rhs) then
      wpCheckFactors pNum pDen rest (wpRatMulRed acc (aNum, aDen))
    else
      none

private theorem wpCheckFactors_sound (pNum pDen : Nat) :
    forall rows acc res,
      0 < acc.2 ->
      wpCheckFactors pNum pDen rows acc = some res ->
      res.1 * (acc.2 * (wpRawProd rows).2) = (acc.1 * (wpRawProd rows).1) * res.2 /\
      0 < res.2 /\
      (forall p e w aNum aDen,
        List.Mem (p, (e, (w, (aNum, aDen)))) rows ->
        0 < aDen /\
        aNum * (p ^ e * pNum ^ w) = (p ^ e + 1) * pDen ^ w * aDen) := by
  intro rows
  induction rows with
  | nil =>
    intro acc res hacc hchk
    simp only [wpCheckFactors] at hchk
    injection hchk with heq
    subst res
    exact And.intro (by simp only [wpRawProd, Nat.mul_one]) (And.intro hacc (fun _ _ _ _ _ hm => nomatch hm))
  | cons hd rest ih =>
    cases hd with
    | mk p r1 =>
      cases r1 with
      | mk e r2 =>
        cases r2 with
        | mk w r3 =>
          cases r3 with
          | mk aNum aDen =>
            intro acc res hacc hchk
            simp only [wpCheckFactors] at hchk
            cases hcond : (decide (0 < aDen) && (wpV2Aux 128 (p ^ e + 1) == w) &&
              (aNum * (p ^ e * pNum ^ w) == (p ^ e + 1) * pDen ^ w * aDen))
            . simp only [hcond] at hchk
              contradiction
            . simp only [hcond, ite_true] at hchk
              rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
              have haDen : 0 < aDen := of_decide_eq_true hcond.1.1
              have hident : aNum * (p ^ e * pNum ^ w) = (p ^ e + 1) * pDen ^ w * aDen :=
                beq_iff_eq.mp hcond.2
              have hred := wpRatMulRed_spec acc (aNum, aDen) hacc haDen
              have hrec := ih (wpRatMulRed acc (aNum, aDen)) res hred.2 hchk
              apply And.intro
              . have hmul : (res.1 * (acc.2 * (aDen * (wpRawProd rest).2))) * (wpRatMulRed acc (aNum, aDen)).2 =
                    ((acc.1 * (aNum * (wpRawProd rest).1)) * res.2) * (wpRatMulRed acc (aNum, aDen)).2 := by
                  calc (res.1 * (acc.2 * (aDen * (wpRawProd rest).2))) * (wpRatMulRed acc (aNum, aDen)).2
                      = (res.1 * ((wpRatMulRed acc (aNum, aDen)).2 * (wpRawProd rest).2)) * (acc.2 * aDen) := by
                        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                    _ = (((wpRatMulRed acc (aNum, aDen)).1 * (wpRawProd rest).1) * res.2) * (acc.2 * aDen) := by
                        rw [hrec.1]
                    _ = ((wpRatMulRed acc (aNum, aDen)).1 * (acc.2 * aDen)) * ((wpRawProd rest).1 * res.2) := by
                        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                    _ = ((acc.1 * aNum) * (wpRatMulRed acc (aNum, aDen)).2) * ((wpRawProd rest).1 * res.2) := by
                        rw [hred.1]
                    _ = ((acc.1 * (aNum * (wpRawProd rest).1)) * res.2) * (wpRatMulRed acc (aNum, aDen)).2 := by
                        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                exact Nat.eq_of_mul_eq_mul_right hred.2 hmul
              . apply And.intro hrec.2.1
                intro p' e' w' n' d' hm
                cases hm with
                | head => exact And.intro haDen hident
                | tail _ ht => exact hrec.2.2 p' e' w' n' d' ht

private def wpCheckMandatoryDivs : List (Prod Nat Nat) -> Bool
  | [] => true
  | (p, a) :: rest =>
    decide (0 < p) && decide (a < (1 <<< 64)) &&
    ((wpPowMod2Bin p 64 a + 1) % p == 0) && wpCheckMandatoryDivs rest

private theorem wpCheckMandatoryDivs_sound :
    forall divs, wpCheckMandatoryDivs divs = true ->
      forall p a, List.Mem (p, a) divs -> 0 < p /\ (2 ^ a + 1) % p = 0 := by
  intro divs
  induction divs with
  | nil => intro _ _ _ hm; exact nomatch hm
  | cons hd rest ih =>
    cases hd with
    | mk p a =>
      intro h p' a' hm
      rw [wpCheckMandatoryDivs, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      cases hm with
      | head =>
        have hp : 0 < p := of_decide_eq_true h.1.1.1
        have hlt_shift : a < (1 <<< 64) := of_decide_eq_true h.1.1.2
        have hlt : a < 2 ^ 64 := by
          have hs : (1 <<< 64) = 2 ^ 64 := by decide
          omega
        have hmod := beq_iff_eq.mp h.1.2
        rw [wpPowMod2Bin_eq p 64 a hlt] at hmod
        have hadd : (2 ^ a + 1) % p = (2 ^ a % p + 1) % p := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hadd]
        exact And.intro hp hmod
      | tail _ ht => exact ih h.2 p' a' ht

private def wpCheckBound (cutoff pNum pDen budget prefNum prefDen targNum targDen : Nat)
    (rows : List (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))))
    (divs : List (Prod Nat Nat)) : Bool :=
  decide (0 < pDen) &&
  decide (0 < prefDen) &&
  decide (0 < targDen) &&
  decide ((cutoff + 1) * pDen <= pNum * cutoff) &&
  wpCheckMandatoryDivs divs &&
  let init := wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)
  match wpCheckFactors pNum pDen rows init with
  | none => false
  | some finalRat =>
    decide (finalRat.1 * targDen < targNum * finalRat.2)

private theorem wpCheckBound_sound (cutoff pNum pDen budget prefNum prefDen targNum targDen : Nat)
    (rows : List (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))))
    (divs : List (Prod Nat Nat))
    (h : wpCheckBound cutoff pNum pDen budget prefNum prefDen targNum targDen rows divs = true) :
    (cutoff + 1) * pDen <= pNum * cutoff /\
    (forall p a, List.Mem (p, a) divs -> 0 < p /\ (2 ^ a + 1) % p = 0) /\
    (forall p e w aNum aDen,
      List.Mem (p, (e, (w, (aNum, aDen)))) rows ->
      0 < aDen /\ aNum * (p ^ e * pNum ^ w) = (p ^ e + 1) * pDen ^ w * aDen) /\
    ((prefNum * pNum ^ budget) * (wpRawProd rows).1) * targDen <
      targNum * ((prefDen * pDen ^ budget) * (wpRawProd rows).2) := by
  unfold wpCheckBound at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  have hpDen : 0 < pDen := of_decide_eq_true h.1.1.1.1.1
  have hprefDen : 0 < prefDen := of_decide_eq_true h.1.1.1.1.2
  have htargDen : 0 < targDen := of_decide_eq_true h.1.1.1.2
  have htail : (cutoff + 1) * pDen <= pNum * cutoff := of_decide_eq_true h.1.1.2
  have hdivs := wpCheckMandatoryDivs_sound divs h.1.2
  have hpowDen : 0 < pDen ^ budget := Nat.pow_pos hpDen
  have hinit := wpRatMulRed_spec (prefNum, prefDen) (pNum ^ budget, pDen ^ budget) hprefDen hpowDen
  have hmatch := h.2
  cases hchk : wpCheckFactors pNum pDen rows (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)) with
  | none =>
    simp only [hchk] at hmatch
    contradiction
  | some finalRat =>
    simp only [hchk] at hmatch
    have hlt : finalRat.1 * targDen < targNum * finalRat.2 := of_decide_eq_true hmatch
    have hfs := wpCheckFactors_sound pNum pDen rows _ finalRat hinit.2 hchk
    apply And.intro htail
    apply And.intro hdivs
    apply And.intro hfs.2.2
    have hraw_pos : 0 < (wpRawProd rows).2 := by
      have hmem_pos := hfs.2.2
      clear hlt hmatch hfs hchk h
      induction rows with
      | nil => exact Nat.zero_lt_one
      | cons hd tl ih =>
        cases hd with
        | mk p r1 =>
          cases r1 with
          | mk e r2 =>
            cases r2 with
            | mk w r3 =>
              cases r3 with
              | mk aN aD =>
                simp only [wpRawProd]
                have hd_pos : 0 < aD := (hmem_pos p e w aN aD (List.Mem.head tl)).1
                exact Nat.mul_pos hd_pos (ih (fun p' e' w' n' d' hm => hmem_pos p' e' w' n' d' (List.Mem.tail _ hm)))
    have hlt_scaled :
        (finalRat.1 * targDen) * ((prefDen * pDen ^ budget) * (wpRawProd rows).2) *
          (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 <
        (targNum * finalRat.2) * ((prefDen * pDen ^ budget) * (wpRawProd rows).2) *
          (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 := by
      have hpos_r : 0 < ((prefDen * pDen ^ budget) * (wpRawProd rows).2) *
          (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hprefDen hpowDen) hraw_pos) hinit.2
      rw [Nat.mul_assoc (finalRat.1 * targDen), Nat.mul_assoc (targNum * finalRat.2)]
      exact Nat.mul_lt_mul_of_pos_right hlt hpos_r
    have hlhs_eq :
        (finalRat.1 * targDen) * ((prefDen * pDen ^ budget) * (wpRawProd rows).2) *
          (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 =
        (((prefNum * pNum ^ budget) * (wpRawProd rows).1) * targDen) *
          (finalRat.2 * (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2) := by
      have hstep : finalRat.1 * ((wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 * (wpRawProd rows).2) * (prefDen * pDen ^ budget) =
          ((prefNum * pNum ^ budget) * (wpRawProd rows).1) * (finalRat.2 * (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2) := by
        rw [hfs.1]
        calc ((wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).1 * (wpRawProd rows).1) * finalRat.2 * (prefDen * pDen ^ budget)
            = ((wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).1 * (prefDen * pDen ^ budget)) * ((wpRawProd rows).1 * finalRat.2) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = ((prefNum * pNum ^ budget) * (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2) * ((wpRawProd rows).1 * finalRat.2) := by
              rw [hinit.1]
          _ = ((prefNum * pNum ^ budget) * (wpRawProd rows).1) * (finalRat.2 * (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hrearr :
          (finalRat.1 * targDen) * ((prefDen * pDen ^ budget) * (wpRawProd rows).2) *
            (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 =
          (finalRat.1 * ((wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 * (wpRawProd rows).2) * (prefDen * pDen ^ budget)) * targDen := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hrearr, hstep]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hrhs_eq :
        (targNum * finalRat.2) * ((prefDen * pDen ^ budget) * (wpRawProd rows).2) *
          (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2 =
        (targNum * ((prefDen * pDen ^ budget) * (wpRawProd rows).2)) *
          (finalRat.2 * (wpRatMulRed (prefNum, prefDen) (pNum ^ budget, pDen ^ budget)).2) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs_eq, hrhs_eq] at hlt_scaled
    exact Nat.lt_of_mul_lt_mul_right hlt_scaled

`)

	out.WriteString("private noncomputable def wpFactors : List (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))) := [\n")
	for i, row := range rows {
		fmt.Fprintf(&out, "  (%d, (%d, (%d, (%s, %s))))",
			row.prime, row.exp, row.w, formatCompactNat(row.num), formatCompactNat(row.den))
		if i+1 != len(rows) {
			out.WriteByte(',')
		}
		out.WriteByte('\n')
	}
	out.WriteString("]\n\n")

	out.WriteString("private noncomputable def wpMandatoryDivs : List (Prod Nat Nat) := [\n")
	for i, d := range divRows {
		fmt.Fprintf(&out, "  (%d, %d)", d.prime, d.expA)
		if i+1 != len(divRows) {
			out.WriteByte(',')
		}
		out.WriteByte('\n')
	}
	out.WriteString("]\n\n")

	fmt.Fprintf(&out, `theorem %s :
    (%d + 1) * %s <= %s * %d /\
    (forall p a, List.Mem (p, a) wpMandatoryDivs -> 0 < p /\ (2 ^ a + 1) %% p = 0) /\
    (forall p e w aNum aDen,
      List.Mem (p, (e, (w, (aNum, aDen)))) wpFactors ->
      0 < aDen /\ aNum * (p ^ e * %s ^ w) = (p ^ e + 1) * %s ^ w * aDen) /\
    ((%s * %s ^ %d) * (wpRawProd wpFactors).1) * %s <
      %s * ((%s * %s ^ %d) * (wpRawProd wpFactors).2) :=
  wpCheckBound_sound %d %s %s %d %s %s %s %s wpFactors wpMandatoryDivs (by decide +kernel)

end PrimeBoundCert
`,
		spec.TheoremName,
		receipt.Cutoff, formatCompactNat(receipt.Price.Den), formatCompactNat(receipt.Price.Num), receipt.Cutoff,
		formatCompactNat(receipt.Price.Num), formatCompactNat(receipt.Price.Den),
		formatCompactNat(receipt.Prefactor.Num), formatCompactNat(receipt.Price.Num), receipt.Budget, formatCompactNat(receipt.Target.Den),
		formatCompactNat(receipt.Target.Num), formatCompactNat(receipt.Prefactor.Den), formatCompactNat(receipt.Price.Den), receipt.Budget,
		receipt.Cutoff, formatCompactNat(receipt.Price.Num), formatCompactNat(receipt.Price.Den), receipt.Budget,
		formatCompactNat(receipt.Prefactor.Num), formatCompactNat(receipt.Prefactor.Den),
		formatCompactNat(receipt.Target.Num), formatCompactNat(receipt.Target.Den),
	)

	return out.String()
}
