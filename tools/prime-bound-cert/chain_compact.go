package main

import (
	"fmt"
	"math/big"
	"strings"
)

// formatCompactNat formats a nonnegative integer using hex (0x...) when shorter than decimal,
// remaining strictly pure-ASCII and double-quote-free.
func formatCompactNat(n *big.Int) string {
	dec := n.String()
	hexStr := "0x" + n.Text(16)
	if len(hexStr) < len(dec) {
		return hexStr
	}
	return dec
}

// EstimatePockChainBytes analytically predicts the emitted Lean proof size (total bytes,
// average data bytes per target, and maximum targets fitting under the 512 KiB cap)
// without materializing the full Lean source string.
func EstimatePockChainBytes(chain *PockChainSpec, theoremName string) (totalBytes, bytesPerTarget, maxTargetsPer512KiB int) {
	if chain == nil || len(chain.Certs) == 0 {
		return 0, 0, 0
	}
	w := chain.WindowBits
	if w != 4 && w != 5 {
		w = defaultChainWindowBits
	}
	// Exact boilerplate size for the fixed Lean proof skeleton (without bitmap hex or theorem name).
	var boilerplate int
	if chain.Compact {
		if w == 5 {
			boilerplate = 21350
		} else {
			boilerplate = 19500
		}
	} else {
		if w == 5 {
			boilerplate = 20400
		} else {
			boilerplate = 18550
		}
	}
	bitmapBound := chain.BitmapBound
	if bitmapBound < minChainBitmapBound || bitmapBound > maxChainBitmapBound {
		bitmapBound = defaultChainBitmapBound
	}
	bitmapHexLen := int((bitmapBound + 3) / 4)
	boilerplate += bitmapHexLen + len(theoremName)

	bound := new(big.Int).SetUint64(bitmapBound)
	dataBytes := 0
	targetCount := 0
	for i, cert := range chain.Certs {
		if cert.N == nil || cert.Base == nil {
			return 0, 0, 0
		}
		if cert.IsTarget {
			targetCount++
		}
		var nLen, aLen int
		if chain.Compact {
			nLen = len(formatCompactNat(cert.N))
			aLen = len(formatCompactNat(cert.Base))
		} else {
			nLen = len(cert.N.String())
			aLen = len(cert.Base.String())
		}
		usesLen := len(fmt.Sprintf("%d", cert.StackUses))
		// "  (<n>, (<a>, (<uses>, [" ... "])))" + optional "," + "\n"
		lineBytes := 2 + 1 + nLen + 3 + aLen + 3 + usesLen + 3 + 4 + 1
		if i+1 != len(chain.Certs) {
			lineBytes++
		}
		for j, f := range cert.Factors {
			if f.Q == nil {
				return 0, 0, 0
			}
			if j > 0 {
				lineBytes += 2 // ", "
			}
			var qLen int
			if chain.Compact && f.Q.Cmp(bound) >= 0 {
				qLen = 1 // "0" stack-pop sentinel
			} else if chain.Compact {
				qLen = len(formatCompactNat(f.Q))
			} else {
				qLen = len(f.Q.String())
			}
			expLen := len(fmt.Sprintf("%d", f.Exp))
			lineBytes += 1 + qLen + 2 + expLen + 1 // "(<q>, <exp>)"
		}
		dataBytes += lineBytes
	}

	totalBytes = boilerplate + dataBytes
	if targetCount > 0 {
		bytesPerTarget = (dataBytes + targetCount - 1) / targetCount
		if bytesPerTarget < 1 {
			bytesPerTarget = 1
		}
		avail := maxLeanFileBytes - boilerplate
		if avail > 0 {
			maxTargetsPer512KiB = avail / bytesPerTarget
		}
	}
	return totalBytes, bytesPerTarget, maxTargetsPer512KiB
}

func emitPockChainCompactLean(spec *Spec, res Result) string {
	chain := spec.PockChain
	w := chain.WindowBits
	maxBits := 0
	for _, cert := range chain.Certs {
		bits := new(big.Int).Sub(cert.N, big.NewInt(1)).BitLen()
		if bits > maxBits {
			maxBits = bits
		}
	}
	fuel := maxBits/w + 1
	bitmap := buildSmallPrimeBitmap(chain.BitmapBound)
	bound := new(big.Int).SetUint64(chain.BitmapBound)

	var out strings.Builder
	out.WriteString(`import Init

namespace PrimeBoundCert

`)
	emitChainPowLean(&out, w)

	out.WriteString(`def IsPrimeNat (p : Nat) : Prop :=
  2 <= p /\ forall d : Nat, 2 <= d -> d * d <= p -> p % d != 0

def FactorProd : List (Prod Nat Nat) -> Nat
  | [] => 1
  | (q, e) :: rest => q ^ e * FactorProd rest

inductive PocklingtonCertified : Nat -> Prop
  | small (p : Nat) : IsPrimeNat p -> PocklingtonCertified p
  | step (n a : Nat) (factors : List (Prod Nat Nat)) :
      2 <= n -> 2 <= a -> a < n ->
      0 < FactorProd factors ->
      (n - 1) % FactorProd factors = 0 ->
      n < FactorProd factors * FactorProd factors ->
      a ^ (n - 1) % n = 1 ->
      (forall q e, List.Mem (q, e) factors -> PocklingtonCertified q) ->
      (forall q e, List.Mem (q, e) factors ->
        1 <= e /\
        0 < a ^ ((n - 1) / q) % n /\
        Nat.gcd (a ^ ((n - 1) / q) % n - 1) n = 1) ->
      PocklingtonCertified n

private def noDivisorUpTo (n : Nat) : Nat -> Bool
  | 0 => true
  | 1 => true
  | d + 2 =>
    let div := d + 2
    ((div * div > n) || (n % div != 0)) && noDivisorUpTo n (d + 1)

private def isPrimeTrial (n : Nat) : Bool :=
  decide (2 <= n) && noDivisorUpTo n 32

private theorem noDivisorUpTo_sound (n : Nat) :
    forall m, noDivisorUpTo n m = true ->
      forall d, 2 <= d -> d <= m -> d * d <= n -> n % d != 0 := by
  intro m
  induction m with
  | zero => intro _ d hd hle _; omega
  | succ k ih =>
    cases k with
    | zero => intro _ d hd hle _; omega
    | succ j =>
      intro h d hd hle hsq
      rw [noDivisorUpTo, Bool.and_eq_true] at h
      by_cases heq : d = j + 2
      . subst d
        have h1 := h.1
        rw [Bool.or_eq_true] at h1
        cases h1 with
        | inl hgt =>
          have : (j + 2) * (j + 2) > n := of_decide_eq_true hgt
          omega
        | inr hnz => exact hnz
      . exact ih h.2 d hd (by omega) hsq

private theorem isPrimeTrial_sound (n : Nat) (hlt : n < 1024) (h : isPrimeTrial n = true) :
    IsPrimeNat n := by
  rw [isPrimeTrial, Bool.and_eq_true] at h
  apply And.intro (of_decide_eq_true h.1)
  intro d hd hsq
  have hle : d <= 32 := by
    by_cases hgt : 33 <= d
    . have : 33 * 33 <= d * d := Nat.mul_le_mul hgt hgt
      omega
    . omega
  exact noDivisorUpTo_sound n 32 h.2 d hd hle hsq

private def isSmallPrimeBit (bitmap bound p : Nat) : Bool :=
  decide (p < bound) && (((bitmap >>> p) &&& 1) == 1)

private def checkBitmapSound (bitmap : Nat) : Nat -> Bool
  | 0 => true
  | k + 1 =>
    (if ((bitmap >>> k) &&& 1) == 1 then isPrimeTrial k else true) &&
      checkBitmapSound bitmap k

private theorem checkBitmapSound_spec (bitmap : Nat) :
    forall bound p, checkBitmapSound bitmap bound = true ->
      p < bound -> (((bitmap >>> p) &&& 1) == 1) = true ->
      isPrimeTrial p = true := by
  intro bound
  induction bound with
  | zero =>
    intro p _ hp _
    omega
  | succ k ih =>
    intro p h hp hbit
    rw [checkBitmapSound, Bool.and_eq_true] at h
    by_cases heq : p = k
    . subst p
      have h1 := h.1
      simp only [hbit, ite_true] at h1
      exact h1
    . exact ih p h.2 (by omega) hbit

private theorem isSmallPrimeBit_sound (bitmap bound p : Nat)
    (hbound : bound <= 1024)
    (hbmp : checkBitmapSound bitmap bound = true)
    (hbit : isSmallPrimeBit bitmap bound p = true) :
    PocklingtonCertified p := by
  rw [isSmallPrimeBit, Bool.and_eq_true] at hbit
  have hlt : p < bound := of_decide_eq_true hbit.1
  have htr : isPrimeTrial p = true := checkBitmapSound_spec bitmap bound p hbmp hlt hbit.2
  exact PocklingtonCertified.small p (isPrimeTrial_sound p (Nat.lt_of_lt_of_le hlt hbound) htr)

private def powNat (b : Nat) : Nat -> Nat
  | 0 => 1
  | e + 1 => b * powNat b e

private theorem powNat_eq (b : Nat) : forall e, powNat b e = b ^ e := by
  intro e
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [powNat, ih, Nat.pow_succ, Nat.mul_comm]

private def consumeFactorCompact (bitmap bound q : Nat)
    (stack : List (Prod Nat Nat)) : Option (Prod Nat (List (Prod Nat Nat))) :=
  if q == 0 then
    match stack with
    | [] => none
    | (p, rem) :: rest =>
      if decide (0 < rem) then
        if rem == 1 then
          some (p, rest)
        else
          some (p, (p, rem - 1) :: rest)
      else
        none
  else if isSmallPrimeBit bitmap bound q then
    some (q, stack)
  else
    none

private theorem consumeFactorCompact_sound (bitmap bound q : Nat)
    (hbound : bound <= 1024)
    (hbmp : checkBitmapSound bitmap bound = true) :
    forall stack p nextStack,
      (forall s rem, List.Mem (s, rem) stack -> PocklingtonCertified s) ->
      consumeFactorCompact bitmap bound q stack = some (p, nextStack) ->
      PocklingtonCertified p /\
      (forall s rem, List.Mem (s, rem) nextStack -> PocklingtonCertified s) := by
  intro stack p nextStack hstack hcons
  unfold consumeFactorCompact at hcons
  cases hq0 : (q == 0)
  . simp only [hq0] at hcons
    cases hbit : isSmallPrimeBit bitmap bound q
    . simp only [hbit] at hcons
      contradiction
    . simp only [hbit, ite_true] at hcons
      injection hcons with hpair
      injection hpair with hp hns
      subst p; subst nextStack
      exact And.intro (isSmallPrimeBit_sound bitmap bound q hbound hbmp hbit) hstack
  . simp only [hq0, ite_true] at hcons
    cases stack with
    | nil =>
      simp only [] at hcons
      contradiction
    | cons hd rest =>
      cases hd with
      | mk sp rem =>
        simp only [] at hcons
        cases hpos : decide (0 < rem)
        . simp only [hpos] at hcons
          contradiction
        . simp only [hpos, ite_true] at hcons
          have hcert_sp : PocklingtonCertified sp := hstack sp rem (List.Mem.head rest)
          cases hrem : (rem == 1)
          . simp only [hrem] at hcons
            injection hcons with hpair
            injection hpair with hp hns
            subst p; subst nextStack
            apply And.intro hcert_sp
            intro s r hmem
            cases hmem with
            | head => exact hcert_sp
            | tail _ htail => exact hstack s r (List.Mem.tail _ htail)
          . simp only [hrem, ite_true] at hcons
            injection hcons with hpair
            injection hpair with hp hns
            subst p; subst nextStack
            apply And.intro hcert_sp
            intro s r hmem
            exact hstack s r (List.Mem.tail _ hmem)

private theorem shift_one_eq_pow (w fuel : Nat) :
    (1 <<< (w * fuel)) = (2 ^ w) ^ fuel := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

`)

	fmt.Fprintf(&out, `private def checkFactorsAndGcdsCompact (a n fuel bitmap bound : Nat)
    (factors : List (Prod Nat Nat))
    (stack : List (Prod Nat Nat)) : Option (Prod Nat (List (Prod Nat Nat))) :=
  match factors with
  | [] => some (1, stack)
  | (q, e) :: rest =>
    if decide (1 <= e) then
      match consumeFactorCompact bitmap bound q stack with
      | none => none
      | some (p, next) =>
        let r := powMod%d a n fuel ((n - 1) / p)
        if decide (0 < r) && (Nat.gcd (r - 1) n == 1) then
          match checkFactorsAndGcdsCompact a n fuel bitmap bound rest next with
          | none => none
          | some (f, finalStack) => some (powNat p e * f, finalStack)
        else
          none
    else
      none

private theorem checkFactorsAndGcdsCompact_sound (a n fuel bitmap bound : Nat)
    (hbound : bound <= 1024)
    (hbmp : checkBitmapSound bitmap bound = true)
    (hlt : n - 1 < %d ^ fuel) :
    forall factors stack f finalStack,
      (forall s rem, List.Mem (s, rem) stack -> PocklingtonCertified s) ->
      checkFactorsAndGcdsCompact a n fuel bitmap bound factors stack = some (f, finalStack) ->
      Exists fun resolved : List (Prod Nat Nat) =>
        f = FactorProd resolved /\
        (forall q e, List.Mem (q, e) resolved -> PocklingtonCertified q) /\
        (forall q e, List.Mem (q, e) resolved ->
          1 <= e /\
          0 < a ^ ((n - 1) / q) %% n /\
          Nat.gcd (a ^ ((n - 1) / q) %% n - 1) n = 1) /\
        (forall s rem, List.Mem (s, rem) finalStack -> PocklingtonCertified s) := by
  intro factors
  induction factors with
  | nil =>
    intro stack f finalStack hstack hchk
    simp only [checkFactorsAndGcdsCompact] at hchk
    injection hchk with hpair
    injection hpair with hf hs
    subst f; subst finalStack
    exact Exists.intro [] (And.intro rfl (And.intro (fun _ _ hm => nomatch hm) (And.intro (fun _ _ hm => nomatch hm) hstack)))
  | cons hd rest ih =>
    cases hd with
    | mk q e =>
      intro stack f finalStack hstack hchk
      simp only [checkFactorsAndGcdsCompact] at hchk
      cases he : decide (1 <= e)
      . simp only [he] at hchk
        contradiction
      . simp only [he, ite_true] at hchk
        have he1 : 1 <= e := of_decide_eq_true he
        cases hcons : consumeFactorCompact bitmap bound q stack with
        | none =>
          simp only [hcons] at hchk
          contradiction
        | some pr =>
          cases pr with
          | mk p next =>
            simp only [hcons] at hchk
            have hcons_ok := consumeFactorCompact_sound bitmap bound q hbound hbmp stack p next hstack hcons
            cases hgcd : (decide (0 < powMod%d a n fuel ((n - 1) / p)) && (Nat.gcd (powMod%d a n fuel ((n - 1) / p) - 1) n == 1))
            . simp only [hgcd] at hchk
              contradiction
            . simp only [hgcd, ite_true] at hchk
              rw [Bool.and_eq_true] at hgcd
              have hdiv_le : (n - 1) / p <= n - 1 := Nat.div_le_self (n - 1) p
              have hpow : powMod%d a n fuel ((n - 1) / p) = a ^ ((n - 1) / p) %% n :=
                powMod%d_eq a n fuel ((n - 1) / p) (Nat.lt_of_le_of_lt hdiv_le hlt)
              rw [hpow] at hgcd
              have hpos_r : 0 < a ^ ((n - 1) / p) %% n := of_decide_eq_true hgcd.1
              have hgcd_eq : Nat.gcd (a ^ ((n - 1) / p) %% n - 1) n = 1 := beq_iff_eq.mp hgcd.2
              cases hrec : checkFactorsAndGcdsCompact a n fuel bitmap bound rest next with
              | none =>
                simp only [hrec] at hchk
                contradiction
              | some rf =>
                cases rf with
                | mk frest fs =>
                  simp only [hrec] at hchk
                  injection hchk with hpair
                  injection hpair with hf hs
                  subst f; subst finalStack
                  have hrec_ok := ih next frest fs hcons_ok.2 hrec
                  cases hrec_ok with
                  | intro resolved_rest hrr =>
                    refine Exists.intro ((p, e) :: resolved_rest) ?_
                    apply And.intro
                    . rw [FactorProd, powNat_eq, hrr.1]
                    . apply And.intro
                      . intro q' e' hmem
                        cases hmem with
                        | head => exact hcons_ok.1
                        | tail _ htail => exact hrr.2.1 q' e' htail
                      . apply And.intro
                        . intro q' e' hmem
                          cases hmem with
                          | head => exact And.intro he1 (And.intro hpos_r hgcd_eq)
                          | tail _ htail => exact hrr.2.2.1 q' e' htail
                        . exact hrr.2.2.2

private def checkPockChainCompact (bitmap bound fuel : Nat)
    (certs : List (Prod Nat (Prod Nat (Prod Nat (List (Prod Nat Nat))))))
    (stack : List (Prod Nat Nat)) : Bool :=
  match certs with
  | [] => stack.isEmpty
  | (n, (a, (uses, factors))) :: rest =>
    decide (2 <= n) && decide (2 <= a) && decide (a < n) &&
    decide (n - 1 < (1 <<< (%d * fuel))) &&
    match checkFactorsAndGcdsCompact a n fuel bitmap bound factors stack with
    | none => false
    | some (f, stack') =>
      decide (0 < f) && ((n - 1) %% f == 0) && decide (n < f * f) &&
      (powMod%d a n fuel (n - 1) == 1) &&
      let nextStack := if uses == 0 then stack' else (n, uses) :: stack'
      checkPockChainCompact bitmap bound fuel rest nextStack

private theorem checkPockChainCompact_sound (bitmap bound fuel : Nat)
    (hbound : bound <= 1024)
    (hbmp : checkBitmapSound bitmap bound = true) :
    forall certs stack,
      (forall p rem, List.Mem (p, rem) stack -> PocklingtonCertified p) ->
      checkPockChainCompact bitmap bound fuel certs stack = true ->
      forall entry, List.Mem entry certs -> PocklingtonCertified entry.1 := by
  intro certs
  induction certs with
  | nil => intro _ _ _ _ hm; exact nomatch hm
  | cons hd rest ih =>
    cases hd with
    | mk n rest1 =>
      cases rest1 with
      | mk a rest2 =>
        cases rest2 with
        | mk uses factors =>
          intro stack hstack hchk entry hmem
          simp only [checkPockChainCompact] at hchk
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
          have hn2 : 2 <= n := of_decide_eq_true hchk.1.1.1.1
          have ha2 : 2 <= a := of_decide_eq_true hchk.1.1.1.2
          have han : a < n := of_decide_eq_true hchk.1.1.2
          have hlt_shift : n - 1 < (1 <<< (%d * fuel)) := of_decide_eq_true hchk.1.2
          have hlt_pow : n - 1 < %d ^ fuel := by
            have hs : (1 <<< (%d * fuel)) = %d ^ fuel := shift_one_eq_pow %d fuel
            omega
          have htail := hchk.2
          cases hfs : checkFactorsAndGcdsCompact a n fuel bitmap bound factors stack with
          | none =>
            simp only [hfs] at htail
            contradiction
          | some rf =>
            cases rf with
            | mk f stack' =>
              simp only [hfs] at htail
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at htail
              have hfs_ok := checkFactorsAndGcdsCompact_sound a n fuel bitmap bound hbound hbmp hlt_pow factors stack f stack' hstack hfs
              cases hfs_ok with
              | intro resolved hres =>
                have hf_eq : f = FactorProd resolved := hres.1
                have hf_pos : 0 < FactorProd resolved := by rw [<- hf_eq]; exact of_decide_eq_true htail.1.1.1.1
                have hf_dvd : (n - 1) %% FactorProd resolved = 0 := by rw [<- hf_eq]; exact beq_iff_eq.mp htail.1.1.1.2
                have hf_sq : n < FactorProd resolved * FactorProd resolved := by rw [<- hf_eq]; exact of_decide_eq_true htail.1.1.2
                have hfermat : a ^ (n - 1) %% n = 1 := by
                  have hp := powMod%d_eq a n fuel (n - 1) hlt_pow
                  rw [<- hp]
                  exact beq_iff_eq.mp htail.1.2
                have hcert_n : PocklingtonCertified n :=
                  PocklingtonCertified.step n a resolved hn2 ha2 han hf_pos hf_dvd hf_sq hfermat hres.2.1 hres.2.2.1
                have hnext_stack : forall p rem, List.Mem (p, rem) (if uses == 0 then stack' else (n, uses) :: stack') -> PocklingtonCertified p := by
                  intro p rem hm
                  by_cases hu : (uses == 0) = true
                  . simp only [hu, ite_true] at hm
                    exact hres.2.2.2 p rem hm
                  . simp only [hu] at hm
                    cases hm with
                    | head => exact hcert_n
                    | tail _ htm => exact hres.2.2.2 p rem htm
                cases hmem with
                | head => exact hcert_n
                | tail _ hrem => exact ih _ hnext_stack htail.2 entry hrem

`, w, 1<<w, w, w, w, w, w, w, w, 1<<w, w, 1<<w, w, w)

	fmt.Fprintf(&out, "private def smallPrimeBitmap : Nat := 0x%s\n\n", bitmap.Text(16))
	out.WriteString("noncomputable def certChain : List (Prod Nat (Prod Nat (Prod Nat (List (Prod Nat Nat))))) := [\n")
	for i, cert := range chain.Certs {
		fmt.Fprintf(&out, "  (%s, (%s, (%d, [", formatCompactNat(cert.N), formatCompactNat(cert.Base), cert.StackUses)
		for j, factor := range cert.Factors {
			if j != 0 {
				out.WriteString(", ")
			}
			if factor.Q.Cmp(bound) >= 0 {
				fmt.Fprintf(&out, "(0, %d)", factor.Exp)
			} else {
				fmt.Fprintf(&out, "(%s, %d)", formatCompactNat(factor.Q), factor.Exp)
			}
		}
		out.WriteString("])))")
		if i+1 != len(chain.Certs) {
			out.WriteByte(',')
		}
		out.WriteByte('\n')
	}
	out.WriteString("]\n\n")

	fmt.Fprintf(&out, `theorem %s :
    forall entry, List.Mem entry certChain -> PocklingtonCertified entry.1 :=
  checkPockChainCompact_sound smallPrimeBitmap %d %d (by decide) (by decide +kernel)
    certChain [] (fun _ _ h => nomatch h) (by decide +kernel)

end PrimeBoundCert
`, spec.TheoremName, chain.BitmapBound, fuel)

	return out.String()
}
