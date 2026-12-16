package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"strings"
)

const (
	defaultChainWindowBits  = 4
	defaultChainBitmapBound = 256
	minChainBitmapBound     = 4
	maxChainBitmapBound     = 1024
	maxChainCerts           = 1024
	maxChainFactorsPerCert  = 64
	maxChainExp             = 256
	maxLeanFileBytes        = 512 * 1024
)

type PockChainSpec struct {
	WindowBits  int
	BitmapBound uint64
	Compact     bool
	Certs       []PockChainCert
}

type PockChainCert struct {
	N         *big.Int
	Base      *big.Int
	Factors   []PockChainFactor
	StackUses int
	IsTarget  bool
}

type PockChainFactor struct {
	Q   *big.Int
	Exp int
}

type rawPockChainCert struct {
	N         json.RawMessage      `json:"n"`
	Base      json.RawMessage      `json:"base"`
	Factors   []rawPockChainFactor `json:"factors"`
	StackUses *int                 `json:"stack_uses"`
	IsTarget  *bool                `json:"is_target"`
}

type rawPockChainFactor struct {
	Q   json.RawMessage `json:"q"`
	Exp *int            `json:"exp"`
}

func parsePockChain(windowBits *int, bitmapBound *uint64, rawCerts []rawPockChainCert) (*PockChainSpec, error) {
	spec := &PockChainSpec{
		WindowBits:  defaultChainWindowBits,
		BitmapBound: defaultChainBitmapBound,
	}
	if windowBits != nil {
		spec.WindowBits = *windowBits
	}
	if spec.WindowBits != 4 && spec.WindowBits != 5 {
		return nil, fmt.Errorf("window_bits must be 4 or 5")
	}
	if bitmapBound != nil {
		spec.BitmapBound = *bitmapBound
	}
	if spec.BitmapBound < minChainBitmapBound || spec.BitmapBound > maxChainBitmapBound {
		return nil, fmt.Errorf("bitmap_bound must be in [%d, %d]", minChainBitmapBound, maxChainBitmapBound)
	}
	if len(rawCerts) == 0 || len(rawCerts) > maxChainCerts {
		return nil, fmt.Errorf("certs must contain between 1 and %d entries", maxChainCerts)
	}

	spec.Certs = make([]PockChainCert, len(rawCerts))
	for i, raw := range rawCerts {
		cert := &spec.Certs[i]
		var err error
		cert.N, err = parseBigUint(raw.N)
		if err != nil {
			return nil, fmt.Errorf("certs[%d].n: %w", i, err)
		}
		cert.Base, err = parseBigUint(raw.Base)
		if err != nil {
			return nil, fmt.Errorf("certs[%d].base: %w", i, err)
		}
		if raw.StackUses != nil {
			cert.StackUses = *raw.StackUses
		}
		if cert.StackUses < 0 {
			return nil, fmt.Errorf("certs[%d].stack_uses must be nonnegative", i)
		}
		cert.IsTarget = cert.StackUses == 0
		if raw.IsTarget != nil {
			cert.IsTarget = *raw.IsTarget
		}
		if len(raw.Factors) == 0 || len(raw.Factors) > maxChainFactorsPerCert {
			return nil, fmt.Errorf("certs[%d].factors must contain between 1 and %d entries", i, maxChainFactorsPerCert)
		}
		cert.Factors = make([]PockChainFactor, len(raw.Factors))
		for j, factor := range raw.Factors {
			q, err := parseBigUint(factor.Q)
			if err != nil {
				return nil, fmt.Errorf("certs[%d].factors[%d].q: %w", i, j, err)
			}
			if factor.Exp == nil || *factor.Exp < 1 || *factor.Exp > maxChainExp {
				return nil, fmt.Errorf("certs[%d].factors[%d].exp must be in [1, %d]", i, j, maxChainExp)
			}
			cert.Factors[j] = PockChainFactor{Q: q, Exp: *factor.Exp}
		}
	}
	return spec, nil
}

func buildSmallPrimeBitmap(bound uint64) *big.Int {
	bitmap := new(big.Int)
	for p := uint64(2); p < bound; p++ {
		if isPrimeUint64(p) {
			bitmap.SetBit(bitmap, int(p), 1)
		}
	}
	return bitmap
}

// chainFailure preserves the result metadata supplied by the caller.
func chainFailure(res Result, reason string) Result {
	res.OK = false
	res.Reason = reason
	res.Detail = "pocklington_chain verification rejected: " + reason
	return res
}

func verifyPockChain(spec *PockChainSpec, res Result) Result {
	res.OK = false
	res.CertCount = 0
	res.TargetCount = 0
	res.WindowBits = 0
	res.BitmapBound = 0
	res.Compact = false
	res.EstimatedLeanBytes = 0
	res.BytesPerTarget = 0
	res.MaxTargetsPer512KiB = 0

	fail := func(reason string) Result {
		return chainFailure(res, reason)
	}
	if spec == nil || len(spec.Certs) == 0 || len(spec.Certs) > maxChainCerts {
		return fail("invalid_chain")
	}
	if spec.WindowBits != 4 && spec.WindowBits != 5 {
		return fail("invalid_window_bits")
	}
	if spec.BitmapBound < minChainBitmapBound || spec.BitmapBound > maxChainBitmapBound {
		return fail("invalid_bitmap_bound")
	}

	type stackEntry struct {
		p   *big.Int
		rem int
	}

	one := big.NewInt(1)
	two := big.NewInt(2)
	bound := new(big.Int).SetUint64(spec.BitmapBound)
	bitmap := buildSmallPrimeBitmap(spec.BitmapBound)
	stack := make([]stackEntry, 0, len(spec.Certs))
	targetCount := 0

	for _, cert := range spec.Certs {
		n, a := cert.N, cert.Base
		if n == nil || n.Cmp(two) < 0 {
			return fail("invalid_n")
		}
		if a == nil || a.Cmp(two) < 0 || a.Cmp(n) >= 0 {
			return fail("invalid_base")
		}
		if cert.StackUses < 0 {
			return fail("invalid_stack_uses")
		}
		if len(cert.Factors) == 0 || len(cert.Factors) > maxChainFactorsPerCert {
			return fail("invalid_factors")
		}

		nMinusOne := new(big.Int).Sub(n, one)
		product := big.NewInt(1)
		seen := make(map[string]struct{}, len(cert.Factors))

		for _, factor := range cert.Factors {
			q := factor.Q
			if q == nil || q.Cmp(two) < 0 {
				return fail("composite_factor")
			}
			key := q.Text(16)
			if _, exists := seen[key]; exists {
				return fail("duplicate_factor")
			}
			seen[key] = struct{}{}
			if factor.Exp < 1 || factor.Exp > maxChainExp {
				return fail("invalid_exp")
			}

			if q.Cmp(bound) < 0 {
				p := q.Uint64()
				if !isPrimeUint64(p) || bitmap.Bit(int(p)) != 1 {
					return fail("composite_factor")
				}
			} else {
				if len(stack) == 0 {
					return fail("unverified_large_factor")
				}
				top := &stack[len(stack)-1]
				if top.p.Cmp(q) != 0 {
					return fail("out_of_order_stack")
				}
				top.rem--
				if top.rem == 0 {
					stack = stack[:len(stack)-1]
				}
			}

			power, ok := powBounded(q, factor.Exp, nMinusOne)
			if !ok || power == nil || power.Sign() <= 0 {
				return fail("factor_not_dividing")
			}
			if product.Cmp(new(big.Int).Quo(nMinusOne, power)) > 0 {
				return fail("factor_not_dividing")
			}
			product.Mul(product, power)
		}

		if new(big.Int).Mod(nMinusOne, product).Sign() != 0 {
			return fail("factor_not_dividing")
		}
		if new(big.Int).Mul(product, product).Cmp(n) <= 0 {
			return fail("factor_bound_fail")
		}
		if new(big.Int).Exp(a, nMinusOne, n).Cmp(one) != 0 {
			return fail("fermat_fail")
		}
		for _, factor := range cert.Factors {
			exponent := new(big.Int).Quo(nMinusOne, factor.Q)
			r := new(big.Int).Exp(a, exponent, n)
			if r.Sign() <= 0 {
				return fail("gcd_fail")
			}
			r.Sub(r, one)
			if new(big.Int).GCD(nil, nil, r, n).Cmp(one) != 0 {
				return fail("gcd_fail")
			}
		}

		if cert.StackUses > 0 {
			stack = append(stack, stackEntry{p: n, rem: cert.StackUses})
		}
		if cert.IsTarget {
			targetCount++
		}
	}

	if len(stack) != 0 {
		return fail("unconsumed_stack_entry")
	}
	if targetCount == 0 {
		return fail("no_targets")
	}

	res.OK = true
	res.CertCount = len(spec.Certs)
	res.TargetCount = targetCount
	res.WindowBits = spec.WindowBits
	res.BitmapBound = spec.BitmapBound
	res.Compact = spec.Compact
	thmName := res.TheoremName
	if thmName == "" {
		thmName = "prime_bound"
	}
	estTotal, estPerTarget, estMax512 := EstimatePockChainBytes(spec, thmName)
	res.EstimatedLeanBytes = estTotal
	res.BytesPerTarget = estPerTarget
	res.MaxTargetsPer512KiB = estMax512
	return res
}

func emitChainPowLean(out *strings.Builder, w int) {
	radix := 1 << w

	out.WriteString(`private def sqMod (x m : Nat) : Nat :=
  x * x % m

private theorem sqMod_eq (a m k : Nat) :
    sqMod (a ^ k % m) m = a ^ (k + k) % m := by
  unfold sqMod
  rw [Nat.pow_add]
  exact (Nat.mul_mod (a ^ k) (a ^ k) m).symm

private theorem mul_mod_pow_step (a m k : Nat) :
    ((a ^ k % m) * (a % m)) % m = a ^ (k + 1) % m := by
  rw [Nat.pow_succ]
  exact (Nat.mul_mod (a ^ k) a m).symm

`)

	fmt.Fprintf(out, "private structure PowTable%d where\n", w)
	for i := 0; i < radix; i++ {
		fmt.Fprintf(out, "  t%d : Nat\n", i)
	}

	fmt.Fprintf(out, "\nprivate def pow%dMod (x m : Nat) : Nat :=\n", radix)
	for i := 0; i < w; i++ {
		fmt.Fprintf(out, "  let x := sqMod x m\n")
	}
	out.WriteString("  x\n\n")

	fmt.Fprintf(out, `private theorem pow%dMod_eq (a m k : Nat) :
    pow%dMod (a ^ k %% m) m = a ^ (k * %d) %% m := by
  simp only [pow%dMod, sqMod_eq]
  congr 2
  omega

`, radix, radix, radix, radix)

	fmt.Fprintf(out, "private def mkPowTable%d (a m : Nat) : PowTable%d :=\n", w, w)
	out.WriteString("  let t0 := 1 % m\n")
	out.WriteString("  let t1 := a % m\n")
	for i := 2; i < radix; i++ {
		fmt.Fprintf(out, "  let t%d := t%d * t1 %% m\n", i, i-1)
	}
	out.WriteString("  { ")
	for i := 0; i < radix; i++ {
		if i > 0 {
			out.WriteString(", ")
		}
		fmt.Fprintf(out, "t%d", i)
	}
	out.WriteString(" }\n\n")

	fmt.Fprintf(out, "private def lookupPow%d (t : PowTable%d) : Nat -> Nat\n", w, w)
	for i := 0; i < radix; i++ {
		fmt.Fprintf(out, "  | %d => t.t%d\n", i, i)
	}
	fmt.Fprintf(out, "  | _ + %d => t.t0\n\n", radix)

	fmt.Fprintf(out, `private theorem lookupPow%d_eq (a m d : Nat) (hd : d < %d) :
    lookupPow%d (mkPowTable%d a m) d = a ^ d %% m := by
  have s2 : (a %% m * (a %% m)) %% m = a ^ 2 %% m := by
    simpa only [Nat.pow_one] using mul_mod_pow_step a m 1
  match d with
  | 0 => rfl
  | 1 => simp [lookupPow%d, mkPowTable%d]
  | 2 => exact s2
`, w, radix, w, w, w, w)
	for i := 3; i < radix; i++ {
		fmt.Fprintf(out, "  | %d => simp only [lookupPow%d, mkPowTable%d, s2, mul_mod_pow_step]\n", i, w, w)
	}
	fmt.Fprintf(out, "  | _ + %d => omega\n\n", radix)

	fmt.Fprintf(out, `private def powMod%dGo (t : PowTable%d) (m : Nat) : Nat -> Nat -> Nat
  | 0, _ => 1 %% m
  | fuel + 1, e =>
    let high := powMod%dGo t m fuel (e / %d)
    let low := lookupPow%d t (e %% %d)
    pow%dMod high m * low %% m

private def powMod%d (a m fuel e : Nat) : Nat :=
  powMod%dGo (mkPowTable%d a m) m fuel e

`, w, w, w, radix, w, radix, radix, w, w, w)

	fmt.Fprintf(out, `private theorem powMod%d_eq (a m : Nat) :
    forall fuel e, e < %d ^ fuel -> powMod%d a m fuel e = a ^ e %% m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have h : e = 0 := by
      simp only [Nat.pow_zero] at he
      omega
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    have hq : e / %d < %d ^ fuel := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < %d)).2
      rw [Nat.pow_succ] at he
      exact he
    have hr : e %% %d < %d := Nat.mod_lt _ (by decide)
    have hhigh := ih (e / %d) hq
    unfold powMod%d at hhigh
    unfold powMod%d
    rw [powMod%dGo, hhigh, lookupPow%d_eq a m _ hr, pow%dMod_eq]
    rw [<- Nat.mul_mod, <- Nat.pow_add]
    have hsplit : e / %d * %d + e %% %d = e := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod e %d
    rw [hsplit]

`, w, radix, w, radix, radix, radix, radix, radix, radix, w, w, w, w, radix, radix, radix, radix, radix)
}

func emitPockChainLean(spec *Spec, res Result) string {
	if spec == nil || spec.PockChain == nil || !res.OK || !isValidIdent(spec.TheoremName) {
		return ""
	}
	chain := spec.PockChain
	checked := verifyPockChain(chain, Result{})
	if !checked.OK {
		return ""
	}
	if chain.Compact {
		return emitPockChainCompactLean(spec, res)
	}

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
    by_cases he : p = k
    . subst p
      simpa only [hbit, ite_true] using h.1
    . exact ih p h.2 (by omega) hbit

private def powNat (b : Nat) : Nat -> Nat
  | 0 => 1
  | e + 1 => powNat b e * b

private theorem powNat_eq (b : Nat) : forall e, powNat b e = b ^ e := by
  intro e
  induction e with
  | zero => rfl
  | succ k ih => rw [powNat, ih, Nat.pow_succ]

private def factorAbsent (q : Nat) : List (Prod Nat Nat) -> Bool
  | [] => true
  | (p, _) :: rest => (q != p) && factorAbsent q rest

private def consumeFactor (bitmap bound q : Nat)
    (stack : List (Prod Nat Nat)) : Option (List (Prod Nat Nat)) :=
  if q < bound then
    if isSmallPrimeBit bitmap bound q then some stack else none
  else
    match stack with
    | [] => none
    | (topP, rem) :: rest =>
      if topP == q && decide (1 <= rem) then
        some (if rem == 1 then rest else (topP, rem - 1) :: rest)
      else
        none

private theorem consumeFactor_sound (bitmap bound q : Nat)
    (hbound : bound <= 1024)
    (hbmp : checkBitmapSound bitmap bound = true)
    (stack next : List (Prod Nat Nat))
    (hstack : forall p rem, List.Mem (p, rem) stack -> PocklingtonCertified p)
    (hcons : consumeFactor bitmap bound q stack = some next) :
    PocklingtonCertified q /\ (forall p rem, List.Mem (p, rem) next -> PocklingtonCertified p) := by
  unfold consumeFactor at hcons
  by_cases hlt : q < bound
  . simp only [hlt, ite_true] at hcons
    cases hbit : isSmallPrimeBit bitmap bound q
    . simp only [hbit] at hcons
      contradiction
    . simp only [hbit] at hcons
      injection hcons with hnext
      subst next
      rw [isSmallPrimeBit, Bool.and_eq_true] at hbit
      have htrial : isPrimeTrial q = true := checkBitmapSound_spec bitmap bound q hbmp hlt hbit.2
      exact And.intro (PocklingtonCertified.small q (isPrimeTrial_sound q (by omega) htrial)) hstack
  . simp only [hlt, ite_false] at hcons
    cases stack with
    | nil => contradiction
    | cons hd rest =>
      cases hd with
      | mk topP rem =>
        dsimp only at hcons
        cases hcond : (topP == q && decide (1 <= rem))
        . simp only [hcond] at hcons
          contradiction
        . simp only [hcond, ite_true] at hcons
          injection hcons with hnext
          subst next
          rw [Bool.and_eq_true] at hcond
          have htop_eq : topP = q := beq_iff_eq.mp hcond.1
          have hcert_q : PocklingtonCertified q := by
            rw [<- htop_eq]
            exact hstack topP rem (List.Mem.head rest)
          apply And.intro hcert_q
          intro p r hmem
          by_cases hrem : (rem == 1) = true
          . simp only [hrem, ite_true] at hmem
            exact hstack p r (List.Mem.tail (topP, rem) hmem)
          . simp only [hrem] at hmem
            cases hmem with
            | head => exact hstack topP rem (List.Mem.head rest)
            | tail _ htail => exact hstack p r (List.Mem.tail (topP, rem) htail)

private def checkFactorsStack (bitmap bound : Nat)
    (factors : List (Prod Nat Nat)) (stack : List (Prod Nat Nat)) :
    Option (Prod Nat (List (Prod Nat Nat))) :=
  match factors with
  | [] => some (1, stack)
  | (q, e) :: rest =>
    if decide (2 <= q) && decide (1 <= e) && factorAbsent q rest then
      match consumeFactor bitmap bound q stack with
      | none => none
      | some next =>
        match checkFactorsStack bitmap bound rest next with
        | none => none
        | some (f, finalStack) => some (powNat q e * f, finalStack)
    else
      none

private theorem checkFactorsStack_sound (bitmap bound : Nat)
    (hbound : bound <= 1024)
    (hbmp : checkBitmapSound bitmap bound = true) :
    forall factors stack f finalStack,
      (forall p rem, List.Mem (p, rem) stack -> PocklingtonCertified p) ->
      checkFactorsStack bitmap bound factors stack = some (f, finalStack) ->
      f = FactorProd factors /\
      (forall q e, List.Mem (q, e) factors -> PocklingtonCertified q /\ 1 <= e) /\
      (forall p rem, List.Mem (p, rem) finalStack -> PocklingtonCertified p) := by
  intro factors
  induction factors with
  | nil =>
    intro stack f finalStack hstack hchk
    simp only [checkFactorsStack] at hchk
    injection hchk with hpair
    injection hpair with hf hs
    subst f; subst finalStack
    exact And.intro rfl (And.intro (fun _ _ hm => nomatch hm) hstack)
  | cons hd rest ih =>
    cases hd with
    | mk q e =>
      intro stack f finalStack hstack hchk
      simp only [checkFactorsStack] at hchk
      cases hcond : (decide (2 <= q) && decide (1 <= e) && factorAbsent q rest)
      . simp only [hcond] at hchk
        contradiction
      . simp only [hcond, ite_true] at hchk
        rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
        have he1 : 1 <= e := of_decide_eq_true hcond.1.2
        cases hcons : consumeFactor bitmap bound q stack with
        | none =>
          simp only [hcons] at hchk
          contradiction
        | some next =>
          simp only [hcons] at hchk
          have hcons_ok := consumeFactor_sound bitmap bound q hbound hbmp stack next hstack hcons
          cases hrec : checkFactorsStack bitmap bound rest next with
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
              apply And.intro
              . rw [FactorProd, powNat_eq, hrec_ok.1]
              . apply And.intro
                . intro q' e' hmem
                  cases hmem with
                  | head => exact And.intro hcons_ok.1 he1
                  | tail _ htail => exact hrec_ok.2.1 q' e' htail
                . exact hrec_ok.2.2

private theorem shift_one_eq_pow (w fuel : Nat) :
    (1 <<< (w * fuel)) = (2 ^ w) ^ fuel := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

`)

	fmt.Fprintf(&out, `private def checkGcds (a n fuel : Nat) : List (Prod Nat Nat) -> Bool
  | [] => true
  | (q, _) :: rest =>
    let r := powMod%d a n fuel ((n - 1) / q)
    decide (0 < r) && (Nat.gcd (r - 1) n == 1) &&
      checkGcds a n fuel rest

private theorem checkGcds_sound (a n fuel : Nat)
    (hlt : n - 1 < %d ^ fuel) :
    forall factors, checkGcds a n fuel factors = true ->
      forall q e, List.Mem (q, e) factors ->
        0 < a ^ ((n - 1) / q) %% n /\
        Nat.gcd (a ^ ((n - 1) / q) %% n - 1) n = 1 := by
  intro factors
  induction factors with
  | nil => intro _ _ _ hm; exact nomatch hm
  | cons hd rest ih =>
    cases hd with
    | mk q e =>
      intro h q' e' hmem
      rw [checkGcds, Bool.and_eq_true, Bool.and_eq_true] at h
      cases hmem with
      | head =>
        have hdiv_le : (n - 1) / q <= n - 1 := Nat.div_le_self (n - 1) q
        have hpow : powMod%d a n fuel ((n - 1) / q) = a ^ ((n - 1) / q) %% n :=
          powMod%d_eq a n fuel ((n - 1) / q) (Nat.lt_of_le_of_lt hdiv_le hlt)
        rw [hpow] at h
        exact And.intro (of_decide_eq_true h.1.1) (beq_iff_eq.mp h.1.2)
      | tail _ htail => exact ih h.2 q' e' htail

private def checkPockChain (bitmap bound fuel : Nat)
    (certs : List (Prod Nat (Prod Nat (Prod Nat (List (Prod Nat Nat))))))
    (stack : List (Prod Nat Nat)) : Bool :=
  match certs with
  | [] => stack.isEmpty
  | (n, (a, (uses, factors))) :: rest =>
    decide (2 <= n) && decide (2 <= a) && decide (a < n) &&
    decide (n - 1 < (1 <<< (%d * fuel))) &&
    match checkFactorsStack bitmap bound factors stack with
    | none => false
    | some (f, stack') =>
      decide (0 < f) && ((n - 1) %% f == 0) && decide (n < f * f) &&
      (powMod%d a n fuel (n - 1) == 1) &&
      checkGcds a n fuel factors &&
      let nextStack := if uses == 0 then stack' else (n, uses) :: stack'
      checkPockChain bitmap bound fuel rest nextStack

private theorem checkPockChain_sound (bitmap bound fuel : Nat)
    (hbound : bound <= 1024)
    (hbmp : checkBitmapSound bitmap bound = true) :
    forall certs stack,
      (forall p rem, List.Mem (p, rem) stack -> PocklingtonCertified p) ->
      checkPockChain bitmap bound fuel certs stack = true ->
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
          simp only [checkPockChain] at hchk
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
          have hn2 : 2 <= n := of_decide_eq_true hchk.1.1.1.1
          have ha2 : 2 <= a := of_decide_eq_true hchk.1.1.1.2
          have han : a < n := of_decide_eq_true hchk.1.1.2
          have hlt_shift : n - 1 < (1 <<< (%d * fuel)) := of_decide_eq_true hchk.1.2
          have hlt_pow : n - 1 < %d ^ fuel := by
            have hs : (1 <<< (%d * fuel)) = %d ^ fuel := shift_one_eq_pow %d fuel
            omega
          have htail := hchk.2
          cases hfs : checkFactorsStack bitmap bound factors stack with
          | none =>
            simp only [hfs] at htail
            contradiction
          | some rf =>
            cases rf with
            | mk f stack' =>
              simp only [hfs] at htail
              rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at htail
              have hfs_ok := checkFactorsStack_sound bitmap bound hbound hbmp factors stack f stack' hstack hfs
              have hf_eq : f = FactorProd factors := hfs_ok.1
              have hf_pos : 0 < FactorProd factors := by rw [<- hf_eq]; exact of_decide_eq_true htail.1.1.1.1.1
              have hf_dvd : (n - 1) %% FactorProd factors = 0 := by rw [<- hf_eq]; exact beq_iff_eq.mp htail.1.1.1.1.2
              have hf_sq : n < FactorProd factors * FactorProd factors := by rw [<- hf_eq]; exact of_decide_eq_true htail.1.1.1.2
              have hfermat : a ^ (n - 1) %% n = 1 := by
                have hp := powMod%d_eq a n fuel (n - 1) hlt_pow
                rw [<- hp]
                exact beq_iff_eq.mp htail.1.1.2
              have hgcds := checkGcds_sound a n fuel hlt_pow factors htail.1.2
              have hcert_n : PocklingtonCertified n :=
                PocklingtonCertified.step n a factors hn2 ha2 han hf_pos hf_dvd hf_sq hfermat
                  (fun q e hm => (hfs_ok.2.1 q e hm).1)
                  (fun q e hm => And.intro (hfs_ok.2.1 q e hm).2 (hgcds q e hm))
              have hnext_stack : forall p rem, List.Mem (p, rem) (if uses == 0 then stack' else (n, uses) :: stack') -> PocklingtonCertified p := by
                intro p rem hm
                by_cases hu : (uses == 0) = true
                . simp only [hu, ite_true] at hm
                  exact hfs_ok.2.2 p rem hm
                . simp only [hu] at hm
                  cases hm with
                  | head => exact hcert_n
                  | tail _ htm => exact hfs_ok.2.2 p rem htm
              cases hmem with
              | head => exact hcert_n
              | tail _ hrem => exact ih _ hnext_stack htail.2 entry hrem

`, w, 1<<w, w, w, w, w, w, 1<<w, w, 1<<w, w, w)

	fmt.Fprintf(&out, "private def smallPrimeBitmap : Nat := 0x%s\n\n", bitmap.Text(16))
	out.WriteString("def certChain : List (Prod Nat (Prod Nat (Prod Nat (List (Prod Nat Nat))))) := [\n")
	for i, cert := range chain.Certs {
		fmt.Fprintf(&out, "  (%s, (%s, (%d, [", cert.N.String(), cert.Base.String(), cert.StackUses)
		for j, factor := range cert.Factors {
			if j != 0 {
				out.WriteString(", ")
			}
			fmt.Fprintf(&out, "(%s, %d)", factor.Q.String(), factor.Exp)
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
  checkPockChain_sound smallPrimeBitmap %d %d (by decide) (by decide +kernel)
    certChain [] (fun _ _ h => nomatch h) (by decide +kernel)

end PrimeBoundCert
`, spec.TheoremName, chain.BitmapBound, fuel)

	return out.String()
}
