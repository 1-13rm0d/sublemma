module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Sublemma.Data.BitmaskSieve

/-- Geometric sum `∑_{k < q} 2^{k * p}`, setting bit `k * p` for `k < q`. -/
def geomSum (p : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => 1 + (geomSum p q <<< p)

/-- Algebraic identity `geomSum p q * (2^p - 1) = 2^(q * p) - 1`. -/
lemma geomSum_mul (p q : Nat) :
    geomSum p q * (2 ^ p - 1) = 2 ^ (q * p) - 1 := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    simp only [geomSum, Nat.shiftLeft_eq]
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (q * p) := Nat.one_le_two_pow
    calc
      (1 + geomSum p q * 2 ^ p) * (2 ^ p - 1)
          = (2 ^ p - 1) + geomSum p q * (2 ^ p - 1) * 2 ^ p := by ring
      _ = (2 ^ p - 1) + (2 ^ (q * p) - 1) * 2 ^ p := by rw [ih]
      _ = 2 ^ ((q + 1) * p) - 1 := by
          rw [Nat.add_mul, Nat.one_mul, pow_add, Nat.sub_mul, Nat.one_mul]
          have hle : 2 ^ p ≤ 2 ^ (q * p) * 2 ^ p := Nat.le_mul_of_pos_left _ h2
          omega

/-- Exact division form `((1 <<< (q * p)) - 1) / ((1 <<< p) - 1) = geomSum p q`. -/
lemma geomDiv_eq_geomSum {p q : Nat} (hp : 0 < p) :
    ((1 <<< (q * p)) - 1) / ((1 <<< p) - 1) = geomSum p q := by
  have hd_pos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, ← geomSum_mul p q]
  exact Nat.mul_div_cancel _ hd_pos

/-- Adding `1` to an even natural equals bitwise OR with `1`. -/
lemma one_add_even_eq_or (m : Nat) : 1 + 2 * m = 1 ||| (2 * m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero, Nat.add_mod]
  | succ i =>
    have h1 : (1 + 2 * m) / 2 = m := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, h1, h2]
    have h1z : (1 / 2 : Nat).testBit i = false := by simp
    rw [h1z, Bool.false_or]

/-- Every set bit index `j` of `geomSum p q` is a multiple of `p`. -/
lemma testBit_geomSum {p q j : Nat} (hp : 0 < p) (h : (geomSum p q).testBit j = true) :
    j % p = 0 := by
  induction q generalizing j with
  | zero => simp [geomSum] at h
  | succ q ih =>
    have hp' : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
    have hrew : geomSum p (q + 1) = 1 ||| (geomSum p q <<< p) := by
      rw [geomSum, Nat.shiftLeft_eq, hp', ← mul_assoc, mul_comm (geomSum p q) 2, mul_assoc]
      exact one_add_even_eq_or (geomSum p q * 2 ^ (p - 1))
    rw [hrew, Nat.testBit_or, Nat.testBit_shiftLeft] at h
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
    · have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ k => simp [Nat.testBit_succ] at h1
      simp [hj0]
    · have ⟨hge, ht⟩ := Bool.and_eq_true _ _ |>.mp h2
      have hge' : p ≤ j := of_decide_eq_true hge
      have hm := ih ht
      have heq : j = (j - p) + p := by omega
      rw [heq, Nat.add_mod, hm]
      simp

/-- Shifted periodic bitmask marking multiples of `p` at offset `r` over width `W`. -/
def geomMask (p r W : Nat) : Nat :=
  let q := (W + p - 1) / p
  (((1 <<< (q * p)) - 1) / ((1 <<< p) - 1)) <<< r

/-- Any set bit `i` of `geomMask p ((p - lo % p) % p) W` satisfies `p ∣ lo + i`. -/
lemma dvd_of_testBit_geomMask {p lo W i : Nat} (hp : 0 < p)
    (h : (geomMask p ((p - lo % p) % p) W).testBit i = true) :
    p ∣ (lo + i) := by
  unfold geomMask at h
  dsimp only at h
  set r := (p - lo % p) % p
  rw [geomDiv_eq_geomSum hp, Nat.testBit_shiftLeft] at h
  have ⟨hge, ht⟩ := Bool.and_eq_true _ _ |>.mp h
  have hge' : r ≤ i := of_decide_eq_true hge
  have hm := testBit_geomSum hp ht
  refine Nat.dvd_of_mod_eq_zero ?_
  have hr : (lo + r) % p = 0 := by
    have hlt : lo % p < p := Nat.mod_lt lo hp
    by_cases h0 : lo % p = 0
    · simp [r, h0]
    · have hsub : p - lo % p < p := by omega
      have hreq : r = p - lo % p := Nat.mod_eq_of_lt hsub
      rw [hreq, Nat.add_mod, Nat.mod_eq_of_lt hsub]
      rw [show lo % p + (p - lo % p) = p by omega, Nat.mod_self]
  have hi : lo + i = (lo + r) + (i - r) := by omega
  rw [hi, Nat.add_mod, hr, hm]
  simp

/-- Sieve soundness: any set bit `i` in `geomMask` for a prime `p < lo` proves `lo + i` is composite. -/
lemma not_prime_of_testBit_geomMask {p lo W i : Nat} (hp : Nat.Prime p)
    (hlo : p < lo) (h : (geomMask p ((p - lo % p) % p) W).testBit i = true) :
    ¬ Nat.Prime (lo + i) := by
  intro hprime
  have hdvd : p ∣ (lo + i) := dvd_of_testBit_geomMask hp.pos h
  have hne : p ≠ lo + i := by omega
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | heq
  · exact hp.ne_one h1
  · exact hne heq

end Sublemma.Data.BitmaskSieve
