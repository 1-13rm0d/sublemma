module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Sublemma.Analysis.LogBounds

open Real

/-- Bound the log ratio on `[0, 1)` by four odd powers and a rational tail. -/
lemma log_ratio_le_atanh_ub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - u ^ 2))) := by
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) -
      Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (4 * t ^ 10 / (9 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1s : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hd_log : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hd_num : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hd_den : HasDerivAt (fun s => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have hd_div : HasDerivAt (fun s => (1 + s) / (1 - s))
          ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
        hd_num.div hd_den h1m.ne'
      refine (hd_div.log (div_pos h1p h1m).ne').congr_deriv ?_
      field_simp
      ring
    have hd_poly : HasDerivAt
        (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / (9 * (1 - s ^ 2))))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 +
          (9 * t ^ 8 * (9 * (1 - t ^ 2)) - t ^ 9 * (-18 * t)) / (9 * (1 - t ^ 2)) ^ 2)) t := by
      have hd9 : HasDerivAt (fun s => s ^ 9 / (9 * (1 - s ^ 2)))
          ((9 * t ^ 8 * (9 * (1 - t ^ 2)) - t ^ 9 * (-18 * t)) / (9 * (1 - t ^ 2)) ^ 2) t := by
        have hden : HasDerivAt (fun s => 9 * (1 - s ^ 2)) (-18 * t) t := by
          refine (((hasDerivAt_pow 2 t).const_sub 1).const_mul 9).congr_deriv ?_
          push_cast; ring
        refine ((hasDerivAt_pow 9 t).div hden (by positivity)).congr_deriv ?_
        push_cast; ring
      have hsum : HasDerivAt (fun s => s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7)
          (1 + t ^ 2 + t ^ 4 + t ^ 6) t := by
        have h3 : HasDerivAt (fun s => s ^ 3 / 3) (t ^ 2) t := by
          refine ((hasDerivAt_pow 3 t).div_const 3).congr_deriv ?_; push_cast; ring
        have h5 : HasDerivAt (fun s => s ^ 5 / 5) (t ^ 4) t := by
          refine ((hasDerivAt_pow 5 t).div_const 5).congr_deriv ?_; push_cast; ring
        have h7 : HasDerivAt (fun s => s ^ 7 / 7) (t ^ 6) t := by
          refine ((hasDerivAt_pow 7 t).div_const 7).congr_deriv ?_; push_cast; ring
        exact (((hasDerivAt_id t).add h3).add h5).add h7
      exact (hsum.add hd9).const_mul 2
    refine (hd_poly.sub hd_log).congr_deriv ?_
    have hne : 1 - t ^ 2 ≠ 0 := h1s.ne'
    field_simp [hne]
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hderiv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have h1s : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv]
      positivity
  have hge := hmono (Set.mem_Ico.mpr ⟨le_rfl, zero_lt_one⟩) (Set.mem_Ico.mpr ⟨hu0, hu1⟩) hu0
  dsimp only [g] at hge hg0
  linarith

/-- Numerator of the rational upper bound for `atanh (a / b)` when `a < b`. -/
def logUBNum (a b : Nat) : Nat :=
  let d := b * b - a * a
  let b2 := b * b
  let b4 := b2 * b2
  let b6 := b4 * b2
  let a2 := a * a
  let a3 := a2 * a
  let a5 := a3 * a2
  let a7 := a5 * a2
  let a9 := a7 * a2
  315 * a * b6 * d + 105 * a3 * b4 * d + 63 * a5 * b2 * d + 45 * a7 * d + 35 * a9

/-- Denominator of the rational upper bound for `atanh (a / b)` when `a < b`. -/
def logUBDen (a b : Nat) : Nat :=
  let b2 := b * b
  let b7 := b2 * b2 * b2 * b
  315 * b7 * (b2 - a * a)

/-- Check the dyadic range of `m` and certify `S * log m ≤ c` by integer arithmetic. -/
def checkLogUB (m e S c : Nat) : Bool :=
  let p := 1 <<< e
  if p ≤ m && m < 2 * p then
    let a := m - p
    let b := m + p
    let num := logUBNum a b
    let den := logUBDen a b
    decide (S * (20000000000 * num + e * 6931471808 * den) ≤ c * 10000000000 * den)
  else
    false

/-- A successful certificate bounds the scaled natural logarithm of `m`. -/
lemma log_nat_le_scaled {m e S c : Nat} (hS : 0 < S) (hchk : checkLogUB m e S c = true) :
    (S : ℝ) * Real.log (m : ℝ) ≤ (c : ℝ) := by
  unfold checkLogUB at hchk
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at hchk
  by_cases hrange : (2 ^ e ≤ m && m < 2 * 2 ^ e) = true
  · rw [ite_eq_left hrange] at hchk
    have ⟨hge, hlt⟩ := Bool.and_eq_true _ _ |>.mp hrange
    have hge' : 2 ^ e ≤ m := of_decide_eq_true hge
    have hineq : S * (20000000000 * logUBNum (m - 2 ^ e) (m + 2 ^ e) +
        e * 6931471808 * logUBDen (m - 2 ^ e) (m + 2 ^ e)) ≤
        c * 10000000000 * logUBDen (m - 2 ^ e) (m + 2 ^ e) := of_decide_eq_true hchk
    set a := m - 2 ^ e
    set b := m + 2 ^ e
    have hp_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have : 0 < 2 ^ e := Nat.two_pow_pos e
      exact_mod_cast (by omega : 0 < b)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 0 < 2 ^ e := Nat.two_pow_pos e
      exact_mod_cast (by omega : 0 < m)
    have ha_lt_b : a < b := by
      have : 0 < 2 ^ e := Nat.two_pow_pos e
      omega
    have ha_cast : (a : ℝ) = (m : ℝ) - (2 : ℝ) ^ e := by
      have := Nat.cast_sub (R := ℝ) hge'
      simpa [a] using this
    have hb_cast : (b : ℝ) = (m : ℝ) + (2 : ℝ) ^ e := by
      simp [b, Nat.cast_add]
    have hd_pos : 0 < b * b - a * a := by
      have : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt ha_lt_b ha_lt_b
      omega
    have hden_pos_nat : 0 < logUBDen a b := by
      unfold logUBDen
      have : 0 < b := by omega
      positivity
    have hden_pos : (0 : ℝ) < (logUBDen a b : ℝ) := by exact_mod_cast hden_pos_nat
    set u : ℝ := (a : ℝ) / (b : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by
      rw [div_lt_one hb_pos]
      exact_mod_cast ha_lt_b
    have h1s_pos : 0 < 1 - u ^ 2 := by nlinarith
    have hratio : (1 + u) / (1 - u) = (m : ℝ) / (2 : ℝ) ^ e := by
      have h1 : 1 + u = (2 * (m : ℝ)) / (b : ℝ) := by
        simp only [u]; field_simp [hb_pos.ne']; linarith [ha_cast, hb_cast]
      have h2 : 1 - u = (2 * (2 : ℝ) ^ e) / (b : ℝ) := by
        simp only [u]; field_simp [hb_pos.ne']; linarith [ha_cast, hb_cast]
      rw [h1, h2]
      field_simp [hb_pos.ne', hp_pos.ne']
    have hlog_split : Real.log (m : ℝ) = Real.log ((1 + u) / (1 - u)) + (e : ℝ) * Real.log 2 := by
      rw [hratio, Real.log_div hm_pos.ne' hp_pos.ne', Real.log_pow]
      ring
    have hnum_eq : u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - u ^ 2)) =
        (logUBNum a b : ℝ) / (logUBDen a b : ℝ) := by
      have hd_cast : ((b * b - a * a : Nat) : ℝ) = (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
        have hle : a * a ≤ b * b := Nat.le_of_lt (Nat.mul_lt_mul_of_lt_of_lt ha_lt_b ha_lt_b)
        rw [Nat.cast_sub hle]; push_cast; ring
      have hd_ne : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≠ 0 := by
        have : (a : ℝ) < (b : ℝ) := by exact_mod_cast ha_lt_b
        nlinarith
      have h1u : 1 - u ^ 2 = ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / (b : ℝ) ^ 2 := by
        simp only [u]; field_simp [hb_pos.ne']
      have hcast_num : (logUBNum a b : ℝ) =
          315 * (a : ℝ) * (b : ℝ) ^ 6 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
          105 * (a : ℝ) ^ 3 * (b : ℝ) ^ 4 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
          63 * (a : ℝ) ^ 5 * (b : ℝ) ^ 2 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
          45 * (a : ℝ) ^ 7 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) +
          35 * (a : ℝ) ^ 9 := by
        simp only [logUBNum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hd_cast]
        ring
      have hcast_den : (logUBDen a b : ℝ) =
          315 * (b : ℝ) ^ 7 * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
        simp only [logUBDen, Nat.cast_mul, Nat.cast_ofNat, hd_cast]
        ring
      rw [h1u, hcast_num, hcast_den]
      simp only [u]
      field_simp [hb_pos.ne', hd_ne]
      ring
    have hatanh : Real.log ((1 + u) / (1 - u)) ≤ 2 * ((logUBNum a b : ℝ) / (logUBDen a b : ℝ)) := by
      have := log_ratio_le_atanh_ub hu0 hu1
      linarith
    have hlog2 : Real.log 2 ≤ (6931471808 : ℝ) / 10000000000 := by
      have := Real.log_two_lt_d9
      linarith
    have hineq_r : (S : ℝ) * (20000000000 * (logUBNum a b : ℝ) +
        (e : ℝ) * 6931471808 * (logUBDen a b : ℝ)) ≤
        (c : ℝ) * 10000000000 * (logUBDen a b : ℝ) := by
      exact_mod_cast hineq
    have hcomb : (S : ℝ) * Real.log (m : ℝ) ≤
        (S : ℝ) * (2 * ((logUBNum a b : ℝ) / (logUBDen a b : ℝ)) +
          (e : ℝ) * ((6931471808 : ℝ) / 10000000000)) := by
      rw [hlog_split]
      have hS_nn : (0 : ℝ) ≤ (S : ℝ) := by positivity
      have he_nn : (0 : ℝ) ≤ (e : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (add_le_add hatanh (mul_le_mul_of_nonneg_left hlog2 he_nn)) hS_nn
    refine hcomb.trans ?_
    have hd_pos_mul : (0 : ℝ) < 10000000000 * (logUBDen a b : ℝ) := by positivity
    rw [← mul_le_mul_iff_right₀ hd_pos_mul]
    calc
      10000000000 * (logUBDen a b : ℝ) *
          ((S : ℝ) * (2 * ((logUBNum a b : ℝ) / (logUBDen a b : ℝ)) +
            (e : ℝ) * ((6931471808 : ℝ) / 10000000000)))
          = (S : ℝ) * (20000000000 * (logUBNum a b : ℝ) +
              (e : ℝ) * 6931471808 * (logUBDen a b : ℝ)) := by
              field_simp [hden_pos.ne']; ring
      _ ≤ (c : ℝ) * 10000000000 * (logUBDen a b : ℝ) := hineq_r
      _ = 10000000000 * (logUBDen a b : ℝ) * (c : ℝ) := by ring
  · rw [ite_eq_right hrange] at hchk
    exact absurd hchk Bool.false_ne_true

end Sublemma.Analysis.LogBounds
