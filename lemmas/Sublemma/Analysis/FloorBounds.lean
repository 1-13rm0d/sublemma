module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Sublemma.Analysis.FloorBounds

/-- Tight linear sandwich relating `⌊x⌋` and `⌊x * (p / q)⌋` for every positive rational `p / q`
and every real `x`. -/
theorem floor_mul_rat_bounds {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    (p : ℤ) * ⌊x⌋ < (q : ℤ) * ⌊x * ((p : ℝ) / (q : ℝ))⌋ + (q : ℤ) ∧
    (q : ℤ) * ⌊x * ((p : ℝ) / (q : ℝ))⌋ < (p : ℤ) * ⌊x⌋ + (p : ℤ) := by
  have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmul : (q : ℝ) * (x * ((p : ℝ) / (q : ℝ))) = (p : ℝ) * x := by
    field_simp [hq'.ne']
  constructor
  · have h1 : (p : ℝ) * (⌊x⌋ : ℝ) ≤ (p : ℝ) * x :=
      mul_le_mul_of_nonneg_left (Int.floor_le x) hp'.le
    have h2 : (q : ℝ) * (x * ((p : ℝ) / (q : ℝ))) <
        (q : ℝ) * ((⌊x * ((p : ℝ) / (q : ℝ))⌋ : ℝ) + 1) :=
      mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) hq'
    exact_mod_cast
      (show (p : ℝ) * (⌊x⌋ : ℝ) < (q : ℝ) * (⌊x * ((p : ℝ) / (q : ℝ))⌋ : ℝ) + (q : ℝ) by linarith)
  · have h1 : (q : ℝ) * (⌊x * ((p : ℝ) / (q : ℝ))⌋ : ℝ) ≤ (q : ℝ) * (x * ((p : ℝ) / (q : ℝ))) :=
      mul_le_mul_of_nonneg_left (Int.floor_le _) hq'.le
    have h2 : (p : ℝ) * x < (p : ℝ) * ((⌊x⌋ : ℝ) + 1) :=
      mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) hp'
    exact_mod_cast
      (show (q : ℝ) * (⌊x * ((p : ℝ) / (q : ℝ))⌋ : ℝ) < (p : ℝ) * (⌊x⌋ : ℝ) + (p : ℝ) by linarith)

end Sublemma.Analysis.FloorBounds
