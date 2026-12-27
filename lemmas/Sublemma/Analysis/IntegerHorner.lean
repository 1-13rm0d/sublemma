module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Sublemma.Analysis.IntegerHorner

/-- Floor division `⌊p / q⌋` on integers (for `q > 0`, agrees with `Int.ediv`). -/
def floorDiv (p q : Int) : Int :=
  p / q

/-- Ceiling division `⌈p / q⌉` on integers (for `q > 0`). -/
def ceilDiv (p q : Int) : Int :=
  -floorDiv (-p) q

/-- Exact integer lower bound `floorDiv p q * q ≤ p` for `q > 0`. -/
lemma floorDiv_mul_le (p q : Int) (hq : 0 < q) :
    floorDiv p q * q ≤ p := by
  unfold floorDiv
  have hne : q ≠ 0 := ne_of_gt hq
  have hmod : 0 ≤ p % q := Int.emod_nonneg p hne
  have hdiv : q * (p / q) + p % q = p := Int.mul_ediv_add_emod p q
  rw [Int.mul_comm] at hdiv
  linarith

/-- Exact integer upper bound `p ≤ ceilDiv p q * q` for `q > 0`. -/
lemma le_ceilDiv_mul (p q : Int) (hq : 0 < q) :
    p ≤ ceilDiv p q * q := by
  have h := floorDiv_mul_le (-p) q hq
  unfold ceilDiv
  linarith

/-- Real-valued soundness of integer floor division for `q > 0`. -/
lemma floorDiv_le_real (p q : Int) (hq : 0 < q) :
    (floorDiv p q : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hqr]
  exact_mod_cast floorDiv_mul_le p q hq

/-- Real-valued soundness of integer ceiling division for `q > 0`. -/
lemma real_le_ceilDiv (p q : Int) (hq : 0 < q) :
    (p : ℝ) / (q : ℝ) ≤ (ceilDiv p q : ℝ) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hqr]
  exact_mod_cast le_ceilDiv_mul p q hq

/-- Fixed-point scaled integer Horner lower evaluator (rounding down at each step). -/
def hornerLo (scale x seed : Int) : List Int → Int
  | [] => seed
  | b :: bs => b + floorDiv (x * hornerLo scale x seed bs) scale

/-- Fixed-point scaled integer Horner upper evaluator (rounding up at each step). -/
def hornerHi (scale x seed : Int) : List Int → Int
  | [] => seed
  | b :: bs => b + ceilDiv (x * hornerHi scale x seed bs) scale

/-- Real-valued Horner polynomial evaluation with base seed. -/
def realHorner (x seed : ℝ) : List ℝ → ℝ
  | [] => seed
  | b :: bs => b + x * realHorner x seed bs

/-- Single-step lower-bound soundness of `hornerLo`. -/
lemma hornerLo_step (scale x seed b : Int) (bs : List Int) (hs : 0 < scale) :
    (hornerLo scale x seed (b :: bs) : ℝ) / (scale : ℝ) ≤
      (b : ℝ) / (scale : ℝ) +
        ((x : ℝ) / (scale : ℝ)) * ((hornerLo scale x seed bs : ℝ) / (scale : ℝ)) := by
  have hsr : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  have h := floorDiv_le_real (x * hornerLo scale x seed bs) scale hs
  push_cast at h
  rw [hornerLo]
  push_cast
  rw [add_div]
  apply add_le_add_right
  calc
    (floorDiv (x * hornerLo scale x seed bs) scale : ℝ) / (scale : ℝ)
        ≤ ((x : ℝ) * (hornerLo scale x seed bs : ℝ) / (scale : ℝ)) / (scale : ℝ) :=
          div_le_div_of_nonneg_right h hsr.le
    _ = ((x : ℝ) / (scale : ℝ)) * ((hornerLo scale x seed bs : ℝ) / (scale : ℝ)) := by
          ring

/-- Soundness of scaled integer `hornerLo` against `realHorner` for `0 < scale` and `0 ≤ x`. -/
lemma hornerLo_sound (scale x seed : Int) (bs : List Int) (hs : 0 < scale) (hx : 0 ≤ x) :
    (hornerLo scale x seed bs : ℝ) / (scale : ℝ) ≤
      realHorner ((x : ℝ) / (scale : ℝ)) ((seed : ℝ) / (scale : ℝ))
        (bs.map (fun b : Int => (b : ℝ) / (scale : ℝ))) := by
  have hsr : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  induction bs with
  | nil =>
      simp [hornerLo, realHorner]
  | cons b bs ih =>
      change _ ≤ (b : ℝ) / (scale : ℝ) + ((x : ℝ) / (scale : ℝ)) *
        realHorner ((x : ℝ) / (scale : ℝ)) ((seed : ℝ) / (scale : ℝ))
          (bs.map (fun b : Int => (b : ℝ) / (scale : ℝ)))
      apply (hornerLo_step scale x seed b bs hs).trans
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left ih
      exact div_nonneg (by exact_mod_cast hx) hsr.le

/-- Single-step upper-bound soundness of `hornerHi`. -/
lemma hornerHi_step (scale x seed b : Int) (bs : List Int) (hs : 0 < scale) :
    (b : ℝ) / (scale : ℝ) +
        ((x : ℝ) / (scale : ℝ)) * ((hornerHi scale x seed bs : ℝ) / (scale : ℝ)) ≤
      (hornerHi scale x seed (b :: bs) : ℝ) / (scale : ℝ) := by
  have hsr : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  have h := real_le_ceilDiv (x * hornerHi scale x seed bs) scale hs
  push_cast at h
  rw [hornerHi]
  push_cast
  rw [add_div]
  apply add_le_add_right
  calc
    ((x : ℝ) / (scale : ℝ)) * ((hornerHi scale x seed bs : ℝ) / (scale : ℝ))
        = ((x : ℝ) * (hornerHi scale x seed bs : ℝ) / (scale : ℝ)) / (scale : ℝ) := by
          ring
    _ ≤ (ceilDiv (x * hornerHi scale x seed bs) scale : ℝ) / (scale : ℝ) :=
          div_le_div_of_nonneg_right h hsr.le

/-- Soundness of scaled integer `hornerHi` against `realHorner` for `0 < scale` and `0 ≤ x`. -/
lemma hornerHi_sound (scale x seed : Int) (bs : List Int) (hs : 0 < scale) (hx : 0 ≤ x) :
    realHorner ((x : ℝ) / (scale : ℝ)) ((seed : ℝ) / (scale : ℝ))
        (bs.map (fun b : Int => (b : ℝ) / (scale : ℝ))) ≤
      (hornerHi scale x seed bs : ℝ) / (scale : ℝ) := by
  have hsr : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  induction bs with
  | nil =>
      simp [hornerHi, realHorner]
  | cons b bs ih =>
      change (b : ℝ) / (scale : ℝ) + ((x : ℝ) / (scale : ℝ)) *
        realHorner ((x : ℝ) / (scale : ℝ)) ((seed : ℝ) / (scale : ℝ))
          (bs.map (fun b : Int => (b : ℝ) / (scale : ℝ))) ≤ _
      refine le_trans ?_ (hornerHi_step scale x seed b bs hs)
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left ih
      exact div_nonneg (by exact_mod_cast hx) hsr.le

/-- Uniformly spaced grid coordinate starting at `-scale` with step `mesh`. -/
def gridPoint (scale : Int) (mesh idx : Nat) : Int :=
  -scale + ((idx * mesh : Nat) : Int)

/-- Rounding `t` down to the nearest grid point below it never exceeds `t` when `-scale ≤ t`. -/
lemma gridPoint_floor_le (scale t : Int) (mesh : Nat) (ht : -scale ≤ t) :
    gridPoint scale mesh ((t + scale).toNat / mesh) ≤ t := by
  have h : ((t + scale).toNat / mesh) * mesh ≤ (t + scale).toNat :=
    Nat.div_mul_le_self (t + scale).toNat mesh
  have h' : ((((t + scale).toNat / mesh) * mesh : Nat) : Int) ≤ ((t + scale).toNat : Int) := by
    exact_mod_cast h
  unfold gridPoint
  omega

/-- Every grid point is at least `-scale`. -/
lemma gridPoint_lower (scale : Int) (mesh idx : Nat) :
    -scale ≤ gridPoint scale mesh idx := by
  unfold gridPoint
  omega

/-- Definitional bridge: if a fast `decide`-verifiable evaluator `hornerEval` agrees with
a reference enclosure `kernelEval` whenever a domain guard `guard` fails (`¬ guard`),
then the guarded test built from `hornerEval` is equal to the guarded test built from
`kernelEval`. This lets certificates verify with `decide +kernel` against `hornerEval`
and transfer soundness immediately to `kernelEval`. -/
lemma guarded_test_eq_of_eval_eq {α β : Type} {guard : Prop} [Decidable guard]
    {hornerEval kernelEval : α → β} {cont : β → Bool} {x : α}
    (heq : ¬ guard → hornerEval x = kernelEval x) :
    (if guard then true else cont (hornerEval x)) =
      (if guard then true else cont (kernelEval x)) := by
  by_cases hg : guard
  · simp [hg]
  · simp [hg, heq hg]

end Sublemma.Analysis.IntegerHorner
