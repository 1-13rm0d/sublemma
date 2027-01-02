module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Sublemma.Analysis.PoissonKernel

/-- The Poisson kernel on the complex unit disk, `Re ((1 + ζ) / (1 - ζ))`. -/
noncomputable def poissonKernel (ζ : ℂ) : ℝ :=
  ((1 + ζ) / (1 - ζ)).re

/-- Closed-form ratio identity `poissonKernel ζ = (1 - ‖ζ‖²) / ‖1 - ζ‖²`. -/
theorem poissonKernel_eq_div (ζ : ℂ) :
    poissonKernel ζ = (1 - ‖ζ‖ ^ 2) / Complex.normSq (1 - ζ) := by
  rw [poissonKernel, Complex.div_re, ← add_div, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  congr 1
  simp
  ring

/-- The Poisson kernel is nonnegative on the closed unit disk `‖ζ‖ ≤ 1`. -/
theorem poissonKernel_nonneg {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : 0 ≤ poissonKernel ζ := by
  rw [poissonKernel_eq_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  nlinarith [norm_nonneg ζ]

/-- The Poisson kernel vanishes on the unit circle `‖ζ‖ = 1`. -/
theorem poissonKernel_circle_eq_zero {ζ : ℂ} (h : ‖ζ‖ = 1) : poissonKernel ζ = 0 := by
  rw [poissonKernel_eq_div, h]
  simp

/-- Sharp Harnack upper bound on the open unit disk: `P(ζ) ≤ (1 + ‖ζ‖) / (1 - ‖ζ‖)`. -/
theorem poissonKernel_le_harnack {ζ : ℂ} (h : ‖ζ‖ < 1) :
    poissonKernel ζ ≤ (1 + ‖ζ‖) / (1 - ‖ζ‖) := by
  have h1 : 1 - ‖ζ‖ ≤ ‖1 - ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ζ
    simpa using this
  have h2 : ‖1 + ζ‖ ≤ 1 + ‖ζ‖ := by
    have := norm_add_le (1 : ℂ) ζ
    simpa using this
  calc poissonKernel ζ ≤ ‖(1 + ζ) / (1 - ζ)‖ := Complex.re_le_norm _
    _ = ‖1 + ζ‖ / ‖1 - ζ‖ := norm_div _ _
    _ ≤ (1 + ‖ζ‖) / (1 - ‖ζ‖) :=
      div_le_div₀ (by linarith [norm_nonneg ζ]) h2 (by linarith) h1

/-- Coarse upper bound `P(ζ) ≤ 2 / (1 - ‖ζ‖)` on the open unit disk. -/
theorem poissonKernel_le_two_div {ζ : ℂ} (h : ‖ζ‖ < 1) :
    poissonKernel ζ ≤ 2 / (1 - ‖ζ‖) := by
  calc poissonKernel ζ ≤ (1 + ‖ζ‖) / (1 - ‖ζ‖) := poissonKernel_le_harnack h
    _ ≤ 2 / (1 - ‖ζ‖) := div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Sharp Harnack lower bound on the open unit disk: `(1 - ‖ζ‖) / (1 + ‖ζ‖) ≤ P(ζ)`. -/
theorem poissonKernel_ge_harnack {ζ : ℂ} (h : ‖ζ‖ < 1) :
    (1 - ‖ζ‖) / (1 + ‖ζ‖) ≤ poissonKernel ζ := by
  rw [poissonKernel_eq_div, ← Complex.sq_norm]
  have hpos1 : 0 < 1 - ‖ζ‖ := by linarith
  have hpos2 : 0 < 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have hlow : 1 - ‖ζ‖ ≤ ‖1 - ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ζ
    simpa using this
  have hsqpos : 0 < ‖1 - ζ‖ ^ 2 := by nlinarith
  have hup : ‖1 - ζ‖ ≤ 1 + ‖ζ‖ := by
    have := norm_sub_le (1 : ℂ) ζ
    simpa using this
  have hsqle : ‖1 - ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ 2 := by nlinarith [norm_nonneg (1 - ζ)]
  calc (1 - ‖ζ‖) / (1 + ‖ζ‖)
      = (1 - ‖ζ‖ ^ 2) / (1 + ‖ζ‖) ^ 2 := by
        field_simp [hpos2.ne']
        ring
    _ ≤ (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 :=
      div_le_div_of_nonneg_left (by nlinarith [norm_nonneg ζ]) hsqpos hsqle

end Sublemma.Analysis.PoissonKernel
