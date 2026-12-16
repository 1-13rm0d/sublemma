module

public import Mathlib

/-!
# The determinant and inverse of the deformed Cartan matrix of type C₂

Source: https://arxiv.org/abs/2109.07985

The two indeterminates are the images of the polynomial variables in ℚ(q,t).
The inverse is expressed as a rational matrix, as in Example 1.3.
-/

@[expose] public section

namespace Sublemma.Arxiv210907985

/-- The field Q(q,t) of rational functions in two variables over the rationals. -/
abbrev K : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The indeterminate q. -/
noncomputable def q : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)

/-- The indeterminate t. -/
noncomputable def t : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)

/-- The q-integer [k]_q = (q^k - q^(-k)) / (q - q^(-1)), for an integer k. -/
noncomputable def qInt (k : ℤ) : K := (q ^ k - q ^ (-k)) / (q - q⁻¹)

/-- The deformed Cartan matrix C(q,t) attached to an integer matrix c and a symmetrizer d:
the diagonal entries are q^(d_i) t^(-1) + q^(-d_i) t and the off-diagonal entries are [c_ij]_q. -/
noncomputable def deformedCartan {n : ℕ} (c : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j then q ^ d i * t⁻¹ + q ^ (-d i) * t else qInt (c i j)

/-- The deformed Cartan matrix of type C2 = B2, with (d_1, d_2) = (1, 2). -/
noncomputable def cartanC2 : Matrix (Fin 2) (Fin 2) K :=
  deformedCartan !![2, -2; -1, 2] ![1, 2]

theorem main :
    cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] ∧
    cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 ∧
    cartanC2.det = q ^ (-3 : ℤ) * t ^ 2 * (1 + q ^ 6 * t ^ (-4 : ℤ)) ∧
    cartanC2⁻¹ = (q ^ 3 * t ^ (-2 : ℤ) / (1 + q ^ 6 * t ^ (-4 : ℤ))) •
      !![q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t, q + q⁻¹; 1, q * t⁻¹ + q⁻¹ * t] := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  have hq : q ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero]; exact h)
    exact MvPolynomial.X_ne_zero 0 h1
  have ht : t ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero]; exact h)
    exact MvPolynomial.X_ne_zero 1 h1
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero, map_sub, map_pow, map_one]; exact h)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (2 : ℚ))) h1
    norm_num at h2
  have h4 : t ^ 4 + q ^ 6 ≠ 0 := by
    intro h
    have h1 : (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 6 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by rw [map_zero, map_add, map_pow, map_pow]; exact h)
    have h2 := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h1
    norm_num at h2
  have hC : cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanC2, deformedCartan, qInt, zpow_neg] <;> field_simp <;> ring
  have hdet : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
    rw [hC, Matrix.det_fin_two_of]
    simp only [zpow_neg]
    field_simp
    ring
  refine ⟨hC, hdet, ?_, ?_⟩
  · rw [hdet]
    simp only [zpow_neg]
    field_simp
    ring
  · apply Matrix.inv_eq_right_inv
    rw [hC]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_neg] <;> field_simp <;> ring

end Sublemma.Arxiv210907985
