module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace Sublemma.Algebra.QuadraticSOS

/-- Each nonnegative weight can be absorbed into its square over the reals. -/
theorem mvPoly_quad_nonneg_of_ldlt {n : ℕ} {ι : Type*} (s : Finset ι)
    (d : ι → ℝ) (ℓ : ι → MvPolynomial (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ)
    (hd : ∀ j ∈ s, 0 ≤ d j)
    (hp : p = ∑ j ∈ s, C (d j) * (ℓ j)^2) :
    (∀ x, 0 ≤ eval x p) ∧ IsSumSq p := by
  subst p
  constructor
  · intro x
    simp only [map_sum, eval_mul, eval_pow, eval_C]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (hd j hj) (sq_nonneg _)
  · apply IsSumSq.sum
    intro j hj
    have h : C (d j) * ℓ j ^ 2 = (C (Real.sqrt (d j)) * ℓ j)^2 := by
      rw [mul_pow, ← map_pow, Real.sq_sqrt (hd j hj)]
    rw [h, pow_two]
    exact IsSumSq.mul_self _

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (Q : ι → ι → R) (x y : ι → R)
theorem symmetric_bilinear_expand (hQ : ∀ i j, Q i j = Q j i) :
  (∑ i, ∑ j, Q i j * (x i + y i) * (x j + y j)) =
    (∑ i, ∑ j, Q i j * x i * x j) +
    2 * (∑ i, ∑ j, Q i j * x i * y j) +
    (∑ i, ∑ j, Q i j * y i * y j) := by
  have hs : (∑ i, ∑ j, Q i j * y i * x j) =
      (∑ i, ∑ j, Q i j * x i * y j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hQ j i]
    ring
  simp_rw [show ∀ i j, Q i j * (x i + y i) * (x j + y j) =
    Q i j * x i * x j + Q i j * x i * y j + Q i j * y i * x j + Q i j * y i * y j by
      intros; ring, Finset.sum_add_distrib]
  rw [hs]
  ring

theorem bilinear_contract (Q : ι → ι → R) (x y : ι → R) :
    (∑ i, ∑ j, Q i j * x i * y j) =
      ∑ i, x i * (∑ j, Q i j * y j) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

variable {m : ℕ} (k : Fin (m + 1)) (Q₀ : Fin m → Fin m → ℝ)
  (α β a b : Fin m → ℝ) (f : Polynomial ℝ)

/-- Quadratic contribution of the shift to the distinguished coordinate. -/
noncomputable def r : Polynomial ℝ :=
  Polynomial.C (∑ i, ∑ j, Q₀ i j * α i * α j) * Polynomial.X ^ 2 +
  2 * (Polynomial.C (∑ i, ∑ j, Q₀ i j * α i * β j) * Polynomial.X) +
  Polynomial.C (∑ i, ∑ j, Q₀ i j * β i * β j)

/-- Univariate remainder after completing the square. -/
noncomputable def u_tilde : Polynomial ℝ := f - r Q₀ α β

/-- Shifted coordinates, omitting the distinguished variable at index `k`. -/
noncomputable def z (i : Fin m) : MvPolynomial (Fin (m + 1)) ℝ :=
  X (k.succAbove i) + (C (α i) * X k + C (β i))

/-- Univariate term plus mixed terms and a symmetric quadratic block. -/
noncomputable def p : MvPolynomial (Fin (m + 1)) ℝ :=
  Polynomial.aeval (X k) f +
  2 * ∑ i, (C (a i) * X k + C (b i)) * X (k.succAbove i) +
  ∑ i, ∑ j, C (Q₀ i j) * X (k.succAbove i) * X (k.succAbove j)

variable (hQ : ∀ i j, Q₀ i j = Q₀ j i)
  (ha : ∀ i, ∑ j, Q₀ i j * α j = a i)
  (hb : ∀ i, ∑ j, Q₀ i j * β j = b i)

include hQ ha hb in
/-- Completing the square requires only the two supplied solutions, even for singular matrices. -/
theorem mvPoly_schur_split_univariate_quad :
    p k Q₀ a b f = Polynomial.aeval (X k) (u_tilde Q₀ α β f) +
      ∑ i, ∑ j, C (Q₀ i j) * z k α β i * z k α β j := by
  let M := fun i j => (C (Q₀ i j) : MvPolynomial (Fin (m + 1)) ℝ)
  have hs : ∀ i j, M i j = M j i := fun i j => congrArg C (hQ i j)
  have ht (i : Fin m) :
      ∑ j, M i j * (C (α j) * X k + C (β j)) = C (a i) * X k + C (b i) := by
    rw [← ha i, ← hb i]
    simp only [M, map_sum, map_mul, Finset.sum_mul, mul_add, mul_assoc, Finset.sum_add_distrib]
  have hr : (∑ i, ∑ j, M i j * (C (α i) * X k + C (β i)) *
      (C (α j) * X k + C (β j))) = Polynomial.aeval (X k) (r Q₀ α β) := by
    rw [symmetric_bilinear_expand M (fun i => C (α i) * X k) (fun i => C (β i)) hs]
    simp only [r, M, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_eq, map_ofNat, map_sum, Finset.sum_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm, pow_two]
  unfold p z u_tilde
  rw [map_sub, symmetric_bilinear_expand M (fun i => X (k.succAbove i))
    (fun i => C (α i) * X k + C (β i)) hs, hr,
    bilinear_contract M (fun i => X (k.succAbove i)) (fun i => C (α i) * X k + C (β i))]
  simp_rw [ht, mul_comm (X (k.succAbove _))]
  unfold M
  ring

theorem map_sum_sq {S : Type*} [CommRing S] (g : R →+* S) {t : R}
    (ht : IsSumSq t) : IsSumSq (g t) := by
  induction ht with
  | zero => rw [map_zero]; exact .zero
  | sq_add a _ ih => rw [map_add, map_mul]; exact .sq_add _ ih

include hQ ha hb in
/-- Combine a univariate SOS proof with a weighted SOS certificate for the shifted block. -/
theorem mvPoly_schur_nonneg_of_ldlt {κ : Type*} (s : Finset κ)
    (d : κ → ℝ) (ℓ : κ → MvPolynomial (Fin (m + 1)) ℝ)
    (hu : IsSumSq (u_tilde Q₀ α β f)) (hd : ∀ j ∈ s, 0 ≤ d j)
    (hz : (∑ i, ∑ j, C (Q₀ i j) * z k α β i * z k α β j) =
      ∑ j ∈ s, C (d j) * (ℓ j)^2) :
    (∀ x, 0 ≤ eval x (p k Q₀ a b f)) ∧ IsSumSq (p k Q₀ a b f) := by
  have hp : IsSumSq (p k Q₀ a b f) := by
    rw [mvPoly_schur_split_univariate_quad k Q₀ α β a b f hQ ha hb]
    exact (map_sum_sq (Polynomial.aeval (X k : MvPolynomial (Fin (m + 1)) ℝ)).toRingHom hu).add
      (mvPoly_quad_nonneg_of_ldlt s d ℓ _ hd hz).2
  exact ⟨fun x => (map_sum_sq (eval x) hp).nonneg, hp⟩

end Sublemma.Algebra.QuadraticSOS
