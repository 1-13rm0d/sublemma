module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section

namespace Sublemma.NumberTheory

/-- A prime power dividing the product of consecutive naturals divides one of them. -/
lemma pow_dvd_split {p e n : ℕ} (hp : p.Prime) (h : p ^ e ∣ n * (n + 1)) :
    p ^ e ∣ n ∨ p ^ e ∣ n + 1 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hcop : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  exact (hcop.isPrimePow_dvd_mul ((isPrimePow_nat_iff _).mpr ⟨p, e, hp, he, rfl⟩)).mp h

/-- Transfer a natural upper bound on an extended natural to a strict real bound in `EReal`. -/
lemma ereal_lt_of_le_nat {F : ℕ∞} {N : ℕ} {Z : ℝ} (hF : F ≤ (N : ℕ∞))
    (hN : (N : ℝ) < Z) : (F : EReal) < Z.toEReal := by
  apply lt_of_le_of_lt (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENat.toENNReal_mono hF))
  exact EReal.coe_lt_coe_iff.mpr hN

end Sublemma.NumberTheory
