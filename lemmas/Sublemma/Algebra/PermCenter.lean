module

public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace Sublemma.Algebra.PermCenter

/-- In the symmetric group `Equiv.Perm α` on any type `α` with at least three distinct elements
(finite or infinite), the only permutation commuting with every transposition is the identity. -/
theorem perm_eq_one_of_comm_swap {α : Type*} [DecidableEq α]
    (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    {σ : Equiv.Perm α} (hcomm : ∀ x y : α, σ * Equiv.swap x y = Equiv.swap x y * σ) :
    σ = 1 := by
  ext x
  by_contra hx
  obtain ⟨a, b, c, hab, hbc, hac⟩ := h3
  have hthird : ∃ z : α, z ≠ x ∧ z ≠ σ x := by
    by_cases hax : a = x
    · subst hax
      by_cases hbs : b = σ a
      · exact ⟨c, hac.symm, fun h => hbc (hbs.trans h.symm)⟩
      · exact ⟨b, hab.symm, hbs⟩
    · by_cases has : a = σ x
      · by_cases hbx : b = x
        · exact ⟨c, fun h => hbc (h.trans hbx.symm).symm, fun h => hac (has.trans h.symm)⟩
        · exact ⟨b, hbx, fun h => hab (has.trans h.symm)⟩
      · exact ⟨a, hax, has⟩
  obtain ⟨z, hzx, hzsx⟩ := hthird
  have heq := Equiv.Perm.congr_fun (hcomm (σ x) z) x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at heq
  have hleft : Equiv.swap (σ x) z x = x := Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) hzx.symm
  rw [hleft, Equiv.swap_apply_left] at heq
  exact hzsx heq.symm

/-- The center of `Equiv.Perm α` is trivial whenever `α` has at least three distinct elements. -/
theorem perm_eq_one_of_comm_all {α : Type*} [DecidableEq α]
    (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    {σ : Equiv.Perm α} (hcomm : ∀ τ : Equiv.Perm α, σ * τ = τ * σ) :
    σ = 1 :=
  perm_eq_one_of_comm_swap h3 fun x y => hcomm (Equiv.swap x y)

end Sublemma.Algebra.PermCenter
