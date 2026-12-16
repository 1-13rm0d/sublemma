module

public import Mathlib

/-!
# The list chromatic number of the tetrahedral graph is four

Source: https://www.openproblemgarden.org/op/circular_choosability_of_planar_graphs

For q = 1, adjacent vertices must receive distinct colours. On the complete
graph K₄ this means that the colour assignment is injective.
-/

@[expose] public section

namespace Sublemma.OpgCircularChoosability

-- Proof adapted from @huddster2000.
theorem main :
    (∀ (p : ℕ) (L : Fin 4 → Finset (Fin p)), (∀ v, 4 ≤ (L v).card) →
      ∃ c : Fin 4 → Fin p, (∀ v, c v ∈ L v) ∧ Function.Injective c) ∧
    ¬ ∃ c : Fin 4 → Fin 3, Function.Injective c := by
  refine ⟨?_, ?_⟩
  · intro p L h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    obtain ⟨a, ha⟩ : (L 0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a}) (t := L 1)
      (by rw [Finset.card_singleton]; omega)
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := L 2)
      (by have := Finset.card_le_two (a := a) (b := b); omega)
    obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c}) (t := L 3)
      (by have := Finset.card_le_three (a := a) (b := b) (c := c); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb' hc' hd'
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · intro v
      fin_cases v <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    simp at this

end Sublemma.OpgCircularChoosability
