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

theorem main :
    (∀ (p : ℕ) (L : Fin 4 → Finset (Fin p)), (∀ v, 4 ≤ (L v).card) →
      ∃ c : Fin 4 → Fin p, (∀ v, c v ∈ L v) ∧ Function.Injective c) ∧
    ¬ ∃ c : Fin 4 → Fin 3, Function.Injective c := by sorry

end Sublemma.OpgCircularChoosability
