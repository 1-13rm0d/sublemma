module

public import Mathlib

/-!
# Independence equivalence classes of even paths have unbounded size

Source: https://arxiv.org/abs/1810.05317

Statement adapted from @JeremyDevs.
The coefficient of Xⁱ counts independent sets of size i. In particular, the
coefficient of X determines the number of vertices, so every graph can use Fin n.
-/

@[expose] public section

namespace Sublemma.Arxiv181005317

open Polynomial

open Classical in
/-- The independence polynomial of a finite simple graph. -/
noncomputable def indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ[X] :=
  ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v),
    X ^ S.card

/-- For every m there is an even n and m pairwise non-isomorphic graphs on n vertices, each
independence equivalent to the path P_n. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, Even n ∧ ∃ G : Fin m → SimpleGraph (Fin n),
    (∀ i, indepPoly (G i) = indepPoly (SimpleGraph.pathGraph n)) ∧
    ∀ i j, i ≠ j → IsEmpty (G i ≃g G j) := by sorry

end Sublemma.Arxiv181005317
