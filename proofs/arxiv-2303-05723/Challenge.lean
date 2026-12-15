module

public import Mathlib

/-!
# Connected split graphs are 3-admissible

Statement adapted from @JeremyDevs.
Source: https://arxiv.org/abs/2303.05723
-/

@[expose] public section

namespace Sublemma.Arxiv230305723

/-- `G` is a split graph: its vertices split into a clique `K` and an independent set `Kᶜ`. -/
def IsSplit {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y

/-- `G` is `t`-admissible: it has a spanning tree in which adjacent vertices of `G` are at
distance at most `t`. -/
def IsAdmissible {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x y : V, G.Adj x y → T.dist x y ≤ t

/-- Every connected split graph is 3-admissible. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → IsSplit G → IsAdmissible G 3 := by sorry

end Sublemma.Arxiv230305723
