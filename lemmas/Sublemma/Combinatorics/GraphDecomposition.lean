module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace Sublemma.Combinatorics

open SimpleGraph

/-- Extend a finite graph without exceeding the degree bound, so that any two
distinct vertices still below the bound are adjacent. -/
theorem saturate {V : Type*} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ d) :
    ∃ F : SimpleGraph V, G ≤ F ∧ (∀ v, (F.neighborSet v).ncard ≤ d) ∧
      ∀ u v, u ≠ v → (F.neighborSet u).ncard < d → (F.neighborSet v).ncard < d →
        F.Adj u v := by
  let S : Set (SimpleGraph V) := {F | G ≤ F ∧ ∀ v, (F.neighborSet v).ncard ≤ d}
  obtain ⟨F, ⟨hGF, hF⟩, hmax⟩ := (Set.toFinite S).exists_maximal ⟨G, le_rfl, hd⟩
  refine ⟨F, hGF, hF, ?_⟩
  intro u v huv hu hv
  by_contra h
  have hlt := F.lt_sup_edge u v huv h
  apply hlt.not_ge
  refine hmax ⟨hGF.trans hlt.le, ?_⟩ hlt.le
  intro w
  by_cases hw : w = u
  · subst w
    refine (Set.ncard_le_ncard (t := insert v (F.neighborSet u)) ?_).trans
      ((Set.ncard_insert_le _ _).trans hu)
    intro x hx
    simp only [mem_neighborSet, sup_adj, edge_adj, huv] at hx
    simp only [Set.mem_insert_iff, mem_neighborSet]
    tauto
  by_cases hw' : w = v
  · subst w
    refine (Set.ncard_le_ncard (t := insert u (F.neighborSet v)) ?_).trans
      ((Set.ncard_insert_le _ _).trans hv)
    intro x hx
    simp only [mem_neighborSet, sup_adj, edge_adj, huv.symm] at hx
    simp only [Set.mem_insert_iff, mem_neighborSet]
    tauto
  · refine (Set.ncard_le_ncard ?_).trans (hF w)
    intro x hx
    simpa [sup_adj, edge_adj, hw, hw'] using hx

/-- Restrict an edge partition into forests along an injective adjacency-preserving map.
Each part retains its degree bound, and the indexing type is unchanged. -/
theorem restrictDecomposition {V W ι : Type*} [Finite W] {G : SimpleGraph V} {F : SimpleGraph W}
    (e : V ↪ W) (he : ∀ u v, G.Adj u v → F.Adj (e u) (e v))
    (D : ι → SimpleGraph W) {d : ℕ}
    (hD : ∀ i, (D i).IsAcyclic ∧ ∀ w, ((D i).neighborSet w).ncard ≤ d)
    (part : ∀ u v, F.Adj u v ↔ ∃! i, (D i).Adj u v) :
    ∃ E : ι → SimpleGraph V,
      (∀ i, (E i).IsAcyclic ∧ (∀ v, ((E i).neighborSet v).ncard ≤ d) ∧ E i ≤ G) ∧
      ∀ u v, G.Adj u v ↔ ∃! i, (E i).Adj u v := by
  refine ⟨fun i => G ⊓ (D i).comap e, fun i => ⟨?_, ?_, inf_le_left⟩, ?_⟩
  · exact ((hD i).1.of_comap e).anti inf_le_right
  · intro v
    exact (Set.ncard_le_ncard_of_injOn e (fun _ hw => hw.2) e.injective.injOn
      (Set.toFinite ((D i).neighborSet (e v)))).trans ((hD i).2 _)
  · intro u v
    constructor
    · intro h
      obtain ⟨i, hi, uniq⟩ := (part _ _).mp (he u v h)
      exact ⟨i, ⟨h, hi⟩, fun j hj => uniq j hj.2⟩
    · rintro ⟨_, h, _⟩
      exact h.1

end Sublemma.Combinatorics
