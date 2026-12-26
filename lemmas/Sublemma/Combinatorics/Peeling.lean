module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace Sublemma.Combinatorics

/-- To colour a finite set with `k` colours, it suffices to colour each nonempty subset
in which every vertex has at least `k` neighbours. Colours outside the set are unrestricted. -/
theorem colourByPeeling {α : Type*} {R : α → α → Prop} [DecidableRel R] {k : ℕ}
    (hsymm : Std.Symm R) (hirr : Std.Irrefl R) (hk : 0 < k) (S : Finset α)
    (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (R v)).card) →
      ∃ c : α → Fin k, ∀ u ∈ T, ∀ v ∈ T, R u v → c u ≠ c v) :
    ∃ c : α → Fin k, ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    by_cases h : ∀ v ∈ S, k ≤ (S.filter (R v)).card
    · exact core S (Finset.Subset.refl S) hS h
    push Not at h
    obtain ⟨x, hx, hdeg⟩ := h
    obtain ⟨c, hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
      (fun T hT => core T (hT.trans (Finset.erase_subset x S)))
    -- Fewer than k colours occur on the neighbours of x.
    have hlt : ((S.filter (R x)).image c).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hdeg
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have fresh (v) (hv : v ∈ S) (h : R x v) : a ≠ c v :=
      fun e => ha (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩, e.symm⟩)
    refine ⟨Function.update c x a, ?_⟩
    intro u hu v hv huv
    by_cases hux : u = x
    · subst u
      have hvx : v ≠ x := fun e => hirr.irrefl x (e ▸ huv)
      simpa [hvx] using fresh v hv huv
    by_cases hvx : v = x
    · subst v
      simpa [hux] using (fresh u hu (hsymm.symm _ _ huv)).symm
    simpa [hux, hvx] using hc u (Finset.mem_erase.mpr ⟨hux, hu⟩) v
      (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv

/-- Peeling for the adjacency relation of a simple graph on an arbitrary vertex type. -/
theorem simpleGraph_colourByPeeling {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (S : Finset V)
    (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (G.Adj v)).card) →
      ∃ c : V → Fin k, ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → c u ≠ c v) :
    ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v :=
  colourByPeeling G.symm G.loopless hk S core

end Sublemma.Combinatorics
