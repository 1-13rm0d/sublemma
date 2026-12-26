module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

namespace Sublemma.Combinatorics.GraphCounting

variable {C : Type*}

section Counting

variable {V W A : Type*} [Fintype V] [Fintype W] [Fintype C] [CommSemiring A]

open Classical in
/-- Sum of the products of vertex weights over assignments that send edges to `R`.
Taking `R` to be inequality and all weights to be one counts proper colourings. -/
noncomputable def cnt (G : SimpleGraph V) (R : C → C → Prop) (w : C → A) : A :=
  ∑ f : V → C, if ∀ u v, G.Adj u v → R (f u) (f v) then ∏ v, w (f v) else 0

/-- Relabelling vertices preserves the weighted count. -/
lemma cnt_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (R : C → C → Prop)
    (w : C → A) : cnt G R w = cnt H R w := by
  classical
  unfold cnt
  refine Fintype.sum_equiv (φ.toEquiv.arrowCongr (Equiv.refl C)) _ _ ?_
  intro f
  have ok : (∀ u v, G.Adj u v → R (f u) (f v)) ↔
      (∀ u v, H.Adj u v → R (f (φ.symm u)) (f (φ.symm v))) := by
    constructor
    · exact fun h u v huv => h _ _ (φ.symm.map_adj_iff.mpr huv)
    · intro h u v huv
      simpa using h (φ u) (φ v) (φ.map_adj_iff.mpr huv)
  have weight : ∏ v, w (f v) = ∏ v, w (f (φ.symm v)) := by
    refine Fintype.prod_equiv φ.toEquiv _ _ ?_
    intro v
    change w (f v) = w (f (φ.symm (φ v)))
    simp
  rw [weight, if_congr ok rfl rfl]
  rfl

/-- Assignments on the two components of a disjoint union are independent. -/
lemma cnt_sum (G : SimpleGraph V) (H : SimpleGraph W) (R : C → C → Prop)
    (w : C → A) : cnt (G ⊕g H) R w = cnt G R w * cnt H R w := by
  classical
  unfold cnt
  -- Match the classical equality used by the function-space sum in `cnt`.
  let : DecidableEq (V ⊕ W) := Classical.typeDecidableEq _
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (M := A) (Equiv.sumArrowEquivProdArrow V W C) _ _ ?_
  intro f
  rw [Fintype.prod_sum_type, ite_mul, mul_ite, zero_mul, mul_zero]
  simp [Sum.forall, ite_and]
  congr 1

end Counting

/-- Consecutive positions satisfy `R`, in order. This also covers the empty path. -/
def pOK (R : C → C → Prop) {n : ℕ} (f : Fin n → C) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → R (f i) (f j)

/-- Prepending a colour adds just the first edge constraint when the tail is nonempty. -/
lemma pOK_cons (R : C → C → Prop) {n : ℕ} (b : C) (g : Fin n → C) :
    pOK R (Fin.cons b g : Fin (n + 1) → C) ↔
      (∀ h : 0 < n, R b (g ⟨0, h⟩)) ∧ pOK R g := by
  constructor
  · intro h
    refine ⟨fun hn => ?_, fun i j hij => ?_⟩
    · simpa only [Fin.cons_zero, Fin.cons_succ] using h 0 (Fin.succ ⟨0, hn⟩) rfl
    · simpa using h i.succ j.succ (by simp [hij])
  · rintro ⟨head, tail⟩ i j hij
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have hj : j.val = 0 := by simpa using hij.symm
        have hn : 0 < n := by omega
        rw [Fin.cons_zero, Fin.cons_succ, show j = ⟨0, hn⟩ from Fin.ext hj]
        exact head hn
      | succ i =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact tail i j (by simpa using hij)

/-- Reversing a path preserves a symmetric constraint. -/
lemma pOK_rev (R : C → C → Prop) (hR : ∀ a b, R a b ↔ R b a) {n : ℕ}
    (f : Fin n → C) : pOK R (f ∘ Fin.rev) ↔ pOK R f := by
  constructor <;> intro h i j hij <;>
    apply (hR _ _).mpr <;>
    simpa using h (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega)

/-- On a path, checking the forward consecutive pairs suffices. -/
lemma ok_path (R : C → C → Prop) (hR : ∀ a b, R a b ↔ R b a) {n : ℕ} (f : Fin n → C) :
    (∀ u v, (SimpleGraph.pathGraph n).Adj u v → R (f u) (f v)) ↔ pOK R f := by
  constructor
  · exact fun h i j hij => h i j (SimpleGraph.pathGraph_adj.mpr (Or.inl hij))
  · intro h u v huv
    rcases SimpleGraph.pathGraph_adj.mp huv with e | e
    · exact h u v e
    · exact (hR _ _).mp (h v u e)

/-- A cycle on at least three vertices adds the edge between the first and last positions. -/
lemma ok_cyc (R : C → C → Prop) (hR : ∀ a b, R a b ↔ R b a) {k : ℕ}
    (f : Fin (k + 3) → C) :
    (∀ u v, (SimpleGraph.cycleGraph (k + 3)).Adj u v → R (f u) (f v)) ↔
      pOK R f ∧ R (f 0) (f (Fin.last (k + 2))) := by
  simp only [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add']
  constructor
  · intro h
    refine ⟨fun i j hij => h i j (Or.inr ?_), h 0 _ (Or.inl ?_)⟩
    · apply Fin.ext
      rw [Fin.val_add_one]
      by_cases hi : i = Fin.last (k + 2)
      · subst i
        simp only [Fin.val_last] at hij
        omega
      · simp [hi, hij]
    · simp
  · rintro ⟨path, close⟩
    have step (i : Fin (k + 3)) : R (f i) (f (i + 1)) := by
      by_cases hi : i = Fin.last (k + 2)
      · subst i
        simpa using (hR _ _).mp close
      · exact path i _ (by rw [Fin.val_add_one, ite_eq_right hi])
    rintro u v (rfl | rfl)
    · exact (hR _ _).mp (step v)
    · exact step u

end Sublemma.Combinatorics.GraphCounting
