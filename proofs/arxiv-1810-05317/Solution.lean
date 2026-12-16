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

-- Proof. Independent sets are Bool-valued functions with no adjacent pair both true. Splitting off
-- the first vertex gives I(P_(n+2)) = I(P_(n+1)) + X I(P_n) and, for the cycle C_(k+3),
-- I(C_(k+3)) = I(P_(k+2)) + X I(P_k). The recursion yields the identity
-- I(P_(2j+4)) = I(P_(j+1)) I(C_(j+3)), and the independence polynomial is multiplicative over
-- disjoint unions and invariant under isomorphism. With L 0 = 1, L (t+1) = 2 L t + 3, the graphs
-- P_(L t + 1) ++ C_(L t + 3) ++ ... (replacing the path part repeatedly) are all independence
-- equivalent to P_(L t + 1). They are told apart by the number of proper 2-colourings, which is
-- 2 per component (paths and even cycles), so the graph with s+1 components has 2^(s+1) of them.

namespace Construction

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

noncomputable def cnt (G : SimpleGraph V) (R : Bool → Bool → Prop) (w : Bool → ℕ[X]) : ℕ[X] :=
  ∑ f : V → Bool,
    @ite _ (∀ u v, G.Adj u v → R (f u) (f v)) (Classical.dec _) (∏ v, w (f v)) 0

lemma cnt_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (R : Bool → Bool → Prop)
    (w : Bool → ℕ[X]) : cnt G R w = cnt H R w := by
  unfold cnt
  refine Fintype.sum_equiv (φ.toEquiv.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro f
  have hok : (∀ u v, G.Adj u v → R (f u) (f v)) ↔
      (∀ u v, H.Adj u v → R ((φ.toEquiv.arrowCongr (Equiv.refl Bool)) f u)
        ((φ.toEquiv.arrowCongr (Equiv.refl Bool)) f v)) := by
    constructor
    · intro h u v huv
      have hh : G.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) := by
        rw [← φ.map_adj_iff]
        have e1 : φ (φ.toEquiv.symm u) = u := φ.toEquiv.apply_symm_apply u
        have e2 : φ (φ.toEquiv.symm v) = v := φ.toEquiv.apply_symm_apply v
        rw [e1, e2]; exact huv
      have := h _ _ hh
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
      exact this
    · intro h u v huv
      have := h (φ u) (φ v) ((φ.map_adj_iff).mpr huv)
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply] at this
      have e1 : φ.toEquiv.symm (φ u) = u := φ.toEquiv.symm_apply_apply u
      have e2 : φ.toEquiv.symm (φ v) = v := φ.toEquiv.symm_apply_apply v
      rw [show (φ.toEquiv.symm (φ u)) = u from e1, show (φ.toEquiv.symm (φ v)) = v from e2] at this
      exact this
  have hprod : ∏ v, w (f v) = ∏ v, w ((φ.toEquiv.arrowCongr (Equiv.refl Bool)) f v) := by
    refine Fintype.prod_equiv φ.toEquiv _ _ ?_
    intro v
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
    rw [show φ.toEquiv.symm (φ.toEquiv v) = v from φ.toEquiv.symm_apply_apply v]
  rw [hprod]
  by_cases h : ∀ u v, G.Adj u v → R (f u) (f v)
  · rw [if_pos h, if_pos (hok.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hok.mpr h'))]

lemma cnt_sum (G : SimpleGraph V) (H : SimpleGraph W) (R : Bool → Bool → Prop)
    (w : Bool → ℕ[X]) : cnt (G ⊕g H) R w = cnt G R w * cnt H R w := by
  unfold cnt
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type
    (f := fun p : (V → Bool) × (W → Bool) =>
      (@ite _ (∀ u v, G.Adj u v → R (p.1 u) (p.1 v)) (Classical.dec _) (∏ v, w (p.1 v)) 0) *
      (@ite _ (∀ u v, H.Adj u v → R (p.2 u) (p.2 v)) (Classical.dec _) (∏ v, w (p.2 v)) 0))]
  refine Fintype.sum_equiv (M := ℕ[X]) (Equiv.sumArrowEquivProdArrow V W Bool) _ _ ?_
  intro f
  have hok : (∀ u v, (G ⊕g H).Adj u v → R (f u) (f v)) ↔
      ((∀ u v, G.Adj u v → R ((f ∘ Sum.inl) u) ((f ∘ Sum.inl) v)) ∧
        (∀ u v, H.Adj u v → R ((f ∘ Sum.inr) u) ((f ∘ Sum.inr) v))) := by
    constructor
    · intro h
      exact ⟨fun u v huv => h _ _ (by simpa using huv), fun u v huv => h _ _ (by simpa using huv)⟩
    · rintro ⟨h1, h2⟩ u v huv
      rcases u with u | u <;> rcases v with v | v
      · exact h1 u v (by simpa using huv)
      · simp at huv
      · simp at huv
      · exact h2 u v (by simpa using huv)
  rw [Fintype.prod_sum_type]
  split_ifs with hA hB hC hC' hB' hC''
  · rfl
  · exact absurd (hok.mp hA).2 hC
  · exact absurd (hok.mp hA).1 hB
  · exact absurd (hok.mp hA).1 hB
  · exact absurd (hok.mpr ⟨hB', hC''⟩) hA
  · simp
  · simp
  · simp




/-- path constraint for relation R on consecutive positions -/
def pOK (R : Bool → Bool → Prop) {n : ℕ} (f : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → R (f i) (f j)

lemma pOK_cons (R : Bool → Bool → Prop) {n : ℕ} (b : Bool) (g : Fin n → Bool) :
    pOK R (Fin.cons b g : Fin (n + 1) → Bool) ↔
      (∀ h : 0 < n, R b (g ⟨0, h⟩)) ∧ pOK R g := by
  constructor
  · intro H
    refine ⟨fun h => ?_, fun i j hij => ?_⟩
    · have := H 0 ⟨1, by omega⟩ (by simp)
      have e : (⟨1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨0, h⟩ := rfl
      rw [e, Fin.cons_succ, Fin.cons_zero] at this
      exact this
    · have := H i.succ j.succ (by simp [hij])
      rwa [Fin.cons_succ, Fin.cons_succ] at this
  · rintro ⟨H0, H⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have hj : j.val = 0 := by simp at hij; omega
        have hn : 0 < n := by have := j.isLt; omega
        rw [Fin.cons_zero, Fin.cons_succ]
        have e : j = ⟨0, hn⟩ := Fin.ext hj
        rw [e]; exact H0 hn
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact H i j (by simp at hij; omega)

lemma pOK_rev (R : Bool → Bool → Prop) (hR : ∀ a b, R a b ↔ R b a) {n : ℕ}
    (f : Fin n → Bool) : pOK R (f ∘ Fin.rev) ↔ pOK R f := by
  constructor
  · intro H i j hij
    have := H (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega)
    simp only [Function.comp_apply, Fin.rev_rev] at this
    exact (hR _ _).mp this
  · intro H i j hij
    have := H (Fin.rev j) (Fin.rev i) (by simp [Fin.val_rev]; omega)
    simp only [Function.comp_apply]
    exact (hR _ _).mp this

/-- weighted count of R-good functions on a path of length n -/
noncomputable def pc (R : Bool → Bool → Prop) (w : Bool → ℕ[X]) (n : ℕ) : ℕ[X] :=
  ∑ f : Fin n → Bool, @ite _ (pOK R f) (Classical.dec _) (∏ i, w (f i)) 0

lemma sum_cons {M : Type*} [AddCommMonoid M] {n : ℕ} (F : (Fin (n + 1) → Bool) → M) :
    ∑ f, F f = ∑ b : Bool, ∑ g : Fin n → Bool, F (Fin.cons b g) := by
  rw [← Fintype.sum_prod_type' (f := fun b g => F (Fin.cons b g))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ (fun p => rfl)).symm

lemma ite_eq_of {M : Type*} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b c d : M} (hac : a = c) (hbd : b = d) : @ite _ p hp a b = @ite _ q hq c d := by
  subst hac; subst hbd
  by_cases h' : p
  · rw [if_pos h', if_pos (h.mp h')]
  · rw [if_neg h', if_neg (fun h'' => h' (h.mpr h''))]

def Rind (a b : Bool) : Prop := ¬ (a = true ∧ b = true)

noncomputable def wX (b : Bool) : ℕ[X] := if b then X else 1

noncomputable def pcI (n : ℕ) : ℕ[X] := pc Rind wX n

lemma prod_cons {n : ℕ} (w : Bool → ℕ[X]) (b : Bool) (g : Fin n → Bool) :
    ∏ i, w ((Fin.cons b g : Fin (n + 1) → Bool) i) = w b * ∏ i, w (g i) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma L_first (n : ℕ) :
    ∑ f : Fin (n + 1) → Bool,
      @ite _ (pOK Rind f ∧ f 0 = false) (Classical.dec _) (∏ i, wX (f i)) 0 = pcI n := by
  rw [sum_cons, Fintype.sum_bool]
  have h1 : ∑ g : Fin n → Bool, @ite _ (pOK Rind (Fin.cons true g : Fin (n + 1) → Bool) ∧
      (Fin.cons true g : Fin (n + 1) → Bool) 0 = false) (Classical.dec _)
      (∏ i, wX ((Fin.cons true g : Fin (n + 1) → Bool) i)) 0 = 0 := by
    refine Finset.sum_eq_zero (fun g _ => ?_)
    rw [if_neg]; simp
  rw [h1, zero_add]
  unfold pcI pc
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [prod_cons]
  refine ite_eq_of ?_ (by simp [wX]) rfl
  rw [pOK_cons]
  simp [Rind]

lemma Rind_symm (a b : Bool) : Rind a b ↔ Rind b a := by
  unfold Rind; tauto

lemma L_last (n : ℕ) :
    ∑ f : Fin (n + 1) → Bool,
      @ite _ (pOK Rind f ∧ f (Fin.last n) = false) (Classical.dec _) (∏ i, wX (f i)) 0 =
      pcI n := by
  rw [← L_first n]
  refine Fintype.sum_equiv ((Fin.revPerm).arrowCongr (Equiv.refl Bool)) _ _ (fun f => ?_)
  have hp : ∏ i, wX (f i) = ∏ i, wX (((Fin.revPerm).arrowCongr (Equiv.refl Bool)) f i) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
    simp [Equiv.arrowCongr_apply]
  refine ite_eq_of ?_ hp rfl
  have e : ((Fin.revPerm).arrowCongr (Equiv.refl Bool)) f = f ∘ Fin.rev := by
    funext i; simp [Equiv.arrowCongr_apply]
  rw [e, pOK_rev Rind Rind_symm]
  simp

lemma pcI_rec (n : ℕ) : pcI (n + 2) = pcI (n + 1) + X * pcI n := by
  have h := L_first n
  unfold pcI pc at *
  rw [sum_cons, Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [prod_cons]
    refine ite_eq_of ?_ (by simp [wX]) rfl
    rw [pOK_cons]; simp [Rind]
  · rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [prod_cons]
    have : wX true = X := by simp [wX]
    rw [this, ← mul_ite_zero]
    congr 1
    refine ite_eq_of ?_ rfl rfl
    rw [pOK_cons]
    simp only [Rind]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by simpa using h1 (by omega)⟩
    · rintro ⟨h1, h2⟩; refine ⟨fun _ => by simp [h2], h1⟩

lemma pcI_zero : pcI 0 = 1 := by
  unfold pcI pc
  rw [Fintype.sum_unique, if_pos (by intro i; exact i.elim0)]
  simp

lemma pcI_one : pcI 1 = 1 + X := by
  unfold pcI pc
  rw [sum_cons, Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
  rw [if_pos (by rw [pOK_cons]; exact ⟨fun h => by omega, fun i => i.elim0⟩),
    if_pos (by rw [pOK_cons]; exact ⟨fun h => by omega, fun i => i.elim0⟩)]
  simp [wX, add_comm]

/-- the cycle on k+3 vertices: consecutive vertices and the pair (0, k+2) are adjacent -/
def cyc (k : ℕ) : SimpleGraph (Fin (k + 3)) :=
  SimpleGraph.fromRel (fun u v => u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val = k + 2))

lemma ok_path (R : Bool → Bool → Prop) (hR : ∀ a b, R a b ↔ R b a) {n : ℕ} (f : Fin n → Bool) :
    (∀ u v, (SimpleGraph.pathGraph n).Adj u v → R (f u) (f v)) ↔ pOK R f := by
  constructor
  · intro h i j hij
    exact h i j (SimpleGraph.pathGraph_adj.mpr (Or.inl hij))
  · intro h u v huv
    rcases SimpleGraph.pathGraph_adj.mp huv with e | e
    · exact h u v e
    · exact (hR _ _).mp (h v u e)

lemma ok_cyc (R : Bool → Bool → Prop) (hR : ∀ a b, R a b ↔ R b a) {k : ℕ}
    (f : Fin (k + 3) → Bool) :
    (∀ u v, (cyc k).Adj u v → R (f u) (f v)) ↔ pOK R f ∧ R (f 0) (f (Fin.last (k + 2))) := by
  constructor
  · intro h
    refine ⟨fun i j hij => h i j ?_, h 0 (Fin.last (k + 2)) ?_⟩
    · simp only [cyc, SimpleGraph.fromRel_adj]
      refine ⟨fun e => ?_, Or.inl (Or.inl hij)⟩
      rw [e] at hij; omega
    · simp only [cyc, SimpleGraph.fromRel_adj]
      refine ⟨fun e => ?_, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
      have := congrArg Fin.val e; simp at this
  · rintro ⟨h1, h2⟩ u v huv
    simp only [cyc, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨_, (e | ⟨e1, e2⟩) | (e | ⟨e1, e2⟩)⟩
    · exact h1 u v e
    · have hu : u = 0 := Fin.ext e1
      have hv : v = Fin.last (k + 2) := Fin.ext e2
      rw [hu, hv]; exact h2
    · exact (hR _ _).mp (h1 v u e)
    · have hv : v = 0 := Fin.ext e1
      have hu : u = Fin.last (k + 2) := Fin.ext e2
      rw [hu, hv]; exact (hR _ _).mp h2

lemma cnt_path (n : ℕ) : cnt (SimpleGraph.pathGraph n) Rind wX = pcI n := by
  unfold cnt pcI pc
  refine Finset.sum_congr rfl (fun f _ => ite_eq_of (ok_path Rind Rind_symm f) rfl rfl)

lemma cnt_cyc (k : ℕ) : cnt (cyc k) Rind wX = pcI (k + 2) + X * pcI k := by
  unfold cnt
  rw [Finset.sum_congr rfl (fun f _ => ite_eq_of (hq := Classical.dec _) (ok_cyc Rind Rind_symm f) rfl rfl)]
  rw [sum_cons, Fintype.sum_bool, add_comm]
  congr 1
  · unfold pcI pc
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [prod_cons]
    refine ite_eq_of ?_ (by simp [wX]) rfl
    rw [pOK_cons]; simp [Rind]
  · rw [← L_last k, Finset.mul_sum, sum_cons, Fintype.sum_bool]
    have h0 : ∑ g : Fin (k + 1) → Bool, @ite _ (pOK Rind (Fin.cons true (Fin.cons true g :
        Fin (k + 2) → Bool) : Fin (k + 3) → Bool) ∧ Rind ((Fin.cons true (Fin.cons true g :
        Fin (k + 2) → Bool) : Fin (k + 3) → Bool) 0) ((Fin.cons true (Fin.cons true g :
        Fin (k + 2) → Bool) : Fin (k + 3) → Bool) (Fin.last (k + 2)))) (Classical.dec _)
        (∏ i, wX ((Fin.cons true (Fin.cons true g : Fin (k + 2) → Bool) :
          Fin (k + 3) → Bool) i)) 0 = 0 := by
      refine Finset.sum_eq_zero (fun g _ => ?_)
      rw [if_neg]
      rw [pOK_cons]
      simp [Rind]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [prod_cons, prod_cons]
    have : wX true = X := by simp [wX]
    rw [this, ← mul_ite_zero]
    have : wX false = 1 := by simp [wX]
    rw [this, one_mul]
    congr 1
    refine ite_eq_of ?_ rfl rfl
    rw [pOK_cons, pOK_cons]
    have el : (Fin.last (k + 2) : Fin (k + 3)) = (Fin.last (k + 1)).succ := (Fin.succ_last _).symm
    have el2 : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := (Fin.succ_last _).symm
    rw [el, Fin.cons_succ, el2, Fin.cons_succ]
    simp [Rind]

def Rcol (a b : Bool) : Prop := a ≠ b

lemma Rcol_symm (a b : Bool) : Rcol a b ↔ Rcol b a := by
  unfold Rcol; exact ne_comm

noncomputable def w1 (_ : Bool) : ℕ[X] := 1

lemma E_one (n : ℕ) (b : Bool) :
    ∑ f : Fin (n + 1) → Bool,
      @ite _ (pOK Rcol f ∧ f 0 = b) (Classical.dec _) (∏ i, w1 (f i)) 0 = 1 := by
  induction n generalizing b with
  | zero =>
    rw [sum_cons, Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
    cases b
    · rw [if_neg (by simp), if_pos (by rw [pOK_cons]; exact ⟨⟨fun h => by omega, fun i => i.elim0⟩,
        rfl⟩)]
      simp [w1]
    · rw [if_pos (by rw [pOK_cons]; exact ⟨⟨fun h => by omega, fun i => i.elim0⟩, rfl⟩),
        if_neg (by simp)]
      simp [w1]
  | succ n ih =>
    rw [sum_cons, Fintype.sum_bool]
    have key : ∀ c : Bool, ∑ g : Fin (n + 1) → Bool, @ite _ (pOK Rcol
        (Fin.cons c g : Fin (n + 2) → Bool) ∧ (Fin.cons c g : Fin (n + 2) → Bool) 0 = b)
        (Classical.dec _) (∏ i, w1 ((Fin.cons c g : Fin (n + 2) → Bool) i)) 0 =
        if c = b then 1 else 0 := by
      intro c
      by_cases hc : c = b
      · rw [if_pos hc, ← ih (!c)]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [prod_cons]
        refine ite_eq_of ?_ (by simp [w1]) rfl
        rw [pOK_cons]
        simp only [Rcol, Fin.cons_zero]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩
          refine ⟨h2, ?_⟩
          have := h1 (by omega)
          cases c <;> cases hg : g 0 <;> simp_all
        · rintro ⟨h1, h2⟩
          refine ⟨⟨fun _ => ?_, h1⟩, hc⟩
          have e : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
          rw [e, h2]; cases c <;> simp
      · rw [if_neg hc]
        refine Finset.sum_eq_zero (fun g _ => ?_)
        rw [if_neg]; simp [hc]
    rw [key, key]
    cases b <;> simp

lemma pcC_succ (n : ℕ) : pc Rcol w1 (n + 1) = 2 := by
  unfold pc
  have h : ∀ f : Fin (n + 1) → Bool,
      @ite _ (pOK Rcol f) (Classical.dec _) (∏ i, w1 (f i)) 0 =
      @ite _ (pOK Rcol f ∧ f 0 = true) (Classical.dec _) (∏ i, w1 (f i)) 0 +
      @ite _ (pOK Rcol f ∧ f 0 = false) (Classical.dec _) (∏ i, w1 (f i)) 0 := by
    intro f
    by_cases hf : pOK Rcol f
    · cases h0 : f 0
      · rw [if_pos hf, if_neg (by simp), if_pos ⟨hf, rfl⟩, zero_add]
      · rw [if_pos hf, if_pos ⟨hf, rfl⟩, if_neg (by simp), add_zero]
    · rw [if_neg hf, if_neg (fun h => hf h.1), if_neg (fun h => hf h.1), add_zero]
  rw [Finset.sum_congr rfl (fun f _ => h f), Finset.sum_add_distrib, E_one, E_one]
  norm_num

lemma parity (n : ℕ) (f : Fin (n + 1) → Bool) (hf : pOK Rcol f) :
    ∀ i (hi : i < n + 1), (f ⟨i, hi⟩ = f 0 ↔ i % 2 = 0) := by
  intro i
  induction i with
  | zero => intro hi; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hf ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
    simp only [Rcol] at h2
    have hmod : (i + 1) % 2 = 0 ↔ ¬ (i % 2 = 0) := by omega
    rw [hmod, ← h1]
    revert h2
    generalize f ⟨i, by omega⟩ = a
    generalize f ⟨i + 1, hi⟩ = b
    generalize f 0 = c
    cases a <;> cases b <;> cases c <;> simp

lemma cnt_path_col (n : ℕ) : cnt (SimpleGraph.pathGraph (n + 1)) Rcol w1 = 2 := by
  rw [← pcC_succ n]
  unfold cnt pc
  exact Finset.sum_congr rfl (fun f _ => ite_eq_of (ok_path Rcol Rcol_symm f) rfl rfl)

lemma cnt_cyc_col (k : ℕ) (hk : k % 2 = 1) : cnt (cyc k) Rcol w1 = 2 := by
  rw [← pcC_succ (k + 2)]
  unfold cnt pc
  refine Finset.sum_congr rfl (fun f _ => ite_eq_of ?_ rfl rfl)
  rw [ok_cyc Rcol Rcol_symm]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := parity (k + 2) f h (k + 2) (by omega)
    have hne : ¬ (f (Fin.last (k + 2)) = f 0) := by
      have e : (Fin.last (k + 2)) = ⟨k + 2, by omega⟩ := rfl
      rw [e, this]; omega
    simp only [Rcol]; exact fun e => hne e.symm

lemma pcI_add (a : ℕ) : ∀ b, pcI (a + b + 3) = pcI (a + 1) * pcI (b + 1) + X * pcI a * pcI b ∧
    pcI (a + (b + 1) + 3) = pcI (a + 1) * pcI (b + 1 + 1) + X * pcI a * pcI (b + 1) := by
  intro b
  induction b with
  | zero =>
    have e1 : pcI (a + 3) = pcI (a + 2) + X * pcI (a + 1) := pcI_rec (a + 1)
    have e2 : pcI (a + 2) = pcI (a + 1) + X * pcI a := pcI_rec a
    have e3 : pcI (a + 4) = pcI (a + 3) + X * pcI (a + 2) := pcI_rec (a + 2)
    have e4 : pcI 2 = pcI 1 + X * pcI 0 := pcI_rec 0
    refine ⟨?_, ?_⟩
    · rw [show a + 0 + 3 = a + 3 by omega, e1, e2, pcI_one, pcI_zero]; ring
    · rw [show a + (0 + 1) + 3 = a + 4 by omega, show 0 + 1 + 1 = 2 by omega, e3, e1, e2, e4,
        pcI_one, pcI_zero]; ring
  | succ b ih =>
    refine ⟨ih.2, ?_⟩
    have r1 : pcI (a + (b + 1 + 1) + 3) = pcI (a + (b + 1) + 3) + X * pcI (a + b + 3) := by
      rw [show a + (b + 1 + 1) + 3 = (a + b + 3) + 2 by omega, pcI_rec,
        show a + b + 3 + 1 = a + (b + 1) + 3 by omega]
    have r2 : pcI (b + 1 + 1 + 1) = pcI (b + 1 + 1) + X * pcI (b + 1) := pcI_rec (b + 1)
    rw [r1, ih.1, ih.2, r2]
    have r3 : pcI (b + 1 + 1) = pcI (b + 1) + X * pcI b := pcI_rec b
    rw [r3]; ring

lemma pcI_double (j : ℕ) : pcI (2 * j + 4) = pcI (j + 1) * (pcI (j + 2) + X * pcI j) := by
  have := (pcI_add j (j + 1)).1
  rw [show j + (j + 1) + 3 = 2 * j + 4 by omega] at this
  rw [this]; ring

lemma bridge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    indepPoly G = cnt G Rind wX := by
  unfold indepPoly cnt
  rw [Finset.sum_filter]
  let e : Finset V ≃ (V → Bool) :=
    { toFun := fun S v => decide (v ∈ S)
      invFun := fun f => Finset.univ.filter (fun v => f v = true)
      left_inv := fun S => by ext v; simp
      right_inv := fun f => by funext v; simp }
  refine Fintype.sum_equiv e _ _ (fun S => ?_)
  refine ite_eq_of ?_ ?_ rfl
  · simp only [e, Equiv.coe_fn_mk, Rind, decide_eq_true_eq]
    constructor
    · intro h u v huv ⟨hu, hv⟩; exact h u hu v hv huv
    · intro h u hu v hv huv; exact h u v huv ⟨hu, hv⟩
  · simp only [e, Equiv.coe_fn_mk, wX, decide_eq_true_eq]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- sizes: L 0 = 1, L (t+1) = 2 L t + 3, so the path P_{L t + 1} has 2^(t+2) - 2 vertices -/
def L : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 * L t + 3

lemma L_odd (t : ℕ) : L t % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [L]; omega

/-- transport a graph along an equivalence of vertex types -/
def transport {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W :=
  SimpleGraph.comap e.symm G

def transportIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : transport e G ≃g G :=
  { toEquiv := e.symm
    map_rel_iff' := Iff.rfl }

lemma claim (t : ℕ) : ∀ s ≤ t, ∃ H : SimpleGraph (Fin (L t + 1)),
    cnt H Rind wX = pcI (L t + 1) ∧ cnt H Rcol w1 = 2 ^ (s + 1) := by
  induction t with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    refine ⟨SimpleGraph.pathGraph (L 0 + 1), cnt_path _, ?_⟩
    rw [cnt_path_col]; norm_num
  | succ t ih =>
    intro s hs
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0
      refine ⟨SimpleGraph.pathGraph (L (t + 1) + 1), cnt_path _, ?_⟩
      rw [cnt_path_col]; norm_num
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨H', h1, h2⟩ := ih s' (by omega)
      have hcard : L t + 1 + (L t + 3) = L (t + 1) + 1 := by simp only [L]; omega
      let e : Fin (L t + 1) ⊕ Fin (L t + 3) ≃ Fin (L (t + 1) + 1) :=
        finSumFinEquiv.trans (finCongr hcard)
      refine ⟨transport e (H' ⊕g cyc (L t)), ?_, ?_⟩
      · rw [cnt_iso (transportIso e _), cnt_sum, h1, cnt_cyc, ← pcI_double]
        rfl
      · rw [cnt_iso (transportIso e _), cnt_sum, h2, cnt_cyc_col _ (L_odd t)]
        ring

end Construction

open Construction

/-- For every m there is an even n and m pairwise non-isomorphic graphs on n vertices, each
independence equivalent to the path P_n. -/
theorem main : ∀ m : ℕ, ∃ n : ℕ, Even n ∧ ∃ G : Fin m → SimpleGraph (Fin n),
    (∀ i, indepPoly (G i) = indepPoly (SimpleGraph.pathGraph n)) ∧
    ∀ i j, i ≠ j → IsEmpty (G i ≃g G j) := by
  intro m
  refine ⟨L m + 1, ?_, ?_⟩
  · have := L_odd m
    exact ⟨(L m + 1) / 2, by omega⟩
  · have hc := claim m
    let G : Fin m → SimpleGraph (Fin (L m + 1)) := fun i =>
      Classical.choose (hc i.val (by omega))
    have hG : ∀ i : Fin m, cnt (G i) Rind wX = pcI (L m + 1) ∧
        cnt (G i) Rcol w1 = 2 ^ (i.val + 1) := fun i =>
      Classical.choose_spec (hc i.val (by omega))
    refine ⟨G, fun i => ?_, fun i j hij => ?_⟩
    · rw [bridge, bridge, (hG i).1, cnt_path]
    · refine ⟨fun φ => hij ?_⟩
      have h := cnt_iso φ Rcol w1
      rw [(hG i).2, (hG j).2] at h
      have h' := congrArg (Polynomial.eval 0) h
      simp only [Polynomial.eval_pow, Polynomial.eval_ofNat] at h'
      have := Nat.pow_right_injective (le_refl 2) h'
      exact Fin.ext (by omega)

end Sublemma.Arxiv181005317
