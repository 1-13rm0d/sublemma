module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Sublemma.Combinatorics

open scoped BigOperators

/-- A finite oriented graph (loopless, asymmetric digraph) on vertex type `V`. -/
structure OrientedGraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v
  asymm : ∀ u v, adj u v → ¬ adj v u

namespace OrientedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Underlying undirected adjacency relation of an oriented graph. -/
def undirAdj (H : OrientedGraph V) (u v : V) : Prop :=
  H.adj u v ∨ H.adj v u

instance (H : OrientedGraph V) [DecidableRel H.adj] : DecidableRel H.undirAdj :=
  fun u v => inferInstanceAs (Decidable (H.adj u v ∨ H.adj v u))

omit [Fintype V] [DecidableEq V] in
lemma undirAdj_symm (H : OrientedGraph V) {u v : V} (h : H.undirAdj u v) : H.undirAdj v u :=
  h.symm

omit [Fintype V] [DecidableEq V] in
lemma undirAdj_irrefl (H : OrientedGraph V) (v : V) : ¬ H.undirAdj v v := by
  intro h
  rcases h with h | h <;> exact H.loopless v h

/-- Number of directed edges `|E(H)|`. -/
def edgeCount (H : OrientedGraph V) [DecidableRel H.adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => H.adj p.1 p.2).card

/-- Whether a vertex subset `S` is independent in the underlying undirected graph of `H`. -/
def IsIndep (H : OrientedGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ H.adj u v

instance (H : OrientedGraph V) [DecidableRel H.adj] (S : Finset V) : Decidable (H.IsIndep S) := by
  unfold IsIndep
  infer_instance

/-- Independence number `α(H)` of the underlying undirected graph of `H`. -/
def alpha (H : OrientedGraph V) [DecidableRel H.adj] : ℕ :=
  (Finset.univ.filter fun S : Finset V => H.IsIndep S).sup Finset.card

/-- Independence number of the induced subgraph on `S`. -/
def alphaOn (H : OrientedGraph V) [DecidableRel H.adj] (S : Finset V) : ℕ :=
  (S.powerset.filter fun I => H.IsIndep I).sup Finset.card

/-- Degree of vertex `v` inside the induced subgraph on `S` (in the underlying undirected graph). -/
def degOn (H : OrientedGraph V) [DecidableRel H.adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter fun u => H.undirAdj v u).card

/-- Average out-degree `d_out = |E(H)| / |V|`. -/
noncomputable def avgOutDeg (H : OrientedGraph V) [DecidableRel H.adj] : ℝ :=
  (H.edgeCount : ℝ) / (Fintype.card V : ℝ)

lemma card_le_alphaOn_of_indep (H : OrientedGraph V) [DecidableRel H.adj]
    {S I : Finset V} (hIS : I ⊆ S) (hI : H.IsIndep I) :
    I.card ≤ H.alphaOn S := by
  unfold alphaOn
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIS, hI⟩)

lemma alphaOn_univ (H : OrientedGraph V) [DecidableRel H.adj] :
    H.alphaOn Finset.univ = H.alpha := by
  simp [alphaOn, alpha]

/-- Caro-Wei bound on any induced vertex subset `S`:
`∑ v ∈ S, (1 : ℝ) / (degOn S v + 1) ≤ alphaOn S`. -/
lemma caro_wei_on (H : OrientedGraph V) [DecidableRel H.adj] :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∑ v ∈ S, ((1 : ℝ) / ((H.degOn S v : ℝ) + 1)) ≤ (H.alphaOn S : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard
    by_cases hS : S.Nonempty
    · obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (H.degOn S) hS
      let N : Finset V := S.filter fun u => H.undirAdj v u
      let B : Finset V := insert v N
      let S' : Finset V := S \ B
      have hvN : v ∉ N := by
        simp [N, H.undirAdj_irrefl v]
      have hBS : B ⊆ S := by
        intro u hu
        simp only [B, Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact hvS
        · exact (Finset.mem_filter.mp hu).1
      have hBcard : B.card = H.degOn S v + 1 := by
        simp [B, N, degOn, Finset.card_insert_of_notMem hvN]
      have hS'lt : S'.card < n := by
        have hpos : 0 < B.card := by omega
        have hsub : S'.card = S.card - B.card := Finset.card_sdiff_of_subset hBS
        have hBle : B.card ≤ S.card := Finset.card_le_card hBS
        omega
      have hih := ih S'.card hS'lt S' rfl
      -- Every vertex in S' has degree in S' at most its degree in S
      have hdeg_le : ∀ u ∈ S', H.degOn S' u ≤ H.degOn S u := by
        intro u _
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter, S', Finset.mem_sdiff] at hw ⊢
        exact ⟨hw.1.1, hw.2⟩
      -- Sum over S' is bounded by alphaOn S'
      have hsum_S' :
          ∑ u ∈ S', ((1 : ℝ) / ((H.degOn S u : ℝ) + 1)) ≤ (H.alphaOn S' : ℝ) := by
        refine le_trans ?_ hih
        apply Finset.sum_le_sum
        intro u hu
        have hd : ((H.degOn S' u : ℝ) + 1) ≤ ((H.degOn S u : ℝ) + 1) := by
          have := hdeg_le u hu
          exact_mod_cast Nat.add_le_add_right this 1
        have hpos : (0 : ℝ) < (H.degOn S' u : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hpos hd
      -- Sum over B is at most 1 because every u ∈ B has degOn S u ≥ degOn S v
      have hsum_B :
          ∑ u ∈ B, ((1 : ℝ) / ((H.degOn S u : ℝ) + 1)) ≤ 1 := by
        have hterm : ∀ u ∈ B,
            ((1 : ℝ) / ((H.degOn S u : ℝ) + 1)) ≤ ((1 : ℝ) / ((H.degOn S v : ℝ) + 1)) := by
          intro u hu
          have hd : ((H.degOn S v : ℝ) + 1) ≤ ((H.degOn S u : ℝ) + 1) := by
            have := hvmin u (hBS hu)
            exact_mod_cast Nat.add_le_add_right this 1
          have hpos : (0 : ℝ) < (H.degOn S v : ℝ) + 1 := by positivity
          exact one_div_le_one_div_of_le hpos hd
        calc
          ∑ u ∈ B, ((1 : ℝ) / ((H.degOn S u : ℝ) + 1))
              ≤ ∑ _u ∈ B, ((1 : ℝ) / ((H.degOn S v : ℝ) + 1)) := Finset.sum_le_sum hterm
          _ = (B.card : ℝ) * ((1 : ℝ) / ((H.degOn S v : ℝ) + 1)) := by simp
          _ = 1 := by
              rw [hBcard]
              push_cast
              have hne : ((H.degOn S v : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
      -- alphaOn S' + 1 ≤ alphaOn S
      have halpha : H.alphaOn S' + 1 ≤ H.alphaOn S := by
        have hne : (S'.powerset.filter fun I => H.IsIndep I).Nonempty := by
          refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
          intro u hu; exact absurd hu (Finset.notMem_empty u)
        obtain ⟨I, hImem, hImax⟩ :=
          Finset.exists_mem_eq_sup (S'.powerset.filter fun I => H.IsIndep I) hne Finset.card
        have hIS' : I ⊆ S' := Finset.mem_powerset.mp (Finset.mem_filter.mp hImem).1
        have hIind : H.IsIndep I := (Finset.mem_filter.mp hImem).2
        have hvI : v ∉ I := by
          intro hv
          have := hIS' hv
          simp [S', B] at this
        have hIins_sub : insert v I ⊆ S := by
          intro u hu
          simp only [Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact hvS
          · exact (Finset.mem_sdiff.mp (hIS' hu)).1
        have hIins_ind : H.IsIndep (insert v I) := by
          intro x hx y hy
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact H.loopless _
          · intro hadj
            have hyS' := hIS' hy
            simp only [S', Finset.mem_sdiff, B, Finset.mem_insert, N, Finset.mem_filter,
              not_or, not_and] at hyS'
            exact hyS'.2.2 hyS'.1 (Or.inl hadj)
          · intro hadj
            have hxS' := hIS' hx
            simp only [S', Finset.mem_sdiff, B, Finset.mem_insert, N, Finset.mem_filter,
              not_or, not_and] at hxS'
            exact hxS'.2.2 hxS'.1 (Or.inr hadj)
          · exact hIind x hx y hy
        have hle := H.card_le_alphaOn_of_indep hIins_sub hIins_ind
        rw [Finset.card_insert_of_notMem hvI] at hle
        rw [alphaOn, hImax]
        exact hle
      have hpart : ∑ u ∈ S, ((1 : ℝ) / ((H.degOn S u : ℝ) + 1)) =
          ∑ u ∈ S', ((1 : ℝ) / ((H.degOn S u : ℝ) + 1)) +
          ∑ u ∈ B, ((1 : ℝ) / ((H.degOn S u : ℝ) + 1)) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hBS]
      have halpha_r : (H.alphaOn S' : ℝ) + 1 ≤ (H.alphaOn S : ℝ) := by
        exact_mod_cast halpha
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp

/-- Handshaking identity for the underlying undirected graph of an oriented graph:
`∑ v, degOn univ v = 2 * edgeCount H`. -/
lemma sum_degOn_univ (H : OrientedGraph V) [DecidableRel H.adj] :
    ∑ v : V, H.degOn Finset.univ v = 2 * H.edgeCount := by
  have h1 : ∀ v : V,
      H.degOn Finset.univ v =
        (Finset.univ.filter fun u : V => H.adj v u).card +
        (Finset.univ.filter fun u : V => H.adj u v).card := by
    intro v
    unfold degOn
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      rfl
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact H.asymm v u (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
  simp_rw [h1, Finset.sum_add_distrib]
  have hout :
      ∑ v : V, (Finset.univ.filter fun u : V => H.adj v u).card = H.edgeCount := by
    unfold edgeCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hprod :
        (∑ p : V × V, if H.adj p.1 p.2 then 1 else 0) =
          ∑ v : V, ∑ u : V, if H.adj v u then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    congr 1
    ext v
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hin :
      ∑ v : V, (Finset.univ.filter fun u : V => H.adj u v).card = H.edgeCount := by
    unfold edgeCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hprod :
        (∑ p : V × V, if H.adj p.1 p.2 then 1 else 0) =
          ∑ u : V, ∑ v : V, if H.adj u v then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, Finset.sum_comm]
    congr 1
    ext v
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  omega

/-- Elementary Cauchy-Schwarz in the form `(∑ 1)^2 ≤ (∑ a_i) * (∑ 1 / a_i)` for positive `a_i`. -/
private lemma card_sq_le_sum_mul_sum_inv {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) :
    ((s.card : ℝ) ^ 2) ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, (1 : ℝ) / a i) := by
  have hnonneg :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i / a j + a j / a i - 2) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    have hai : 0 < a i := ha i hi
    have haj : 0 < a j := ha j hj
    have hsq : 0 ≤ (a i - a j) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (a i - a j) ^ 2 / (a i * a j) := div_nonneg hsq (mul_pos hai haj).le
    have heq : a i / a j + a j / a i - 2 = (a i - a j) ^ 2 / (a i * a j) := by
      field_simp [hai.ne', haj.ne']
      ring
    linarith
  have hsum_eq :
      ∑ i ∈ s, ∑ j ∈ s, (a i / a j + a j / a i - 2) =
        2 * ((∑ i ∈ s, a i) * (∑ j ∈ s, (1 : ℝ) / a j) - (s.card : ℝ) ^ 2) := by
    have h1 :
        ∑ i ∈ s, ∑ j ∈ s, (a i / a j) = (∑ i ∈ s, a i) * (∑ j ∈ s, (1 : ℝ) / a j) := by
      rw [Finset.sum_mul]
      congr 1
      ext i
      rw [Finset.mul_sum]
      congr 1
      ext j
      ring
    have h2 :
        ∑ i ∈ s, ∑ j ∈ s, (a j / a i) = (∑ i ∈ s, a i) * (∑ j ∈ s, (1 : ℝ) / a j) := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : ∑ _i ∈ s, ∑ _j ∈ s, (2 : ℝ) = 2 * (s.card : ℝ) ^ 2 := by
      simp [sq]
      ring
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  linarith

/-- Exact `ℕ` Turán oriented-graph conservation:
`α(H) * (2 * |E(H)| + |V|) ≥ |V|^2`. -/
theorem turan_conservation_nat (H : OrientedGraph V) [DecidableRel H.adj] :
    (Fintype.card V) ^ 2 ≤ H.alpha * (2 * H.edgeCount + Fintype.card V) := by
  have hcw :
      ∑ v : V, ((1 : ℝ) / ((H.degOn Finset.univ v : ℝ) + 1)) ≤ (H.alpha : ℝ) := by
    rw [← H.alphaOn_univ]
    exact H.caro_wei_on (Fintype.card V) Finset.univ Finset.card_univ
  have hcs := card_sq_le_sum_mul_sum_inv (Finset.univ : Finset V)
    (fun v => (H.degOn Finset.univ v : ℝ) + 1) (fun v _ => by positivity)
  have hdeg_sum :
      ∑ v : V, ((H.degOn Finset.univ v : ℝ) + 1) =
        (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hs := H.sum_degOn_univ
    have hs_r : (∑ v : V, (H.degOn Finset.univ v : ℝ)) = 2 * (H.edgeCount : ℝ) := by
      have hcast : ((∑ v : V, H.degOn Finset.univ v : ℕ) : ℝ) = ((2 * H.edgeCount : ℕ) : ℝ) :=
        congrArg Nat.cast hs
      simpa [Nat.cast_sum, Nat.cast_mul] using hcast
    linarith
  have hsum_nonneg : 0 ≤ (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) := by positivity
  have hreal :
      ((Fintype.card V : ℝ) ^ 2) ≤
        (H.alpha : ℝ) * (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) := by
    calc
      ((Fintype.card V : ℝ) ^ 2)
          = ((Finset.univ : Finset V).card : ℝ) ^ 2 := by rw [Finset.card_univ]
      _ ≤ (∑ v : V, ((H.degOn Finset.univ v : ℝ) + 1)) *
            (∑ v : V, ((1 : ℝ) / ((H.degOn Finset.univ v : ℝ) + 1))) := hcs
      _ = (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) *
            (∑ v : V, ((1 : ℝ) / ((H.degOn Finset.univ v : ℝ) + 1))) := by rw [hdeg_sum]
      _ ≤ (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) * (H.alpha : ℝ) :=
            mul_le_mul_of_nonneg_left hcw hsum_nonneg
      _ = (H.alpha : ℝ) * (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) := by ring
  exact_mod_cast hreal

/-- Real-valued Turán oriented-graph conservation corollary for `G = |V| > 0`:
`α(H) * (d_out / G) ≥ 1 / 2 - α(H) / (2 * G)`. -/
theorem turan_conservation_real (H : OrientedGraph V) [DecidableRel H.adj]
    (hG : 0 < Fintype.card V) :
    (1 : ℝ) / 2 - (H.alpha : ℝ) / (2 * (Fintype.card V : ℝ)) ≤
      (H.alpha : ℝ) * (H.avgOutDeg / (Fintype.card V : ℝ)) := by
  have hnat : ((Fintype.card V : ℝ) ^ 2) ≤
      (H.alpha : ℝ) * (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) := by
    exact_mod_cast H.turan_conservation_nat
  have hGr : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hG
  have hden : (0 : ℝ) < 2 * (Fintype.card V : ℝ) ^ 2 := by positivity
  rw [avgOutDeg]
  have hdiff :
      (H.alpha : ℝ) * (((H.edgeCount : ℝ) / (Fintype.card V : ℝ)) / (Fintype.card V : ℝ)) -
        ((1 : ℝ) / 2 - (H.alpha : ℝ) / (2 * (Fintype.card V : ℝ))) =
        ((H.alpha : ℝ) * (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) -
          (Fintype.card V : ℝ) ^ 2) / (2 * (Fintype.card V : ℝ) ^ 2) := by
    field_simp [hGr.ne']
    ring
  have hnum : 0 ≤ (H.alpha : ℝ) * (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) -
      (Fintype.card V : ℝ) ^ 2 := by linarith
  have hge : 0 ≤ ((H.alpha : ℝ) * (2 * (H.edgeCount : ℝ) + (Fintype.card V : ℝ)) -
      (Fintype.card V : ℝ) ^ 2) / (2 * (Fintype.card V : ℝ) ^ 2) :=
    div_nonneg hnum hden.le
  linarith

end OrientedGraph

end Sublemma.Combinatorics
