module

public import Mathlib.Combinatorics.Additive.ETransform
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Group

@[expose] public section

namespace Sublemma.Combinatorics.ScherkKemperman

open Finset MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

private lemma good_subsets {p : Finset G × Finset G}
    (hp : 1 ∈ p.1 ∧ 1 ∈ p.2 ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, a * b = 1 → a = 1) :
    p.1 ⊆ p.1 * p.2 ∧ p.2 ⊆ p.1 * p.2 := by
  constructor
  · intro a ha
    simpa only [mul_one] using mul_mem_mul ha hp.2.1
  · intro b hb
    simpa only [one_mul] using mul_mem_mul hp.1 hb

private lemma good_left {A B : Finset G}
    (h : 1 ∈ A ∧ 1 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1)
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) (hx : x ≠ 1) :
    1 ∈ (mulETransformLeft x⁻¹ (A, B)).1 ∧
      1 ∈ (mulETransformLeft x⁻¹ (A, B)).2 ∧
      ∀ a ∈ (mulETransformLeft x⁻¹ (A, B)).1,
        ∀ b ∈ (mulETransformLeft x⁻¹ (A, B)).2, a * b = 1 → a = 1 := by
  have hA : 1 ∈ A := h.1
  have hB : 1 ∈ B := h.2.1
  change 1 ∈ A ∩ op x⁻¹ • A ∧ 1 ∈ B ∪ x⁻¹⁻¹ • B ∧ _
  refine ⟨mem_inter.mpr ⟨hA, ?_⟩, mem_union_left _ hB, ?_⟩
  · exact mem_smul_finset.mpr ⟨x, hxA, by simp⟩
  · intro a ha b hb hab
    obtain ⟨haA, haT⟩ := mem_inter.mp ha
    rcases mem_union.mp hb with hbB | hbT
    · exact h.2.2 a haA b hbB hab
    · obtain ⟨c, hcB, he⟩ := mem_smul_finset.mp hbT
      have hac : a * (x * c) = 1 := by simpa [← he] using hab
      obtain ⟨d, hdA, hda⟩ := mem_smul_finset.mp haT
      have haxA : a * x ∈ A := by simpa [← hda] using hdA
      have hax : a * x = 1 := h.2.2 (a * x) haxA c hcB (by simpa [mul_assoc] using hac)
      have ha1 : a = 1 := h.2.2 a haA x hxB hax
      exact (hx (by simpa [ha1] using hax)).elim

private lemma good_right {A B : Finset G}
    (h : 1 ∈ A ∧ 1 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1)
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) (hx : x ≠ 1) :
    1 ∈ (mulETransformRight x (A, B)).1 ∧
      1 ∈ (mulETransformRight x (A, B)).2 ∧
      ∀ a ∈ (mulETransformRight x (A, B)).1,
        ∀ b ∈ (mulETransformRight x (A, B)).2, a * b = 1 → a = 1 := by
  have hA : 1 ∈ A := h.1
  have hB : 1 ∈ B := h.2.1
  change 1 ∈ A ∪ op x • A ∧ 1 ∈ B ∩ x⁻¹ • B ∧ _
  refine ⟨mem_union_left _ hA, mem_inter.mpr ⟨hB, ?_⟩, ?_⟩
  · exact mem_smul_finset.mpr ⟨x, hxB, by simp⟩
  · intro a ha b hb hab
    obtain ⟨hbB, hbT⟩ := mem_inter.mp hb
    rcases mem_union.mp ha with haA | haT
    · exact h.2.2 a haA b hbB hab
    · obtain ⟨c, hcA, hca⟩ := mem_smul_finset.mp haT
      obtain ⟨d, hdB, hdb⟩ := mem_smul_finset.mp hbT
      have hxbB : x * b ∈ B := by simpa [← hdb] using hdB
      have hc : c * (x * b) = 1 := by simpa [← hca, mul_assoc] using hab
      have hc1 : c = 1 := h.2.2 c hcA (x * b) hxbB hc
      have hxb : x * b = 1 := by simpa [hc1] using hc
      exact (hx (h.2.2 x hxA b hbB hxb)).elim

private lemma transform_cards (A B : Finset G) (x : G) :
    (mulETransformLeft x⁻¹ (A, B)).1.card +
      (mulETransformLeft x⁻¹ (A, B)).2.card +
      ((mulETransformRight x (A, B)).1.card +
        (mulETransformRight x (A, B)).2.card) =
      A.card + B.card + (A.card + B.card) := by
  have ha : (A ∩ op x⁻¹ • A).card = (A ∩ op x • A).card := by
    rw [← card_smul_finset (op x) (A ∩ op x⁻¹ • A), smul_finset_inter]
    simp only [op_inv, smul_inv_smul, inter_comm]
  have hb : (B ∩ x⁻¹ • B).card = (B ∩ x • B).card := by
    rw [← card_smul_finset x (B ∩ x⁻¹ • B), smul_finset_inter, smul_inv_smul,
      inter_comm]
  change (A ∩ op x⁻¹ • A).card + (B ∪ x⁻¹⁻¹ • B).card +
    ((A ∪ op x • A).card + (B ∩ x⁻¹ • B).card) = _
  rw [inv_inv, ha, hb, add_add_add_comm, card_inter_add_card_union,
    card_union_add_card_inter, card_smul_finset, card_smul_finset]
  omega

private lemma left_card_lt {A B : Finset G}
    (h : 1 ∈ A ∧ 1 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1)
    {x : G} (hxB : x ∈ B) (hx : x ≠ 1) :
    (mulETransformLeft x⁻¹ (A, B)).1.card < A.card := by
  change (A ∩ op x⁻¹ • A).card < A.card
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
  intro he
  have hsub : A ⊆ op x⁻¹ • A := he.symm.subset.trans inter_subset_right
  have hEq : A = op x⁻¹ • A := eq_of_subset_of_card_le hsub (by simp)
  have hxi : x⁻¹ ∈ A := by
    rw [hEq]
    exact mem_smul_finset.mpr ⟨1, h.1, by simp⟩
  have hi1 : x⁻¹ = 1 := h.2.2 _ hxi x hxB (inv_mul_cancel x)
  exact hx (inv_eq_one.mp hi1)

/-- **Scherk–Kemperman (identity form).** If `1 ∈ A`, `1 ∈ B`, and `1` has a unique representation
in `A * B`, then `|A| + |B| ≤ |A * B| + 1`. Holds in any group `G` (possibly infinite or
non-abelian). -/
theorem card_mul_ge_of_unique_one (A B : Finset G) (hA : 1 ∈ A) (hB : 1 ∈ B)
    (hu : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  classical
  let C := A * B
  let F : Finset (Finset G × Finset G) :=
    (C.powerset ×ˢ C.powerset).filter fun p =>
      (1 ∈ p.1 ∧ 1 ∈ p.2 ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, a * b = 1 → a = 1) ∧
        p.1 * p.2 ⊆ C
  have memF (p : Finset G × Finset G) :
      p ∈ F ↔
        (1 ∈ p.1 ∧ 1 ∈ p.2 ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, a * b = 1 → a = 1) ∧
          p.1 * p.2 ⊆ C := by
    constructor
    · intro hp
      exact (mem_filter.mp hp).2
    · intro hp
      have hs := good_subsets hp.1
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powerset.mpr (hs.1.trans hp.2), mem_powerset.mpr (hs.2.trans hp.2)⟩, hp⟩
  have hAB : (A, B) ∈ F := (memF (A, B)).mpr ⟨⟨hA, hB, hu⟩, Subset.rfl⟩
  obtain ⟨p, hpF, hpmax⟩ :=
    exists_max_image F (fun p => p.1.card + p.2.card) ⟨(A, B), hAB⟩
  let M := F.filter fun q => q.1.card + q.2.card = p.1.card + p.2.card
  have hpM : p ∈ M := mem_filter.mpr ⟨hpF, rfl⟩
  obtain ⟨q, hqM, hqmin⟩ := exists_min_image M (fun q => q.1.card) ⟨p, hpM⟩
  obtain ⟨hqF, hqsum⟩ := mem_filter.mp hqM
  obtain ⟨hqgood, hqC⟩ := (memF q).mp hqF
  have hmax (r : Finset G × Finset G)
      (hr : 1 ∈ r.1 ∧ 1 ∈ r.2 ∧ ∀ a ∈ r.1, ∀ b ∈ r.2, a * b = 1 → a = 1)
      (hrC : r.1 * r.2 ⊆ C) :
      r.1.card + r.2.card ≤ q.1.card + q.2.card := by
    rw [hqsum]
    exact hpmax r ((memF r).mpr ⟨hr, hrC⟩)
  have hstart : A.card + B.card ≤ q.1.card + q.2.card :=
    hmax (A, B) ⟨hA, hB, hu⟩ Subset.rfl
  by_cases hinter : q.1 ∩ q.2 ⊆ {1}
  · have hi : (q.1 ∩ q.2).card ≤ 1 := by simpa using card_le_card hinter
    have hsub := good_subsets hqgood
    have hunion : q.1 ∪ q.2 ⊆ C :=
      union_subset (hsub.1.trans hqC) (hsub.2.trans hqC)
    have huc := card_le_card hunion
    have hsum := card_union_add_card_inter q.1 q.2
    change A.card + B.card ≤ C.card + 1
    omega
  · obtain ⟨x, hxi, hxn⟩ := Finset.not_subset.mp hinter
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hxi
    have hx : x ≠ 1 := by simpa only [mem_singleton] using hxn
    let L := mulETransformLeft x⁻¹ q
    let R := mulETransformRight x q
    have hL : 1 ∈ L.1 ∧ 1 ∈ L.2 ∧ ∀ a ∈ L.1, ∀ b ∈ L.2, a * b = 1 → a = 1 :=
      good_left hqgood hxA hxB hx
    have hR : 1 ∈ R.1 ∧ 1 ∈ R.2 ∧ ∀ a ∈ R.1, ∀ b ∈ R.2, a * b = 1 → a = 1 :=
      good_right hqgood hxA hxB hx
    have hLC : L.1 * L.2 ⊆ C :=
      (mulETransformLeft.fst_mul_snd_subset x⁻¹ q).trans hqC
    have hRC : R.1 * R.2 ⊆ C :=
      (mulETransformRight.fst_mul_snd_subset x q).trans hqC
    have hLt := hmax L hL hLC
    have hRt := hmax R hR hRC
    have hcards : L.1.card + L.2.card + (R.1.card + R.2.card) =
        q.1.card + q.2.card + (q.1.card + q.2.card) :=
      transform_cards q.1 q.2 x
    have hLsum : L.1.card + L.2.card = q.1.card + q.2.card := by omega
    have hLM : L ∈ M := mem_filter.mpr
      ⟨(memF L).mpr ⟨hL, hLC⟩, hLsum.trans hqsum⟩
    have hmin := hqmin L hLM
    have hlt : L.1.card < q.1.card := left_card_lt hqgood hxB hx
    omega

/-- **Scherk–Kemperman (general unique-product form).** If some `a₀ ∈ A` and `b₀ ∈ B` give a
unique representation of `a₀ * b₀` in `A * B`, then `|A| + |B| ≤ |A * B| + 1`. -/
theorem card_mul_ge_of_unique_rep (A B : Finset G) {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (hu : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀) :
    A.card + B.card ≤ (A * B).card + 1 := by
  let A' : Finset G := a₀⁻¹ • A
  let B' : Finset G := op b₀⁻¹ • B
  have h1A' : 1 ∈ A' := mem_smul_finset.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩
  have h1B' : 1 ∈ B' := mem_smul_finset.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩
  have hu' : ∀ a ∈ A', ∀ b ∈ B', a * b = 1 → a = 1 := by
    intro a ha b hb hab
    obtain ⟨x, hxA, rfl⟩ := mem_smul_finset.mp ha
    obtain ⟨y, hyB, rfl⟩ := mem_smul_finset.mp hb
    have hxy : x * y = a₀ * b₀ := by
      have h1 : a₀⁻¹ * (x * y) * b₀⁻¹ = 1 := by simpa [mul_assoc] using hab
      calc x * y = a₀ * (a₀⁻¹ * (x * y) * b₀⁻¹) * b₀ := by group
        _ = a₀ * 1 * b₀ := by rw [h1]
        _ = a₀ * b₀ := by rw [mul_one]
    have hxa : x = a₀ := hu x hxA y hyB hxy
    simp [hxa]
  have hcard := card_mul_ge_of_unique_one A' B' h1A' h1B' hu'
  have hmul : A' * B' = a₀⁻¹ • (op b₀⁻¹ • (A * B)) := by
    ext z
    simp only [A', B', mem_mul, mem_smul_finset, smul_eq_mul, op_smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨x * y * b₀⁻¹, ⟨x * y, ⟨x, hx, y, hy, rfl⟩, rfl⟩, ?_⟩
      group
    · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨a₀⁻¹ * x, ⟨x, hx, rfl⟩, y * b₀⁻¹, ⟨y, hy, rfl⟩, ?_⟩
      group
  rw [hmul, card_smul_finset, card_smul_finset] at hcard
  simpa [A', B', card_smul_finset] using hcard

end Sublemma.Combinatorics.ScherkKemperman
