module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Sublemma.Combinatorics.BooleanSensitivity

open scoped BigOperators

section General

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Flip coordinate `i` of a Boolean vector `x`. -/
def flip (x : I → Bool) (i : I) : I → Bool :=
  Function.update x i (!x i)

/-- Flip every coordinate in a block `B ⊆ I`. -/
def flipBlock (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !x i else x i

omit [Fintype I] in
lemma flip_flip (x : I → Bool) (i : I) : flip (flip x i) i = x := by
  funext j
  unfold flip
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update, h]

omit [Fintype I] in
lemma flip_eq_flipBlock_singleton (x : I → Bool) (i : I) :
    flip x i = flipBlock x {i} := by
  funext j
  unfold flip flipBlock
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update, h]

omit [Fintype I] in
lemma flipBlock_empty (x : I → Bool) : flipBlock x ∅ = x := by
  funext j
  simp [flipBlock]

omit [Fintype I] in
lemma flip_flipBlock_mem {x : I → Bool} {B : Finset I} {i : I} (hi : i ∈ B) :
    flip (flipBlock x B) i = flipBlock x (B.erase i) := by
  funext j
  unfold flip flipBlock
  by_cases h : j = i
  · subst h
    simp [hi]
  · simp [Function.update, h]

/-- Hamming weight of `x : I → Bool`. -/
def weight (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- Coordinatewise partial order `y ≤ x` on Boolean vectors. -/
def coordLe (y x : I → Bool) : Prop :=
  ∀ i, y i = true → x i = true

/-- Strict coordinatewise order `y < x`. -/
def coordLt (y x : I → Bool) : Prop :=
  coordLe y x ∧ y ≠ x

/-- Local sensitivity `s(f, x)`. -/
def localSens (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x i) ≠ f x).card

/-- Global sensitivity `s(f) = sup_x s(f, x)`. -/
def sens (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (localSens f)

/-- Value-restricted sensitivity `s_v(f) = sup_{x : f x = v} s(f, x)` (`0` if empty). -/
def valSens (f : (I → Bool) → Bool) (v : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = v).sup (localSens f)

/-- Valid pairwise-disjoint family of nonempty sensitive blocks at `x`. -/
def IsSensitiveBlockFamily (f : (I → Bool) → Bool) (x : I → Bool)
    (blocks : Finset (Finset I)) : Prop :=
  (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
    (∀ B ∈ blocks, B.Nonempty ∧ f (flipBlock x B) ≠ f x)

instance (f : (I → Bool) → Bool) (x : I → Bool) (blocks : Finset (Finset I)) :
    Decidable (IsSensitiveBlockFamily f x blocks) := by
  unfold IsSensitiveBlockFamily
  infer_instance

/-- Local block sensitivity `bs(f, x)`. -/
def localBlockSens (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter (IsSensitiveBlockFamily f x)).sup Finset.card

/-- Global block sensitivity `bs(f)`. -/
def blockSens (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (localBlockSens f)

lemma card_le_localBlockSens {f : (I → Bool) → Bool} {x : I → Bool}
    {blocks : Finset (Finset I)} (h : IsSensitiveBlockFamily f x blocks) :
    blocks.card ≤ localBlockSens f x := by
  unfold localBlockSens
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

lemma localSens_le_localBlockSens (f : (I → Bool) → Bool) (x : I → Bool) :
    localSens f x ≤ localBlockSens f x := by
  let S := Finset.univ.filter fun i : I => f (flip x i) ≠ f x
  let blocks : Finset (Finset I) := S.image (fun i => ({i} : Finset I))
  have hfam : IsSensitiveBlockFamily f x blocks := by
    refine ⟨?_, ?_⟩
    · intro A hA B hB hne
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact Finset.disjoint_singleton.mpr hij
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
      refine ⟨Finset.singleton_nonempty i, ?_⟩
      rw [← flip_eq_flipBlock_singleton]
      exact (Finset.mem_filter.mp hi).2
  have hcard : blocks.card = S.card := by
    apply Finset.card_image_of_injective
    intro i j h
    exact Finset.singleton_injective h
  calc
    localSens f x = S.card := rfl
    _ = blocks.card := hcard.symm
    _ ≤ localBlockSens f x := card_le_localBlockSens hfam

/-- Feasibility of a fractional block weight `w : Finset I → ℝ` at `(f, x)`. -/
def IsFeasibleBlockWeight (f : (I → Bool) → Bool) (x : I → Bool)
    (w : Finset I → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧
    (∀ B, w B ≠ 0 → B.Nonempty ∧ f (flipBlock x B) ≠ f x) ∧
    (∀ i : I, ∑ B ∈ Finset.univ.filter (fun B : Finset I => i ∈ B), w B ≤ 1)

/-- Local fractional block sensitivity `fbs(f, x)`. -/
noncomputable def localFbs (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  sSup { r : ℝ | ∃ w, IsFeasibleBlockWeight f x w ∧ r = ∑ B : Finset I, w B }

/-- Global fractional block sensitivity `fbs(f)`. -/
noncomputable def fbs (f : (I → Bool) → Bool) : ℝ :=
  sSup { r : ℝ | ∃ x : I → Bool, r = localFbs f x }

lemma feasibleBlockWeight_zero (f : (I → Bool) → Bool) (x : I → Bool) :
    IsFeasibleBlockWeight f x (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, fun _ h => absurd rfl h, fun _ => by simp⟩

lemma feasibleBlockWeight_sum_le_card {f : (I → Bool) → Bool} {x : I → Bool}
    {w : Finset I → ℝ} (hw : IsFeasibleBlockWeight f x w) :
    ∑ B : Finset I, w B ≤ (Fintype.card I : ℝ) := by
  have h1 : ∑ B : Finset I, w B ≤ ∑ B : Finset I, w B * (B.card : ℝ) := by
    apply Finset.sum_le_sum
    intro B _
    by_cases h0 : w B = 0
    · simp [h0]
    · have hne : B.Nonempty := (hw.2.1 B h0).1
      have hcard : (1 : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr hne
      nlinarith [hw.1 B]
  have h2 : ∑ B : Finset I, w B * (B.card : ℝ) =
      ∑ i : I, ∑ B ∈ Finset.univ.filter (fun B : Finset I => i ∈ B), w B := by
    have hrewrite : ∀ B : Finset I,
        w B * (B.card : ℝ) = ∑ i : I, if i ∈ B then w B else 0 := by
      intro B
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have : Finset.univ.filter (fun i : I => i ∈ B) = B := by ext i; simp
      rw [this]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    congr 1
    ext i
    rw [Finset.sum_filter]
  have h3 : ∑ i : I, ∑ B ∈ Finset.univ.filter (fun B : Finset I => i ∈ B), w B ≤
      (Fintype.card I : ℝ) := by
    calc
      ∑ i : I, ∑ B ∈ Finset.univ.filter (fun B : Finset I => i ∈ B), w B
          ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw.2.2 i
      _ = (Fintype.card I : ℝ) := by simp
  linarith

lemma localFbs_bddAbove (f : (I → Bool) → Bool) (x : I → Bool) :
    BddAbove { r : ℝ | ∃ w, IsFeasibleBlockWeight f x w ∧ r = ∑ B : Finset I, w B } := by
  refine ⟨(Fintype.card I : ℝ), ?_⟩
  rintro r ⟨w, hw, rfl⟩
  exact feasibleBlockWeight_sum_le_card hw

lemma localFbs_nonempty (f : (I → Bool) → Bool) (x : I → Bool) :
    { r : ℝ | ∃ w, IsFeasibleBlockWeight f x w ∧ r = ∑ B : Finset I, w B }.Nonempty :=
  ⟨0, fun _ => 0, feasibleBlockWeight_zero f x, by simp⟩

lemma sum_le_localFbs {f : (I → Bool) → Bool} {x : I → Bool}
    {w : Finset I → ℝ} (hw : IsFeasibleBlockWeight f x w) :
    ∑ B : Finset I, w B ≤ localFbs f x :=
  le_csSup (localFbs_bddAbove f x) ⟨w, hw, rfl⟩

lemma localFbs_le_of_forall {f : (I → Bool) → Bool} {x : I → Bool} {c : ℝ}
    (hc : ∀ w, IsFeasibleBlockWeight f x w → ∑ B : Finset I, w B ≤ c) :
    localFbs f x ≤ c := by
  apply csSup_le (localFbs_nonempty f x)
  rintro r ⟨w, hw, rfl⟩
  exact hc w hw

/-- Feasibility of a fractional certificate `u : I → ℝ` at `(f, x)`. -/
def IsFeasibleCertWeight (f : (I → Bool) → Bool) (x : I → Bool) (u : I → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧
    (∀ B : Finset I, f (flipBlock x B) ≠ f x → 1 ≤ ∑ i ∈ B, u i)

/-- Local fractional certificate complexity `FC(f, x)`. -/
noncomputable def localFC (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  sInf { r : ℝ | ∃ u, IsFeasibleCertWeight f x u ∧ r = ∑ i : I, u i }

/-- Global fractional certificate complexity `FC(f)`. -/
noncomputable def FC (f : (I → Bool) → Bool) : ℝ :=
  sSup { r : ℝ | ∃ x : I → Bool, r = localFC f x }

omit [Fintype I] in
lemma feasibleCertWeight_one (f : (I → Bool) → Bool) (x : I → Bool) :
    IsFeasibleCertWeight f x (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  intro B hB
  have hne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [flipBlock_empty] at hB
    exact hB rfl
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.one_le_card.mpr hne

lemma localFC_nonempty (f : (I → Bool) → Bool) (x : I → Bool) :
    { r : ℝ | ∃ u, IsFeasibleCertWeight f x u ∧ r = ∑ i : I, u i }.Nonempty :=
  ⟨∑ _i : I, (1 : ℝ), fun _ => 1, feasibleCertWeight_one f x, rfl⟩

lemma localFC_bddBelow (f : (I → Bool) → Bool) (x : I → Bool) :
    BddBelow { r : ℝ | ∃ u, IsFeasibleCertWeight f x u ∧ r = ∑ i : I, u i } := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  exact Finset.sum_nonneg fun i _ => hu.1 i

lemma localFC_le_sum {f : (I → Bool) → Bool} {x : I → Bool}
    {u : I → ℝ} (hu : IsFeasibleCertWeight f x u) :
    localFC f x ≤ ∑ i : I, u i :=
  csInf_le (localFC_bddBelow f x) ⟨u, hu, rfl⟩

lemma localFC_nonneg (f : (I → Bool) → Bool) (x : I → Bool) :
    0 ≤ localFC f x := by
  apply le_csInf (localFC_nonempty f x)
  rintro r ⟨u, hu, rfl⟩
  exact Finset.sum_nonneg fun i _ => hu.1 i

lemma localFC_le_card (f : (I → Bool) → Bool) (x : I → Bool) :
    localFC f x ≤ (Fintype.card I : ℝ) := by
  calc
    localFC f x ≤ ∑ _i : I, (1 : ℝ) := localFC_le_sum (feasibleCertWeight_one f x)
    _ = (Fintype.card I : ℝ) := by simp

lemma localFC_le_FC (f : (I → Bool) → Bool) (x : I → Bool) :
    localFC f x ≤ FC f := by
  apply le_csSup
  · refine ⟨(Fintype.card I : ℝ), ?_⟩
    rintro r ⟨y, rfl⟩
    exact localFC_le_card f y
  · exact ⟨x, rfl⟩

lemma FC_nonneg (f : (I → Bool) → Bool) : 0 ≤ FC f :=
  le_trans (localFC_nonneg f (fun _ => false)) (localFC_le_FC f (fun _ => false))

/-- Weak LP duality: `localBlockSens f x ≤ localFbs f x`. -/
lemma localBlockSens_le_localFbs (f : (I → Bool) → Bool) (x : I → Bool) :
    (localBlockSens f x : ℝ) ≤ localFbs f x := by
  unfold localBlockSens
  have hne : (Finset.univ.filter (IsSensitiveBlockFamily f x)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨blocks, hmem, hmax⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ.filter (IsSensitiveBlockFamily f x)) hne Finset.card
  rw [hmax]
  have hfam : IsSensitiveBlockFamily f x blocks := (Finset.mem_filter.mp hmem).2
  let w : Finset I → ℝ := fun B => if B ∈ blocks then 1 else 0
  have hw : IsFeasibleBlockWeight f x w := by
    refine ⟨?_, ?_, ?_⟩
    · intro B; dsimp only [w]; split_ifs <;> norm_num
    · intro B hB
      dsimp only [w] at hB
      have hBmem : B ∈ blocks := by
        by_contra h
        simp [h] at hB
      exact hfam.2 B hBmem
    · intro i
      have hsub : (blocks.filter fun B => i ∈ B).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro A hA B hB
        by_contra hneAB
        have hdisj := hfam.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 hneAB
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
      have hsum :
          ∑ B ∈ Finset.univ.filter (fun B : Finset I => i ∈ B), w B =
            ((blocks.filter fun B => i ∈ B).card : ℝ) := by
        dsimp only [w]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 2
        ext B
        simp [and_comm]
      rw [hsum]
      exact_mod_cast hsub
  have hsum : ∑ B : Finset I, w B = (blocks.card : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext B
    simp
  rw [← hsum]
  exact sum_le_localFbs hw

/-- Weak LP duality: `localFbs f x ≤ localFC f x`. -/
lemma localFbs_le_localFC (f : (I → Bool) → Bool) (x : I → Bool) :
    localFbs f x ≤ localFC f x := by
  apply le_csInf (localFC_nonempty f x)
  rintro r ⟨u, hu, rfl⟩
  apply localFbs_le_of_forall
  intro w hw
  have h1 : ∑ B : Finset I, w B ≤ ∑ B : Finset I, w B * ∑ i ∈ B, u i := by
    apply Finset.sum_le_sum
    intro B _
    by_cases h0 : w B = 0
    · simp [h0]
    · have hsens : f (flipBlock x B) ≠ f x := (hw.2.1 B h0).2
      have hge1 : 1 ≤ ∑ i ∈ B, u i := hu.2 B hsens
      nlinarith [hw.1 B]
  have h2 : ∑ B : Finset I, w B * ∑ i ∈ B, u i =
      ∑ i : I, u i * ∑ B ∈ Finset.univ.filter (fun B : Finset I => i ∈ B), w B := by
    have hinner : ∀ B : Finset I,
        w B * ∑ i ∈ B, u i = ∑ i : I, if i ∈ B then w B * u i else 0 := by
      intro B
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext i
      simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    congr 1
    ext i
    rw [Finset.mul_sum, Finset.sum_filter]
    congr 1
    ext B
    split_ifs <;> ring
  have h3 : ∑ i : I, u i * ∑ B ∈ Finset.univ.filter (fun B : Finset I => i ∈ B), w B ≤
      ∑ i : I, u i := by
    apply Finset.sum_le_sum
    intro i _
    have := hw.2.2 i
    nlinarith [hu.1 i]
  linarith

/-- Global weak duality: `bs(f) ≤ FC(f)`. -/
theorem blockSens_le_FC (f : (I → Bool) → Bool) :
    (blockSens f : ℝ) ≤ FC f := by
  unfold blockSens
  have hne : (Finset.univ : Finset (I → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x, _, hmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (I → Bool)) hne (localBlockSens f)
  rw [hmax]
  exact le_trans (localBlockSens_le_localFbs f x)
    (le_trans (localFbs_le_localFC f x) (localFC_le_FC f x))

/-- Whether `S` is a certificate for `f` at `x`. -/
def IsCertificate (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) : Prop :=
  ∀ y : I → Bool, (∀ i ∈ S, y i = x i) → f y = f x

instance (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) :
    Decidable (IsCertificate f x S) := by
  unfold IsCertificate
  infer_instance

omit [DecidableEq I] in
lemma isCertificate_univ (f : (I → Bool) → Bool) (x : I → Bool) :
    IsCertificate f x Finset.univ := by
  intro y hy
  have hyx : y = x := funext fun i => hy i (Finset.mem_univ i)
  rw [hyx]

/-- Local certificate complexity `C(f, x)`. -/
def localCert (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter (IsCertificate f x)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertificate_univ f x⟩⟩
    Finset.card

lemma localCert_le_card {f : (I → Bool) → Bool} {x : I → Bool} {S : Finset I}
    (hS : IsCertificate f x S) :
    localCert f x ≤ S.card := by
  unfold localCert
  exact Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

end General

/-! ### 1. Flip-Reversal Conservation (Shared-Wire Bijection) -/

section FlipReversal

variable {n : ℕ}

/-- Flip-reversal conservation equivalence for two Boolean functions `fA, fB` at `(x, i)`. -/
theorem flip_reversal_iff (fA fB : (Fin n → Bool) → Bool) (x : Fin n → Bool) (i : Fin n) :
    (fA x = true ∧ fB x = true ∧ fA (flip x i) = false ∧ fB (flip x i) = false) ↔
      (fA (flip x i) = false ∧ fB (flip x i) = false ∧
        fA (flip (flip x i) i) = true ∧ fB (flip (flip x i) i) = true) := by
  rw [flip_flip]
  tauto

/-- Shared `1 → 0` sensitive pairs `(x, i)`. -/
def sharedOneToZero (fA fB : (Fin n → Bool) → Bool) : Finset ((Fin n → Bool) × Fin n) :=
  Finset.univ.filter fun p =>
    fA p.1 = true ∧ fB p.1 = true ∧ fA (flip p.1 p.2) = false ∧ fB (flip p.1 p.2) = false

/-- Shared `0 → 1` sensitive pairs `(y, i)`. -/
def sharedZeroToOne (fA fB : (Fin n → Bool) → Bool) : Finset ((Fin n → Bool) × Fin n) :=
  Finset.univ.filter fun p =>
    fA p.1 = false ∧ fB p.1 = false ∧ fA (flip p.1 p.2) = true ∧ fB (flip p.1 p.2) = true

/-- The involution `(x, i) ↦ (flip x i, i)` induces an explicit bijection between shared
`1 → 0` and shared `0 → 1` sensitive pairs. -/
def sharedWireEquiv (fA fB : (Fin n → Bool) → Bool) :
    { p // p ∈ sharedOneToZero fA fB } ≃ { p // p ∈ sharedZeroToOne fA fB } where
  toFun := fun ⟨⟨x, i⟩, hp⟩ =>
    ⟨(flip x i, i), by
      simp only [sharedOneToZero, sharedZeroToOne, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      exact (flip_reversal_iff fA fB x i).mp hp⟩
  invFun := fun ⟨⟨y, i⟩, hp⟩ =>
    ⟨(flip y i, i), by
      simp only [sharedOneToZero, sharedZeroToOne, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      rw [flip_flip]
      exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩⟩
  left_inv := fun ⟨⟨x, i⟩, _⟩ => by
    apply Subtype.ext
    simp [flip_flip]
  right_inv := fun ⟨⟨y, i⟩, _⟩ => by
    apply Subtype.ext
    simp [flip_flip]

/-- Shared `1 → 0` and shared `0 → 1` sensitive pairs have equal cardinality. -/
theorem card_sharedOneToZero_eq_sharedZeroToOne (fA fB : (Fin n → Bool) → Bool) :
    (sharedOneToZero fA fB).card = (sharedZeroToOne fA fB).card := by
  have := Fintype.card_congr (sharedWireEquiv fA fB)
  simpa using this

end FlipReversal

/-! ### 2. Minimal-ON-Point Sensitivity Wall -/

section MinimalOnPoint

variable {k : ℕ}

/-- Every coordinatewise-minimal `1`-input `x` of `f` (with `f 0 = false` and `s(f, 0) = 0`)
has Hamming weight at least `2` and local sensitivity at least its Hamming weight. -/
theorem minimal_on_point_sensitivity_wall (f : (Fin k → Bool) → Bool)
    (hf0 : f (fun _ => false) = false)
    (hs0 : localSens f (fun _ => false) = 0)
    (x : Fin k → Bool) (hfx : f x = true)
    (hmin : ∀ y : Fin k → Bool, coordLt y x → f y = false) :
    2 ≤ weight x ∧ weight x ≤ localSens f x := by
  have hsens_ge : weight x ≤ localSens f x := by
    unfold weight localSens
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlt : coordLt (flip x i) x := by
      refine ⟨?_, ?_⟩
      · intro j hj
        unfold flip at hj
        by_cases hji : j = i
        · subst hji; simp [hi] at hj
        · simpa [Function.update, hji] using hj
      · intro heq
        have := congrFun heq i
        simp [flip, hi] at this
    rw [hmin (flip x i) hlt, hfx]
    decide
  have hwt_ne0 : weight x ≠ 0 := by
    intro h0
    have hzero : x = fun _ => false := by
      funext i
      by_contra hne
      have ht : x i = true := by cases hx : x i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k => x j = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      have hpos : 0 < weight x := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    rw [hzero, hf0] at hfx
    exact Bool.false_ne_true hfx
  have hwt_ne1 : weight x ≠ 1 := by
    intro h1
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
    have hxi : x i = true := by
      have : i ∈ Finset.univ.filter (fun j : Fin k => x j = true) := by rw [hi_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hx_eq : x = flip (fun _ => false) i := by
      funext j
      unfold flip
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp only [Function.update, hji, ↓reduceDIte]
        by_contra hne
        have ht : x j = true := by cases hxj : x j <;> simp_all
        have hjmem : j ∈ Finset.univ.filter (fun l : Fin k => x l = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        rw [hi_eq, Finset.mem_singleton] at hjmem
        exact hji hjmem
    have hisens : i ∈ Finset.univ.filter (fun j : Fin k => f (flip (fun _ => false) j) ≠ f (fun _ => false)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hx_eq, hfx, hf0]
      decide
    have hpos : 0 < localSens f (fun _ => false) := Finset.card_pos.mpr ⟨i, hisens⟩
    omega
  exact ⟨by omega, hsens_ge⟩

end MinimalOnPoint

/-! ### 3. Cyclic Exact Fractional Block Sensitivity Identity -/

section CyclicFbs

/-- Minimum Hamming weight among all `1`-inputs of `f`, given `∃ x, f x = true`. -/
def minOnWeight {n : ℕ} (f : (Fin n → Bool) → Bool) (hex : ∃ x, f x = true) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool => f x = true).inf'
    (let ⟨x, hx⟩ := hex; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
    weight

/-- Cyclic exact fractional block sensitivity identity:
For any `ℤ_n`-cyclically invariant `f : (Fin n → Bool) → Bool` with `f 0 = false` and
`∃ x, f x = true`, `localFbs f 0 = n / w_min`. -/
theorem cyclic_localFbs_zero {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hcyc : ∀ (k : Fin n) (x : Fin n → Bool), f (fun i => x (i + k)) = f x)
    (hf0 : f (fun _ => false) = false)
    (hex : ∃ x, f x = true) :
    localFbs f (fun _ => false) = (n : ℝ) / (minOnWeight f hex : ℝ) := by
  let S1 := Finset.univ.filter fun x : Fin n → Bool => f x = true
  have hS1_ne : S1.Nonempty := by
    rcases hex with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  set wMin := minOnWeight f hex
  obtain ⟨x0, hx0_mem, hx0_wt⟩ := Finset.exists_mem_eq_inf' hS1_ne weight
  have hx0_true : f x0 = true := (Finset.mem_filter.mp hx0_mem).2
  have hwMin_eq : wMin = weight x0 := hx0_wt
  have hwMin_le : ∀ x : Fin n → Bool, f x = true → wMin ≤ weight x := by
    intro x hx
    exact Finset.inf'_le weight (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hwMin_pos : 0 < wMin := by
    rw [hwMin_eq]
    by_contra h0
    have hz : weight x0 = 0 := by omega
    have hx0_zero : x0 = fun _ => false := by
      funext i
      by_contra hne
      have ht : x0 i = true := by cases h : x0 i <;> simp_all
      have hpos : 0 < weight x0 :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      omega
    rw [hx0_zero, hf0] at hx0_true
    exact Bool.false_ne_true hx0_true
  have hwMin_pos_r : (0 : ℝ) < (wMin : ℝ) := by exact_mod_cast hwMin_pos
  have hn_pos : 0 < n := by
    have : weight x0 ≤ n := by
      simpa [weight] using (Finset.card_le_univ (Finset.univ.filter fun i : Fin n => x0 i = true))
    omega
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · -- Upper bound: localFbs f 0 ≤ n / wMin
    apply localFbs_le_of_forall
    intro w hw
    have hmul : (wMin : ℝ) * ∑ B : Finset (Fin n), w B ≤
        ∑ B : Finset (Fin n), w B * (B.card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro B _
      by_cases h0 : w B = 0
      · simp [h0]
      · have hsens : f (flipBlock (fun _ => false) B) ≠ false := by
          simpa [hf0] using (hw.2.1 B h0).2
        have htrue : f (flipBlock (fun _ => false) B) = true := by
          cases h : f (flipBlock (fun _ => false) B) <;> simp_all
        have hwtB : weight (flipBlock (fun _ => false) B) = B.card := by
          unfold weight flipBlock
          congr 1
          ext i
          simp
        have hle : wMin ≤ B.card := by
          rw [← hwtB]
          exact hwMin_le _ htrue
        have hle_r : (wMin : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
        nlinarith [hw.1 B]
    have hswap : ∑ B : Finset (Fin n), w B * (B.card : ℝ) =
        ∑ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B), w B := by
      have hrewrite : ∀ B : Finset (Fin n),
          w B * (B.card : ℝ) = ∑ i : Fin n, if i ∈ B then w B else 0 := by
        intro B
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have : Finset.univ.filter (fun i : Fin n => i ∈ B) = B := by ext i; simp
        rw [this]
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      congr 1
      ext i
      rw [Finset.sum_filter]
    have hle_n : ∑ i : Fin n,
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B), w B ≤ (n : ℝ) := by
      calc
        ∑ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B), w B
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw.2.2 i
        _ = (n : ℝ) := by simp
    have hbound : (wMin : ℝ) * ∑ B : Finset (Fin n), w B ≤ (n : ℝ) := by linarith
    rw [le_div_iff₀ hwMin_pos_r]
    linarith
  · -- Lower bound: uniform weight 1 / wMin on all n cyclic shifts of B0
    let B0 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x0 i = true
    have hB0_card : B0.card = wMin := hwMin_eq.symm
    let shift : Fin n → Finset (Fin n) := fun k => Finset.univ.filter fun i : Fin n => x0 (i + k) = true
    let w : Finset (Fin n) → ℝ := fun B =>
      ∑ k : Fin n, if shift k = B then (1 : ℝ) / (wMin : ℝ) else 0
    have hw_feas : IsFeasibleBlockWeight f (fun _ => false) w := by
      refine ⟨?_, ?_, ?_⟩
      · intro B
        apply Finset.sum_nonneg
        intro k _
        split_ifs <;> positivity
      · intro B hB
        have hexk : ∃ k : Fin n, shift k = B := by
          by_contra hall
          push Not at hall
          have hzero : w B = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            simp [hall k]
          exact hB hzero
        rcases hexk with ⟨k, rfl⟩
        have hfb : flipBlock (fun _ => false) (shift k) = fun i => x0 (i + k) := by
          funext i
          simp only [flipBlock, shift, Finset.mem_filter, Finset.mem_univ, true_and]
          cases h : x0 (i + k) <;> simp
        have hne : (shift k).Nonempty := by
          obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < B0.card)
          refine ⟨i0 - k, ?_⟩
          simp only [shift, Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel]
          exact (Finset.mem_filter.mp hi0).2
        refine ⟨hne, ?_⟩
        rw [hfb, hcyc k x0, hx0_true, hf0]
        decide
      · intro i
        have hsum_i :
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => i ∈ B), w B =
              ∑ k : Fin n, if i ∈ shift k then (1 : ℝ) / (wMin : ℝ) else 0 := by
          dsimp only [w]
          rw [Finset.sum_comm]
          congr 1
          ext k
          by_cases hik : i ∈ shift k
          · rw [ite_eq_left hik]
            rw [Finset.sum_eq_single (shift k)]
            · simp
            · intro B _ hBne; simp [hBne.symm]
            · intro hnot
              exfalso
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩)
          · rw [ite_eq_right hik]
            apply Finset.sum_eq_zero
            intro B hB
            have hiB : i ∈ B := (Finset.mem_filter.mp hB).2
            have hne : shift k ≠ B := fun h => hik (h ▸ hiB)
            simp [hne]
        rw [hsum_i]
        have hcard_k :
            (Finset.univ.filter fun k : Fin n => i ∈ shift k).card = B0.card := by
          apply Finset.card_bij (fun k _ => i + k)
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, shift, B0] at hk ⊢
            exact hk
          · intro k1 _ k2 _ h
            exact add_left_cancel h
          · intro j hj
            refine ⟨j - i, ?_, add_sub_cancel i j⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, shift, B0] at hj ⊢
            simpa [add_sub_cancel] using hj
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_k, hB0_card]
        field_simp [hwMin_pos_r.ne']
        exact le_rfl
    have hsum_w : ∑ B : Finset (Fin n), w B = (n : ℝ) / (wMin : ℝ) := by
      dsimp only [w]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin n,
          ∑ B : Finset (Fin n), (if shift k = B then (1 : ℝ) / (wMin : ℝ) else 0) =
            (1 : ℝ) / (wMin : ℝ) := by
        intro k
        rw [Finset.sum_eq_single (shift k)]
        · simp
        · intro B _ hBne; simp [hBne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp_rw [hinner]
      simp [div_eq_mul_inv]
    rw [← hsum_w]
    exact sum_le_localFbs hw_feas

end CyclicFbs

/-! ### 4. Fractional-Certificate Composition Ceiling -/

section Composition

/-- Disjoint-variable composition `F = f ∘ (g_1, ..., g_m)` on sigma coordinates `(j : Fin m) × I j`. -/
def compose {m : ℕ} {I : Fin m → Type*}
    (f : (Fin m → Bool) → Bool)
    (g : (j : Fin m) → (I j → Bool) → Bool)
    (x : ((j : Fin m) × I j) → Bool) : Bool :=
  f (fun j => g j (fun i => x ⟨j, i⟩))

/-- Fractional-certificate composition ceiling:
`FC(F, x) ≤ ∑ j, w_z(j) * FC(g_j, x^j)` for any feasible fractional certificate `w_z` of `f`
at the outer input `z_j = g_j(x^j)`. -/
theorem localFC_compose_le {m : ℕ} {I : Fin m → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (f : (Fin m → Bool) → Bool)
    (g : (j : Fin m) → (I j → Bool) → Bool)
    (x : ((j : Fin m) × I j) → Bool)
    (wz : Fin m → ℝ)
    (hwz : IsFeasibleCertWeight f (fun j => g j (fun i => x ⟨j, i⟩)) wz) :
    localFC (compose f g) x ≤
      ∑ j : Fin m, wz j * localFC (g j) (fun i => x ⟨j, i⟩) := by
  let z : Fin m → Bool := fun j => g j (fun i => x ⟨j, i⟩)
  -- For any choice of feasible fractional certificates u_j of g_j at x^j,
  -- U ⟨j, i⟩ = wz j * u_j i is feasible for compose f g at x.
  have hpoint :
      ∀ u : (j : Fin m) → I j → ℝ,
        (∀ j, IsFeasibleCertWeight (g j) (fun i => x ⟨j, i⟩) (u j)) →
        localFC (compose f g) x ≤ ∑ j : Fin m, wz j * ∑ i : I j, u j i := by
    intro u hu
    let U : ((j : Fin m) × I j) → ℝ := fun p => wz p.1 * u p.1 p.2
    have hU : IsFeasibleCertWeight (compose f g) x U := by
      refine ⟨fun p => mul_nonneg (hwz.1 p.1) ((hu p.1).1 p.2), ?_⟩
      intro B hB
      let slice : (j : Fin m) → Finset (I j) := fun j =>
        Finset.univ.filter fun i : I j => (⟨j, i⟩ : (j : Fin m) × I j) ∈ B
      let Bout : Finset (Fin m) :=
        Finset.univ.filter fun j : Fin m =>
          g j (flipBlock (fun i => x ⟨j, i⟩) (slice j)) ≠ z j
      have hf_diff : f (flipBlock z Bout) ≠ f z := by
        have harg : flipBlock z Bout =
            fun j => g j (flipBlock (fun i => x ⟨j, i⟩) (slice j)) := by
          funext j
          simp only [flipBlock, Bout, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : g j (flipBlock (fun i => x ⟨j, i⟩) (slice j)) ≠ z j
          · rw [ite_eq_left h]
            cases hz : z j <;> cases hg : g j (flipBlock (fun i => x ⟨j, i⟩) (slice j)) <;>
              simp_all
          · push Not at h
            rw [ite_eq_right (not_not.mpr h), h]
        have hflip :
            (fun j => g j (flipBlock (fun i => x ⟨j, i⟩) (slice j))) =
              fun j => g j (fun i => flipBlock x B ⟨j, i⟩) := by
          funext j
          congr 1
          funext i
          simp [flipBlock, slice]
        rw [harg, hflip]
        exact hB
      have h1 : 1 ≤ ∑ j ∈ Bout, wz j := hwz.2 Bout hf_diff
      have h2 : ∑ j ∈ Bout, wz j ≤ ∑ j ∈ Bout, wz j * ∑ i ∈ slice j, u j i := by
        apply Finset.sum_le_sum
        intro j hj
        have hgj : g j (flipBlock (fun i => x ⟨j, i⟩) (slice j)) ≠ g j (fun i => x ⟨j, i⟩) :=
          (Finset.mem_filter.mp hj).2
        have hge1 : 1 ≤ ∑ i ∈ slice j, u j i := (hu j).2 (slice j) hgj
        nlinarith [hwz.1 j]
      have h3 : ∑ j ∈ Bout, wz j * ∑ i ∈ slice j, u j i ≤
          ∑ j : Fin m, wz j * ∑ i ∈ slice j, u j i := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro j
        exact mul_nonneg (hwz.1 j) (Finset.sum_nonneg fun i _ => (hu j).1 i)
      have h4 : ∑ j : Fin m, wz j * ∑ i ∈ slice j, u j i = ∑ p ∈ B, U p := by
        have hinner : ∀ j : Fin m,
            wz j * ∑ i ∈ slice j, u j i =
              ∑ i : I j, if (⟨j, i⟩ : (j : Fin m) × I j) ∈ B then U ⟨j, i⟩ else 0 := by
          intro j
          rw [Finset.mul_sum, ← Finset.sum_filter]
        simp_rw [hinner]
        rw [← Fintype.sum_sigma (f := fun p : (j : Fin m) × I j => if p ∈ B then U p else 0),
          ← Finset.sum_filter]
        congr 1
        ext p
        simp
      linarith
    have hsumU : ∑ p : (j : Fin m) × I j, U p = ∑ j : Fin m, wz j * ∑ i : I j, u j i := by
      rw [Fintype.sum_sigma]
      congr 1
      ext j
      rw [Finset.mul_sum]
    rw [← hsumU]
    exact localFC_le_sum hU
  -- Take infimum over each coordinate j via epsilon-approximation
  by_contra hlt
  push Not at hlt
  set δ := localFC (compose f g) x - ∑ j : Fin m, wz j * localFC (g j) (fun i => x ⟨j, i⟩)
  have hδ : 0 < δ := by linarith
  have hM : 0 < (∑ j : Fin m, wz j) + 1 := by
    have : 0 ≤ ∑ j : Fin m, wz j := Finset.sum_nonneg fun j _ => hwz.1 j
    linarith
  set ε := δ / (2 * ((∑ j : Fin m, wz j) + 1))
  have hε : 0 < ε := by positivity
  have hexu : ∀ j : Fin m, ∃ uj : I j → ℝ,
      IsFeasibleCertWeight (g j) (fun i => x ⟨j, i⟩) uj ∧
        ∑ i : I j, uj i < localFC (g j) (fun i => x ⟨j, i⟩) + ε := by
    intro j
    have hlt_inf : localFC (g j) (fun i => x ⟨j, i⟩) <
        localFC (g j) (fun i => x ⟨j, i⟩) + ε := by linarith
    obtain ⟨r, ⟨uj, huj, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (localFC_nonempty (g j) (fun i => x ⟨j, i⟩)) hlt_inf
    exact ⟨uj, huj, hr⟩
  choose u hu hult using hexu
  have hle := hpoint u hu
  have hsum_lt :
      ∑ j : Fin m, wz j * ∑ i : I j, u j i ≤
        (∑ j : Fin m, wz j * localFC (g j) (fun i => x ⟨j, i⟩)) +
          ε * ∑ j : Fin m, wz j := by
    calc
      ∑ j : Fin m, wz j * ∑ i : I j, u j i
          ≤ ∑ j : Fin m, wz j * (localFC (g j) (fun i => x ⟨j, i⟩) + ε) := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (le_of_lt (hult j)) (hwz.1 j)
      _ = (∑ j : Fin m, wz j * localFC (g j) (fun i => x ⟨j, i⟩)) +
            ε * ∑ j : Fin m, wz j := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            ring
  have hε_bound : ε * ∑ j : Fin m, wz j < δ := by
    have hw_nn : 0 ≤ ∑ j : Fin m, wz j := Finset.sum_nonneg fun j _ => hwz.1 j
    have h1 : ε * ∑ j : Fin m, wz j ≤ ε * ((∑ j : Fin m, wz j) + 1) := by nlinarith
    have h2 : ε * ((∑ j : Fin m, wz j) + 1) = δ / 2 := by
      dsimp only [ε]
      field_simp [hM.ne']
    linarith
  linarith

/-- Global fractional-certificate submultiplicativity for uniform composition
`f ∘ (g, ..., g)` on `Fin m × J`. -/
theorem FC_compose_uniform_le {m : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (f : (Fin m → Bool) → Bool) (g : (J → Bool) → Bool) :
    FC (compose f (fun _ : Fin m => g)) ≤ FC f * FC g := by
  apply csSup_le
  · exact ⟨localFC (compose f (fun _ => g)) (fun _ => false), fun _ => false, rfl⟩
  · rintro r ⟨x, rfl⟩
    let z : Fin m → Bool := fun j => g (fun i => x ⟨j, i⟩)
    by_cases hFCg : FC g = 0
    · have hle_z : ∀ j, localFC g (fun i => x ⟨j, i⟩) = 0 := by
        intro j
        exact le_antisymm (hFCg ▸ localFC_le_FC g _) (localFC_nonneg g _)
      have h0 := localFC_compose_le f (fun _ => g) x (fun _ => 1) (feasibleCertWeight_one f z)
      simp only [hle_z, mul_zero, Finset.sum_const_zero] at h0
      rw [hFCg, mul_zero]
      exact h0
    · have hFCg_pos : 0 < FC g := lt_of_le_of_ne (FC_nonneg g) (Ne.symm hFCg)
      by_contra hgt
      push Not at hgt
      set δ := localFC (compose f (fun _ => g)) x - FC f * FC g
      have hδ : 0 < δ := by linarith
      set ε := δ / (2 * FC g)
      have hε : 0 < ε := by positivity
      have hlt_inf : localFC f z < localFC f z + ε := by linarith
      obtain ⟨r', ⟨wz, hwz, rfl⟩, hr'⟩ :=
        exists_lt_of_csInf_lt (localFC_nonempty f z) hlt_inf
      have h1 := localFC_compose_le f (fun _ => g) x wz hwz
      have h2 : ∑ j : Fin m, wz j * localFC g (fun i => x ⟨j, i⟩) ≤
          (∑ j : Fin m, wz j) * FC g := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (localFC_le_FC g _) (hwz.1 j)
      have h3 : ∑ j : Fin m, wz j ≤ FC f + ε := by
        have := localFC_le_FC f z
        linarith
      have h4 : (∑ j : Fin m, wz j) * FC g ≤ (FC f + ε) * FC g :=
        mul_le_mul_of_nonneg_right h3 hFCg_pos.le
      have h5 : (FC f + ε) * FC g = FC f * FC g + δ / 2 := by
        dsimp only [ε]
        field_simp [hFCg_pos.ne']
      linarith

/-- Iterated disjoint-variable composition of a list of Boolean functions `fs = [f_1, ..., f_k]`:
coordinate type is the nested sigma/product over the list arities. -/
def IterCoord : List ℕ → Type
  | [] => PUnit
  | m :: ms => ((_ : Fin m) × IterCoord ms)

instance instFintypeIterCoord : (ms : List ℕ) → Fintype (IterCoord ms)
  | [] => inferInstanceAs (Fintype PUnit)
  | m :: ms =>
      letI : Fintype (IterCoord ms) := instFintypeIterCoord ms
      inferInstanceAs (Fintype ((_ : Fin m) × IterCoord ms))

instance instDecidableEqIterCoord : (ms : List ℕ) → DecidableEq (IterCoord ms)
  | [] => inferInstanceAs (DecidableEq PUnit)
  | m :: ms =>
      letI : DecidableEq (IterCoord ms) := instDecidableEqIterCoord ms
      inferInstanceAs (DecidableEq ((_ : Fin m) × IterCoord ms))

/-- A typed list of Boolean functions for iterated disjoint-variable composition. -/
inductive BoolFunList : List ℕ → Type where
  | nil : BoolFunList []
  | cons {m : ℕ} {ms : List ℕ} (f : (Fin m → Bool) → Bool) (rest : BoolFunList ms) :
      BoolFunList (m :: ms)

/-- Evaluate the iterated disjoint-variable composition `f_1 ∘ ... ∘ f_k`. -/
def iterCompose : {ms : List ℕ} → BoolFunList ms → (IterCoord ms → Bool) → Bool
  | [], .nil, x => x PUnit.unit
  | _ :: _, .cons f rest, x => compose f (fun _ => iterCompose rest) x

/-- Product of `FC(f_t)` over a `BoolFunList`. -/
noncomputable def prodFC : {ms : List ℕ} → BoolFunList ms → ℝ
  | [], .nil => 1
  | _ :: _, .cons f rest => FC f * prodFC rest

/-- `FC` of an iterated disjoint-variable composition is at most `∏ t, FC(f_t)`. -/
theorem FC_iterCompose_le : ∀ {ms : List ℕ} (fs : BoolFunList ms),
    FC (iterCompose fs) ≤ prodFC fs
  | [], .nil => by
      change FC (fun x : PUnit → Bool => x PUnit.unit) ≤ 1
      apply csSup_le
      · exact ⟨localFC (fun x : PUnit → Bool => x PUnit.unit) (fun _ => false),
          fun _ => false, rfl⟩
      · rintro r ⟨x, rfl⟩
        simpa using localFC_le_card (fun x : PUnit → Bool => x PUnit.unit) x
  | _ :: _, .cons f rest => by
      have ih := FC_iterCompose_le rest
      have hcomp := FC_compose_uniform_le f (iterCompose rest)
      exact le_trans hcomp (mul_le_mul_of_nonneg_left ih (FC_nonneg f))

/-- Weak-duality corollary for iterated disjoint-variable composition:
`bs(f_1 ∘ ... ∘ f_k) ≤ ∏ t, FC(f_t)`. -/
theorem blockSens_iterCompose_le_prodFC {ms : List ℕ} (fs : BoolFunList ms) :
    (blockSens (iterCompose fs) : ℝ) ≤ prodFC fs :=
  le_trans (blockSens_le_FC (iterCompose fs)) (FC_iterCompose_le fs)

end Composition

/-! ### 5. Block-Decomposition Lemma -/

section BlockDecomposition

variable {n : ℕ}

/-- Shrink any nonempty sensitive block `B` to an inclusion-minimal nonempty sensitive sub-block. -/
private lemma exists_minimal_sensitive_subblock (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ∀ (k : ℕ) (B : Finset (Fin n)), B.card = k → B.Nonempty → f (flipBlock x B) ≠ f x →
      ∃ M : Finset (Fin n), M ⊆ B ∧ M.Nonempty ∧ f (flipBlock x M) ≠ f x ∧
        ∀ M' : Finset (Fin n), M' ⊂ M → M'.Nonempty → f (flipBlock x M') = f x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B hcard hne hsens
    by_cases hmin : ∀ M' : Finset (Fin n), M' ⊂ B → M'.Nonempty → f (flipBlock x M') = f x
    · exact ⟨B, Finset.Subset.refl B, hne, hsens, hmin⟩
    · push Not at hmin
      obtain ⟨M', hssub, hM'ne, hM'sens⟩ := hmin
      have hlt : M'.card < k := hcard ▸ Finset.card_lt_card hssub
      obtain ⟨M, hMsub, hMne, hMsens, hMmin⟩ := ih M'.card hlt M' rfl hM'ne hM'sens
      exact ⟨M, hMsub.trans hssub.subset, hMne, hMsens, hMmin⟩

/-- Block-Decomposition Lemma:
For any total Boolean function `f : (Fin n → Bool) → Bool` and input `x` with `v = f x`:
`C(f, x) ≤ s(f, x) + (bs(f, x) - s(f, x)) * s_{!v}(f)`. -/
theorem localCert_le_block_decomposition (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    localCert f x ≤
      localSens f x + (localBlockSens f x - localSens f x) * valSens f (!f x) := by
  let S1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => f (flip x i) ≠ f x
  let singletons : Finset (Finset (Fin n)) := S1.image (fun i => ({i} : Finset (Fin n)))
  -- Consider all pairwise-disjoint families of minimal sensitive blocks containing `singletons`
  let IsMinFam (blocks : Finset (Finset (Fin n))) : Prop :=
    singletons ⊆ blocks ∧
      IsSensitiveBlockFamily f x blocks ∧
      ∀ B ∈ blocks, ∀ B' : Finset (Fin n), B' ⊂ B → B'.Nonempty → f (flipBlock x B') = f x
  let _ : DecidablePred IsMinFam := fun blocks => by unfold IsMinFam; infer_instance
  have hsing_fam : IsMinFam singletons := by
    refine ⟨Finset.Subset.refl _, ⟨?_, ?_⟩, ?_⟩
    · intro A hA B hB hne
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
      refine ⟨Finset.singleton_nonempty i, ?_⟩
      rw [← flip_eq_flipBlock_singleton]
      exact (Finset.mem_filter.mp hi).2
    · intro B hB B' hssub hB'ne
      rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
      have hlt : B'.card < ({i} : Finset (Fin n)).card := Finset.card_lt_card hssub
      have hpos : 0 < B'.card := Finset.card_pos.mpr hB'ne
      rw [Finset.card_singleton] at hlt
      omega
  let validFams := Finset.univ.filter IsMinFam
  have hvalid_ne : validFams.Nonempty :=
    ⟨singletons, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing_fam⟩⟩
  obtain ⟨blocks, hblocks_mem, hblocks_max⟩ :=
    Finset.exists_max_image validFams Finset.card hvalid_ne
  have hblocks : IsMinFam blocks := (Finset.mem_filter.mp hblocks_mem).2
  let cert : Finset (Fin n) := blocks.biUnion id
  -- 1. Show `cert` is a certificate for `f` at `x`
  have hcert : IsCertificate f x cert := by
    intro y hy
    by_contra hne
    let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n => y i ≠ x i
    have hflipD : flipBlock x D = y := by
      funext i
      simp only [flipBlock, D, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : y i ≠ x i
      · rw [ite_eq_left h]
        cases hxi : x i <;> cases hyi : y i <;> simp_all
      · push Not at h
        rw [ite_eq_right (not_not.mpr h), h]
    have hDne : D.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, flipBlock_empty] at hflipD
      exact hne (hflipD ▸ rfl)
    have hDsens : f (flipBlock x D) ≠ f x := hflipD ▸ hne
    obtain ⟨M, hMsub, hMne, hMsens, hMmin⟩ :=
      exists_minimal_sensitive_subblock f x D.card D rfl hDne hDsens
    have hMdisj : ∀ B ∈ blocks, Disjoint M B := by
      intro B hB
      rw [Finset.disjoint_left]
      intro i hiM hiB
      have hiD : i ∈ D := hMsub hiM
      have hicert : i ∈ cert := Finset.mem_biUnion.mpr ⟨B, hB, hiB⟩
      have heq : y i = x i := hy i hicert
      exact (Finset.mem_filter.mp hiD).2 heq
    have hMnotmem : M ∉ blocks := by
      intro hMmem
      have hdisj := hMdisj M hMmem
      obtain ⟨i, hi⟩ := hMne
      exact Finset.disjoint_left.mp hdisj hi hi
    have hins : IsMinFam (insert M blocks) := by
      refine ⟨hblocks.1.trans (Finset.subset_insert M blocks), ⟨?_, ?_⟩, ?_⟩
      · intro A hA B hB hneAB
        simp only [Finset.mem_insert] at hA hB
        rcases hA with rfl | hA <;> rcases hB with rfl | hB
        · exact absurd rfl hneAB
        · exact hMdisj B hB
        · exact (hMdisj A hA).symm
        · exact hblocks.2.1.1 A hA B hB hneAB
      · intro B hB
        simp only [Finset.mem_insert] at hB
        rcases hB with rfl | hB
        · exact ⟨hMne, hMsens⟩
        · exact hblocks.2.1.2 B hB
      · intro B hB
        simp only [Finset.mem_insert] at hB
        rcases hB with rfl | hB
        · exact hMmin
        · exact hblocks.2.2 B hB
    have hle := hblocks_max (insert M blocks) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hMnotmem] at hle
    omega
  -- 2. Bound `cert.card` by splitting `blocks` into `singletons` and `rest = blocks \ singletons`
  let rest : Finset (Finset (Fin n)) := blocks \ singletons
  have hsing_card : singletons.card = localSens f x := by
    apply Finset.card_image_of_injective
    intro i j h
    exact Finset.singleton_injective h
  have hrest_card : rest.card ≤ localBlockSens f x - localSens f x := by
    have hle_bs : blocks.card ≤ localBlockSens f x := card_le_localBlockSens hblocks.2.1
    have hsub : rest.card = blocks.card - singletons.card := Finset.card_sdiff_of_subset hblocks.1
    omega
  have hrest_block_card : ∀ B ∈ rest, B.card ≤ valSens f (!f x) := by
    intro B hB
    have hBmem : B ∈ blocks := (Finset.mem_sdiff.mp hB).1
    have hBnotSing : B ∉ singletons := (Finset.mem_sdiff.mp hB).2
    have hBne : B.Nonempty := (hblocks.2.1.2 B hBmem).1
    have hBsens : f (flipBlock x B) ≠ f x := (hblocks.2.1.2 B hBmem).2
    have hBcard_ge2 : 2 ≤ B.card := by
      by_contra hlt
      have hc1 : B.card = 1 := by
        have := Finset.card_pos.mpr hBne
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
      have hisens : f (flip x i) ≠ f x := by
        rwa [flip_eq_flipBlock_singleton]
      have hmem : ({i} : Finset (Fin n)) ∈ singletons :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hisens⟩, rfl⟩
      exact hBnotSing hmem
    let y : Fin n → Bool := flipBlock x B
    have hfy : f y = !f x := by
      dsimp only [y]
      cases hfx : f x <;> cases h : f (flipBlock x B) <;> simp_all
    have hB_le_sensy : B.card ≤ localSens f y := by
      unfold localSens
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hflip_yi : flip y i = flipBlock x (B.erase i) := flip_flipBlock_mem hi
      have herase_ssub : B.erase i ⊂ B := Finset.erase_ssubset hi
      have herase_ne : (B.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
        omega
      have hfeq : f (flipBlock x (B.erase i)) = f x :=
        hblocks.2.2 B hBmem (B.erase i) herase_ssub herase_ne
      rw [hflip_yi, hfeq, hfy]
      cases f x <;> decide
    have hsensy_le : localSens f y ≤ valSens f (!f x) := by
      unfold valSens
      exact Finset.le_sup (f := localSens f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩)
    exact le_trans hB_le_sensy hsensy_le
  have hcert_le : cert.card ≤ localSens f x + (localBlockSens f x - localSens f x) * valSens f (!f x) := by
    calc
      cert.card ≤ ∑ B ∈ blocks, B.card := Finset.card_biUnion_le
      _ = ∑ B ∈ singletons, B.card + ∑ B ∈ rest, B.card := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hblocks.1]
      _ = localSens f x + ∑ B ∈ rest, B.card := by
            have h1 : ∑ B ∈ singletons, B.card = singletons.card := by
              have hunit : ∀ B ∈ singletons, B.card = 1 := by
                intro B hB
                rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
                simp
              rw [Finset.sum_congr rfl hunit]
              simp
            rw [h1, hsing_card]
      _ ≤ localSens f x + ∑ _B ∈ rest, valSens f (!f x) := by
            exact Nat.add_le_add_left (Finset.sum_le_sum hrest_block_card) _
      _ = localSens f x + rest.card * valSens f (!f x) := by
            simp
      _ ≤ localSens f x + (localBlockSens f x - localSens f x) * valSens f (!f x) := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hrest_card) _
  exact le_trans (localCert_le_card hcert) hcert_le

end BlockDecomposition

end Sublemma.Combinatorics.BooleanSensitivity
