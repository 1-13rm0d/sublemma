module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Sublemma.Combinatorics

variable {V E R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]

/-- Edge identities distinguish parallel edges. No endpoint inequality is required. -/
structure CapGraph (V E R : Type*) [Zero R] [LE R] where
  edges : Finset E
  u : E → V
  v : E → V
  cap : E → R
  nonneg : ∀ e, 0 ≤ cap e

open Classical in
noncomputable def contribution (G : CapGraph V E R) (X : Set V) (e : E) : R :=
  if G.u e ∈ X ↔ G.v e ∈ X then 0 else G.cap e

noncomputable def cutCap (G : CapGraph V E R) (X : Set V) : R :=
  ∑ e ∈ G.edges, contribution G X e

variable (G : CapGraph V E R)

omit [IsOrderedCancelAddMonoid R] in
theorem cutCap_compl (X : Set V) : cutCap G Xᶜ = cutCap G X := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : G.u e ∈ X <;> by_cases b : G.v e ∈ X <;>
    simp [contribution, Set.mem_compl_iff, a, b]

theorem cut_submodular_posimodular (X Y : Set V) :
    cutCap G (X ∪ Y) + cutCap G (X ∩ Y) ≤ cutCap G X + cutCap G Y ∧
    cutCap G (X \ Y) + cutCap G (Y \ X) ≤ cutCap G X + cutCap G Y := by
  simp only [cutCap, ← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro e _ <;>
    by_cases a : G.u e ∈ X <;> by_cases b : G.v e ∈ X <;>
    by_cases c : G.u e ∈ Y <;> by_cases d : G.v e ∈ Y <;>
    simp [contribution, a, b, c, d, add_nonneg (G.nonneg e) (G.nonneg e)]

def IsMinCut (a b : V) (A : Set V) : Prop :=
  a ∈ A ∧ b ∉ A ∧ ∀ X : Set V, a ∈ X → b ∉ X → cutCap G A ≤ cutCap G X

variable {G} {a b y z : V} {A X : Set V}

theorem minCut_uncross_of_disjoint (h : IsMinCut G a b A) (hy : y ∉ A) (hz : z ∉ A)
    (xy : y ∈ X) (xz : z ∉ X) :
    ∃ Y : Set V, (Y = X ∪ A ∨ Y = X \ A) ∧ y ∈ Y ∧ z ∉ Y ∧ cutCap G Y ≤ cutCap G X := by
  have sub := cut_submodular_posimodular G X A
  by_cases ha : a ∈ X
  · refine ⟨X ∪ A, .inl rfl, .inl xy, by simp [xz, hz], ?_⟩
    exact le_of_add_le_add_right ((add_le_add_right
      (h.2.2 (X ∩ A) ⟨ha, h.1⟩ (fun t => h.2.1 t.2)) _).trans sub.1)
  · refine ⟨X \ A, .inr rfl, ⟨xy, hy⟩, fun t => xz t.1, ?_⟩
    exact le_of_add_le_add_right ((add_le_add_right
      (h.2.2 (A \ X) ⟨h.1, ha⟩ (fun t => h.2.1 t.1)) _).trans sub.2)

/-- Cuts of the contracted graph, represented by their preimages. -/
def Respects (C : Finset (Set V)) (X : Set V) : Prop :=
  ∀ A ∈ C, A ⊆ X ∨ Disjoint A X

def Components (G : CapGraph V E R) (y z : V) (C : Finset (Set V)) : Prop :=
  (∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B) ∧
  ∀ A ∈ C, y ∉ A ∧ z ∉ A ∧ ∃ a b, IsMinCut G a b A

theorem minCut_uncross_components {C : Finset (Set V)} (hc : Components G y z C)
    (xy : y ∈ X) (xz : z ∉ X) :
    ∃ Y : Set V, Respects C Y ∧ y ∈ Y ∧ z ∉ Y ∧ cutCap G Y ≤ cutCap G X := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨X, by simp [Respects], xy, xz, le_rfl⟩
  | @insert A C ha ih =>
    obtain ⟨hy, hz, a, b, h⟩ := hc.2 A (by simp)
    obtain ⟨U, hu, uy, uz, lu⟩ := ih
      ⟨fun B hb D hd => hc.1 B (by simp [hb]) D (by simp [hd]),
       fun B hb => hc.2 B (by simp [hb])⟩
    obtain ⟨Y, eq, yy, yz, ly⟩ := minCut_uncross_of_disjoint h hy hz uy uz
    refine ⟨Y, ?_, yy, yz, ly.trans lu⟩
    intro B hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rcases eq with rfl | rfl
      · exact .inl (fun _ hx => .inr hx)
      · exact .inr (Set.disjoint_left.mpr fun _ hx t => t.2 hx)
    · have hd := Set.disjoint_left.mp (hc.1 B (by simp [hb]) A (by simp)
        (by rintro rfl; contradiction))
      rcases hu B hb with sub | dis
      · left
        rcases eq with rfl | rfl
        · exact fun _ hx => .inl (sub hx)
        · exact fun _ hx => ⟨sub hx, hd hx⟩
      · right
        apply Set.disjoint_left.mpr
        intro x hx
        have out := Set.disjoint_left.mp dis hx
        rcases eq with rfl | rfl
        · exact fun t => t.elim out (hd hx)
        · exact fun t => out t.1

open Classical in
noncomputable def minCutValue [Fintype V] (G : CapGraph V E R) (y z : V)
    (C : Finset (Set V)) : R :=
  let vals := (Finset.univ.filter fun X : Set V => y ∈ X ∧ z ∉ X ∧ Respects C X).image (cutCap G)
  if h : vals.Nonempty then vals.min' h else 0

/-- Empty contraction family gives the original graph. -/
theorem contraction_exact [Fintype V] {C : Finset (Set V)} (hc : Components G y z C)
    (hne : y ≠ z) : minCutValue G y z C = minCutValue G y z ∅ := by
  classical
  let cuts := fun D : Finset (Set V) =>
    Finset.univ.filter fun X : Set V => y ∈ X ∧ z ∉ X ∧ Respects D X
  have mem (D : Finset (Set V)) (U : Set V) :
      U ∈ cuts D ↔ y ∈ U ∧ z ∉ U ∧ Respects D U := by simp [cuts]
  have single : ({y} : Set V) ∈ cuts ∅ := (mem _ _).mpr (by simp [Respects, Ne.symm hne])
  obtain ⟨U, hu, lo⟩ := Finset.exists_min_image (cuts ∅) (cutCap G) ⟨_, single⟩
  obtain ⟨uy, uz, _⟩ := (mem _ _).mp hu
  obtain ⟨W, hw, wy, wz, le⟩ := minCut_uncross_components hc uy uz
  have cw := (mem C W).mpr ⟨wy, wz, hw⟩
  have val (D : Finset (Set V)) (T : Set V) (ht : T ∈ cuts D)
      (lt : ∀ S ∈ cuts D, cutCap G T ≤ cutCap G S) : minCutValue G y z D = cutCap G T := by
    have m := Finset.mem_image_of_mem (cutCap G) ht
    unfold minCutValue
    dsimp only
    rw [dite_eq_left (show ((cuts D).image (cutCap G)).Nonempty from ⟨_, m⟩)]
    apply le_antisymm (Finset.min'_le _ _ m)
    apply Finset.le_min'
    intro v hv
    obtain ⟨S, hs, rfl⟩ := Finset.mem_image.mp hv
    exact lt S hs
  have orig (S : Set V) (hs : S ∈ cuts C) : cutCap G U ≤ cutCap G S := by
    obtain ⟨sy, sz, _⟩ := (mem _ _).mp hs
    exact lo S ((mem _ _).mpr ⟨sy, sz, by simp [Respects]⟩)
  rw [val C W cw (fun S hs => le.trans (orig S hs)), val ∅ U hu lo]
  exact le_antisymm le (orig W cw)

private theorem transfer_left (h : IsMinCut G a b A) (m : IsMinCut G y z X)
    (hy : y ∉ A) (sub : A ⊆ X) (hb : b ∉ X) : IsMinCut G a y A := by
  refine ⟨h.1, hy, ?_⟩
  intro Y ay yy
  by_cases by' : b ∈ Y
  · by_cases zy : z ∈ Y
    · have lo := h.2.2 (X ∪ Yᶜ) (.inl (sub h.1))
        (fun t => t.elim hb (fun e => e by'))
      have hi := m.2.2 (X ∩ Yᶜ) ⟨m.1, yy⟩ (fun t => t.2 zy)
      have l := (add_le_add lo hi).trans (cut_submodular_posimodular G X Yᶜ).1
      rw [cutCap_compl, add_comm (cutCap G A)] at l
      exact le_of_add_le_add_left l
    · have lo := h.2.2 (X ∩ Y) ⟨sub h.1, ay⟩ (fun t => hb t.1)
      have hi := m.2.2 (X ∪ Y) (.inl m.1) (fun t => t.elim m.2.1 zy)
      exact le_of_add_le_add_left ((add_le_add hi lo).trans
        (cut_submodular_posimodular G X Y).1)
  · exact h.2.2 Y ay by'

/-- Migrate the outer witness to the terminal on the reattached side. -/
theorem gomory_hu_witness_transfer (h : IsMinCut G a b A) (m : IsMinCut G y z X)
    (hy : y ∉ A) (hz : z ∉ A) :
    (A ⊆ X → b ∉ X → IsMinCut G a y A) ∧
    (Disjoint A X → b ∈ X → IsMinCut G a z A) := by
  refine ⟨transfer_left h m hy, ?_⟩
  intro dis hb
  have flip : IsMinCut G z y Xᶜ := by
    refine ⟨m.2.1, fun e => e m.1, ?_⟩
    intro Y zy yy
    rw [cutCap_compl, ← cutCap_compl G Y]
    exact m.2.2 _ yy (fun e => e zy)
  exact transfer_left h flip hz (fun _ ha => Set.disjoint_left.mp dis ha) (fun e => e hb)

end Sublemma.Combinatorics
