module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Sublemma.ConicTDI

open Finset

variable {ι : Type*} {n : ℕ}

/-- Move to the first boundary along a rational dependence. -/
private theorem boundary {α : Type*} [Fintype α] (v : α → Fin n → ℚ)
    (a : α → ℚ) (ha : ∀ i, 0 < a i) (hd : ¬ LinearIndependent ℚ v) :
    ∃ b : α → ℚ, (∀ i, 0 ≤ b i) ∧ (∃ i, b i = 0) ∧
      ∑ i, b i • v i = ∑ i, a i • v i := by
  classical
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨c, hc, i, hi⟩ := hd
  obtain ⟨d, hd, hp⟩ : ∃ d : α → ℚ, ∑ j, d j • v j = 0 ∧ 0 < d i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨fun j => -c j, by simp [neg_smul, sum_neg_distrib, hc], neg_pos.mpr h⟩
    · exact ⟨c, hc, h⟩
  obtain ⟨k, hk, hm⟩ := exists_min_image (univ.filter fun j => 0 < d j)
    (fun j => a j / d j) ⟨i, by simp [hp]⟩
  have hk' := (mem_filter.mp hk).2
  let t := a k / d k
  refine ⟨fun j => a j - t * d j, fun j => sub_nonneg.mpr ?_, ?_, ?_⟩
  · by_cases h : 0 < d j
    · exact (le_div_iff₀ h).mp (hm j (by simp [h]))
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos (ha k) hk').le
        (le_of_not_gt h)).trans (ha j).le
  · exact ⟨k, sub_eq_zero.mpr (div_mul_cancel₀ _ hk'.ne').symm⟩
  · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hd, smul_zero, sub_zero]

/-- A finite rational conic combination has independent positive support. -/
theorem conic_caratheodory_rat (v : ι → Fin n → ℚ) (s : Finset ι)
    (a : ι → ℚ) (w : Fin n → ℚ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hw : ∑ i ∈ s, a i • v i = w) :
    ∃ J : Finset ι, J ⊆ s ∧ LinearIndependent ℚ (fun j : J => v j.1) ∧ J.card ≤ n ∧
      ∃ μ : J → ℚ, (∀ j, 0 < μ j) ∧ ∑ j, μ j • v j.1 = w := by
  classical
  let good := fun J : Finset ι => ∃ b : ι → ℚ, (∀ i ∈ J, 0 ≤ b i) ∧ ∑ i ∈ J, b i • v i = w
  obtain ⟨J, hJ, hmin⟩ := exists_min_image (s.powerset.filter good) card
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), a, ha, hw⟩⟩
  obtain ⟨hs, b, hb, he⟩ := mem_filter.mp hJ
  have sub := mem_powerset.mp hs
  have pos : ∀ c : ι → ℚ, (∀ i ∈ J, 0 ≤ c i) → ∑ i ∈ J, c i • v i = w →
      ∀ i ∈ J, 0 < c i := by
    intro c h e i hi
    by_contra hn
    have z := le_antisymm (le_of_not_gt hn) (h i hi)
    have g : good (J.erase i) := by
      refine ⟨c, fun j hj => h j (mem_of_mem_erase hj), ?_⟩
      rw [← e, ← add_sum_erase J (fun j => c j • v j) hi, z, zero_smul, zero_add]
    exact (card_erase_lt_of_mem hi).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), g⟩))
  have eqsum (c : ι → ℚ) : ∑ i ∈ J, c i • v i = ∑ j : J, c j • v j := sum_subtype J
    (fun _ => Iff.rfl) (fun i => c i • v i)
  rw [eqsum] at he
  have hp : ∀ j : J, 0 < b j := fun j => pos b hb ((eqsum b).trans he) j j.2
  have li : LinearIndependent ℚ (fun j : J => v j.1) := by
    by_contra hn
    obtain ⟨d, h, ⟨i, hi⟩, e⟩ := boundary _ _ hp hn
    let c : ι → ℚ := fun j => if hj : j ∈ J then d ⟨j,hj⟩ else 0
    have hc (j : J) : c j = d j := dite_eq_left j.2
    have hsum : ∑ j ∈ J, c j • v j = w := by
      rw [eqsum]
      simp_rw [hc]
      exact e.trans he
    exact (pos c (fun j hj => (hc ⟨j,hj⟩).symm ▸ h ⟨j,hj⟩) hsum i i.2).ne' ((hc i).trans hi)
  exact ⟨J, sub, li, by simpa [Module.finrank_pi] using li.fintype_card_le_finrank,
    fun j => b j, hp, he⟩

/-- Integral points of closed zonotopes on at most n generators.
Closed endpoints include each generator. -/
def hilbertSet (v : ι → Fin n → ℤ) (s : Finset ι) : Set (Fin n → ℤ) :=
  {z | ∃ J : Finset ι, J ⊆ s ∧ J.card ≤ n ∧ ∃ r : J → ℚ,
    (∀ i, r i ∈ Set.Icc (0 : ℚ) 1) ∧
    ∀ l, (z l : ℚ) = ∑ i, r i * v i.1 l}

private theorem hilbert_finite (v : ι → Fin n → ℤ) (s : Finset ι) :
    (hilbertSet v s).Finite := by
  classical
  let B := fun l => ∑ i ∈ s, |v i l|
  refine (Set.Finite.pi' (fun l => Set.finite_Icc (-B l) (B l))).subset ?_
  rintro z ⟨J, hJ, _, r, hr, hz⟩ l
  apply abs_le.mp
  have h : (|(z l : ℚ)|) ≤ (B l : ℚ) := by
    rw [hz]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      ∑ i : J, |r i * (v i.1 l : ℚ)| ≤ ∑ i : J, ((|v i.1 l| : ℤ) : ℚ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hr i).1, Int.cast_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hr i).2
      _ ≤ (B l : ℚ) := by
        rw [← Int.cast_sum]
        apply Int.cast_le.mpr
        rw [← sum_subtype J (fun _ => Iff.rfl) (fun i => |v i l|)]
        exact sum_le_sum_of_subset_of_nonneg hJ (fun i _ _ => abs_nonneg _)
  exact_mod_cast h

/-- Floor the independent coordinates. The remaining integral point
belongs to the same zonotope, giving at most n + 1 summands. -/
theorem gordan_hilbert_basis_zonotope (v : ι → Fin n → ℤ) (s : Finset ι) :
    (hilbertSet v s).Finite ∧ ∀ (w : Fin n → ℤ) (a : ι → ℚ),
      (∀ i ∈ s, 0 ≤ a i) → (∀ l, ∑ i ∈ s, a i * v i l = (w l : ℚ)) →
      ∃ (J : Finset ι) (k : J → ℕ) (z : Fin n → ℤ), J ⊆ s ∧ J.card ≤ n ∧
        z ∈ hilbertSet v s ∧ (∀ j : J, v j.1 ∈ hilbertSet v s) ∧
        w = z + ∑ j : J, k j • v j.1 := by
  classical
  refine ⟨hilbert_finite v s, ?_⟩
  intro w a ha hw
  obtain ⟨J, hs, _, hn, μ, hp, he⟩ := conic_caratheodory_rat
    (fun i l => (v i l : ℚ)) s a (fun l => (w l : ℚ)) ha
    (by ext l; simpa [sum_apply] using hw l)
  let k := fun j => ⌊μ j⌋₊
  let z := w - ∑ j : J, k j • v j.1
  refine ⟨J, k, z, hs, hn, ⟨J, hs, hn, fun j => Int.fract (μ j),
    fun j => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, ?_, (sub_add_cancel _ _).symm⟩
  · intro l
    have e := congrFun he l
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [z, Pi.sub_apply, sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Int.cast_sub,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast, ← e, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [Int.fract, sub_mul, ← Int.natCast_floor_eq_floor (hp j).le, Int.cast_natCast]
  · intro j
    have h : 0 < J.card := card_pos.mpr ⟨j, j.2⟩
    refine ⟨{j.1}, singleton_subset_iff.mpr (hs j.2), by rw [card_singleton]; exact h.trans_le hn,
      fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, fun l => ?_⟩
    rw [← sum_subtype {j.1} (fun _ => Iff.rfl) (fun i => (1 : ℚ) * v i l)]
    simp

/-- Embed a lattice normal in real coordinate space. -/
def realVec (v : Fin n → ℤ) : Fin n → ℝ := fun j => v j

def Feasible (A : ι → Fin n → ℤ) (b : ι → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, realVec (A i) ⬝ᵥ x ≤ b i

/-- The lattice points of the normal cone at x. -/
def Supports (A : ι → Fin n → ℤ) (b : ι → ℝ) (x : Fin n → ℝ) (w : Fin n → ℤ) : Prop :=
  ∀ z, Feasible A b z → realVec w ⬝ᵥ z ≤ realVec w ⬝ᵥ x

variable [Fintype ι]

/-- Every attained integral objective has a nonnegative integral dual
representation with the same value. -/
def IsTDI (A : ι → Fin n → ℤ) (b : ι → ℝ) : Prop :=
  ∀ x, Feasible A b x → ∀ w, Supports A b x w →
    ∃ y : ι → ℕ, (∑ i, (y i : ℝ) • realVec (A i)) = realVec w ∧
      ∑ i, (y i : ℝ) * b i = realVec w ⬝ᵥ x

/-- A Hilbert basis indexed by tight rows of the system at each feasible
point suffices. The proof extends its coefficients by zero off those rows. -/
theorem tdi_of_active_cone_hilbert_basis (A : ι → Fin n → ℤ) (b : ι → ℝ)
    (basis : ∀ x, Feasible A b x → ∃ I : Finset ι,
      (∀ i ∈ I, realVec (A i) ⬝ᵥ x = b i) ∧
      ∀ w, Supports A b x w → ∃ k : ι → ℕ, ∑ i ∈ I, k i • A i = w) :
    IsTDI A b := by
  classical
  intro x hx w hw
  obtain ⟨I, tight, gen⟩ := basis x hx
  obtain ⟨k, hk⟩ := gen w hw
  let y := fun i => if i ∈ I then k i else 0
  have he : ∑ i, (y i : ℝ) • realVec (A i) = realVec w := by
    ext j
    rw [← hk]
    simp [realVec, sum_apply, y, ite_apply, ite_smul, nsmul_eq_mul]
  refine ⟨y, he, ?_⟩
  rw [← he, sum_dotProduct]
  apply sum_congr rfl
  intro i _
  rw [smul_dotProduct, smul_eq_mul]
  by_cases h : i ∈ I
  · rw [tight i h]
  · simp [y, h]

omit [Fintype ι] in
/-- Each RHS must be tight somewhere. Integral points on the resulting
nonempty faces then give integral RHS values, including for added cuts. -/
theorem integral_rhs_of_integral_faces (A : ι → Fin n → ℤ) (b : ι → ℝ)
    (tight : ∀ i, ∃ x, Feasible A b x ∧ realVec (A i) ⬝ᵥ x = b i)
    (faces : ∀ w x, Feasible A b x → Supports A b x w →
      ∃ z : Fin n → ℤ, Feasible A b (realVec z) ∧ realVec w ⬝ᵥ realVec z = realVec w ⬝ᵥ x) :
    ∀ i, ∃ k : ℤ, b i = k := by
  intro i
  obtain ⟨x, hx, e⟩ := tight i
  obtain ⟨z, _, hz⟩ := faces (A i) x hx (fun _ h => (h i).trans_eq e.symm)
  refine ⟨A i ⬝ᵥ z, ?_⟩
  rw [← e, ← hz]
  simp [dotProduct, realVec]

end Sublemma.ConicTDI
