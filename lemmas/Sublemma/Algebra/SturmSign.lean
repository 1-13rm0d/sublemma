module

public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

@[expose] public section

open Polynomial Filter Topology
namespace Sublemma.Algebra.SturmSign

variable {p q g : ℝ[X]} {x a b : ℝ}

theorem squareFreePart_roots_eq (hp : p ≠ 0) (he : p = q * g)
    (hg : g ∣ p.derivative) : p.eval x = 0 ↔ q.eval x = 0 := by
  constructor
  · intro hx
    have hd : p.derivative ≠ 0 := by
      intro h
      have hc := eq_C_of_derivative_eq_zero h
      rw [hc, eval_C] at hx
      exact hp (hc.trans (by rw [hx, map_zero]))
    have h := rootMultiplicity_le_rootMultiplicity_of_dvd hd hg x
    rw [derivative_rootMultiplicity_of_root (show p.IsRoot x from hx)] at h
    have ht := (rootMultiplicity_pos hp).2 (show p.IsRoot x from hx)
    rw [he] at hp h ht
    rw [rootMultiplicity_mul hp] at ht h
    apply (rootMultiplicity_pos (left_ne_zero_of_mul hp)).1
    omega
  · intro hx
    rw [he, eval_mul, hx, zero_mul]

theorem cauchy_root_bound (hp : p ≠ 0) (hd : 0 < p.natDegree)
    (hx : p.IsRoot x) {M : ℝ}
    (hm : ∀ k < p.natDegree, |p.coeff k / p.leadingCoeff| ≤ M) :
    |x| < 1 + M := by
  have hn : 0 ≤ M := (abs_nonneg _).trans (hm 0 hd)
  have h := hx.norm_lt_cauchyBound hp
  unfold cauchyBound at h
  have hb : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) /
      ‖p.leadingCoeff‖₊ ≤ (⟨M, hn⟩ : NNReal) := by
    apply (div_le_iff₀ (by simpa using leadingCoeff_ne_zero.mpr hp)).2
    apply Finset.sup_le
    intro i hi
    have t := hm i (Finset.mem_range.mp hi)
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (leadingCoeff_ne_zero.mpr hp))] at t
    exact_mod_cast t
  have ht := h.trans_le (add_le_add_left hb 1)
  rw [add_comm]
  exact_mod_cast ht

/-- Variation after a previous value, skipping zero entries. -/
noncomputable def variation (x : ℝ) (u : ℝ) : List ℝ[X] → ℕ
  | [] => 0
  | q :: qs => if q.eval x = 0 then variation x u qs else
      (if u * q.eval x < 0 then 1 else 0) + variation x (q.eval x) qs

noncomputable def V (p : ℝ[X]) (ps : List ℝ[X]) (x : ℝ) :=
  variation x (p.eval x) ps

/-- The scaled remainder identity is only needed at zeros of the divisor.
The terminal polynomial must never vanish. -/
inductive Chain : ℝ[X] → List ℝ[X] → Prop
  | last (p : ℝ[X]) (h : ∀ x, p.eval x ≠ 0) : Chain p []
  | pair (p q : ℝ[X]) (h : ∀ x, q.eval x ≠ 0) : Chain p [q]
  | step {p q r : ℝ[X]} {rs : List ℝ[X]} (tail : Chain q (r :: rs))
      (scale : ∃ c : ℝ, 0 < c ∧ ∀ x, q.eval x = 0 → r.eval x = -c * p.eval x) :
      Chain p (q :: r :: rs)

variable {ps : List ℝ[X]}

private theorem Chain.drop (h : Chain p (q :: ps)) : Chain q ps := by
  cases h with
  | pair _ _ h => exact .last _ h
  | step t _ => exact t

private theorem Chain.next (h : Chain p (q :: ps)) (hx : p.eval x = 0) :
    q.eval x ≠ 0 := by
  induction hnlen : ps.length using Nat.strong_induction_on generalizing ps p q with
  | h n ih =>
    cases h with
    | pair _ _ h => exact h x
    | step t s =>
      obtain ⟨c, _, hs⟩ := s
      intro hq
      exact ih _ (by simp at hnlen; omega) t hq rfl (by rw [hs x hq, hx, mul_zero])

private theorem edge (h : q.eval x ≠ 0) :
    V p (q :: ps) x = (if p.eval x * q.eval x < 0 then 1 else 0) + V q ps x := by
  simp [V, variation, h]

private theorem bridge {r : ℝ[X]} (h : p.eval x * r.eval x < 0) :
    V p (q :: r :: ps) x = 1 + V r ps x := by
  have hr : r.eval x ≠ 0 := right_ne_zero_of_mul h.ne
  by_cases hq : q.eval x = 0
  · simp [V, variation, hq, hr, h]
  rw [edge hq, edge hr, ← add_assoc]
  congr 1
  rcases mul_neg_iff.mp h with ⟨hp,hr'⟩ | ⟨hp,hr'⟩ <;>
    rcases lt_or_gt_of_ne hq with hq' | hq' <;>
    simp [mul_neg_iff, *, not_lt.mpr (le_of_lt hp), not_lt.mpr (le_of_lt hr'),
      not_lt.mpr (le_of_lt hq')]

private theorem stable (h : Chain p ps) (hx : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, V p ps y = V p ps x := by
  induction hnlen : ps.length using Nat.strong_induction_on generalizing ps p with
  | h n ih =>
    cases ps with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons q qs =>
      by_cases hq : q.eval x = 0
      · cases h with
        | pair _ _ hn => exact False.elim (hn x hq)
        | @step _ _ r rs t s =>
          obtain ⟨c,hc,hs⟩ := s
          have hn : p.eval x * r.eval x < 0 := by
            rw [hs x hq]
            nlinarith [mul_pos hc (sq_pos_of_ne_zero hx)]
          filter_upwards [((p.continuous.mul r.continuous).continuousAt
            (isOpen_Iio.mem_nhds hn)), ih _ (by simp at hnlen; omega) t.drop (right_ne_zero_of_mul hn.ne) rfl] with y hy ht
          rw [bridge (show p.eval y * r.eval y < 0 from hy), bridge hn, ht]
      · have e : ∀ᶠ y in 𝓝 x, (p.eval y * q.eval y < 0 ↔ p.eval x * q.eval x < 0) := by
          have hc := (p.continuous.mul q.continuous).continuousAt (x := x)
          rcases lt_or_gt_of_ne (mul_ne_zero hx hq) with hn | hn
          · filter_upwards [hc (isOpen_Iio.mem_nhds hn)] with y hy
            exact iff_of_true hy hn
          · filter_upwards [hc (isOpen_Ioi.mem_nhds hn)] with y hy
            exact iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr hn.le)
        filter_upwards [e, q.continuousAt.eventually_ne hq, ih _ (by simp at hnlen; omega) h.drop hq rfl] with y he hy ht
        rw [edge (p := p) (x := y) hy, edge hq, ht, if_congr he rfl rfl]

/-- A nonconstant PRS starts with the derivative. -/
def Sturm (p : ℝ[X]) (ps : List ℝ[X]) : Prop :=
  Chain p ps ∧ (ps = [] ∨ ∃ qs, ps = p.derivative :: qs)

private theorem jump (h : Sturm p ps) (hx : p.eval x = 0) :
    ∀ᶠ y in 𝓝 x, V p ps y = (if y < x then 1 else 0) + V p ps x := by
  obtain ⟨hc, rfl | ⟨qs,rfl⟩⟩ := h
  · cases hc with
    | last _ hn => exact False.elim (hn x hx)
  have hd := hc.next hx
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hx)
  have he : p.derivative.eval x = q.eval x := by
    rw [hq, derivative_mul]
    simp
  have ht : 0 < q.eval x * p.derivative.eval x := by
    rw [← he]
    exact mul_self_pos.mpr hd
  filter_upwards [(q.continuous.mul p.derivative.continuous).continuousAt
    (isOpen_Ioi.mem_nhds ht), p.derivative.continuousAt.eventually_ne hd,
    stable hc.drop hd] with y hy hdy hs
  have hs' : p.eval y * p.derivative.eval y < 0 ↔ y < x := by
    have hev : p.eval y = (y - x) * q.eval y := by rw [hq, eval_mul, eval_sub, eval_X, eval_C]
    have hpos : 0 < q.eval y * p.derivative.eval y := hy
    simp [hev, mul_assoc, mul_neg_iff, hpos, not_lt.mpr hpos.le, sub_neg]
  rw [edge (p := p) (x := y) hdy, edge hd, hs, hx]
  simp [hs']

private theorem fixed (s : Finset ℝ) (hx : x ∉ s) :
    ∀ᶠ y in 𝓝 x, (s.filter (· ≤ y)) = s.filter (· ≤ x) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ r ∈ s, (r ≤ y ↔ r ≤ x) := by
    refine (eventually_all_finset s).2 fun r hr => ?_
    rcases lt_or_gt_of_ne (show r ≠ x from fun he => hx (he ▸ hr)) with ht | ht
    · filter_upwards [Ioi_mem_nhds ht] with y hy
      exact iff_of_true (le_of_lt hy) ht.le
    · filter_upwards [Iio_mem_nhds ht] with y hy
      exact iff_of_false (not_le.mpr hy) (not_le.mpr ht)
  exact h.mono fun _ hy => Finset.filter_congr hy

/-- At a root the leading variation disappears, while the closed lower
root count gains one. Interior zero entries contribute no change. -/
private theorem conserved (hp : p ≠ 0) (h : Sturm p ps) :
    IsLocallyConstant fun x => V p ps x + (p.roots.toFinset.filter (· ≤ x)).card := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let s := p.roots.toFinset
  have hm : x ∈ s ↔ p.eval x = 0 := by
    unfold s
    rw [Multiset.mem_toFinset, mem_roots hp]
    rfl
  by_cases hx : p.eval x = 0
  · filter_upwards [fixed (s.erase x) (Finset.notMem_erase x s), jump h hx] with y hy hj
    change V p ps y + (s.filter (· ≤ y)).card = V p ps x + (s.filter (· ≤ x)).card
    have hc (z : ℝ) : (s.filter (· ≤ z)).card =
        ((s.erase x).filter (· ≤ z)).card + if x ≤ z then 1 else 0 := by
      conv => lhs; rw [← Finset.insert_erase (hm.mpr hx), Finset.filter_insert]
      split <;> simp
    rw [hc y, hc x, hj, hy]
    by_cases hlt : y < x
    · simp [hlt, not_le.mpr hlt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    · simp [hlt, le_of_not_gt hlt]
  · filter_upwards [fixed s (mt hm.mp hx), stable h.1 hx] with y hy hv
    exact congrArg₂ Nat.add hv (congrArg Finset.card hy)

/-- Count distinct roots, excluding the left endpoint and including the right. -/
theorem sturm_halfOpen_count (hp : p ≠ 0) (h : Sturm p ps) (hab : a < b) :
    V p ps a - V p ps b =
      (p.roots.toFinset.filter (fun r => r ∈ Set.Ioc a b)).card := by
  have he := (conserved hp h).apply_eq_of_preconnectedSpace a b
  let s := p.roots.toFinset
  have ht : ((s.filter (· ≤ b)).filter (· ≤ a)) = s.filter (· ≤ a) := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hab.le⟩,h.2⟩⟩
  have hc := Finset.card_filter_add_card_filter_not (s := s.filter (· ≤ b)) (· ≤ a)
  rw [ht, Finset.filter_filter] at hc
  simp only [not_le] at hc
  have hf : (s.filter fun r => r ≤ b ∧ a < r) = s.filter fun r => a < r ∧ r ≤ b :=
    Finset.filter_congr fun _ _ => and_comm
  rw [hf] at hc
  change V p ps a + (s.filter (· ≤ a)).card = V p ps b + (s.filter (· ≤ b)).card at he
  change V p ps a - V p ps b = (s.filter fun r => a < r ∧ r ≤ b).card
  omega

/-- A positive left endpoint already suffices once the root count is zero. -/
theorem strictPos_of_sturm_cert (he : p = q * g) (hg : g ∣ p.derivative)
    (h : Sturm q ps) (hab : a < b) (ha : 0 < p.eval a) (_hb : 0 < p.eval b)
    (hv : V q ps a = V q ps b) :
    ∀ x ∈ Set.Icc a b, 0 < p.eval x := by
  have hp : p ≠ 0 := by intro hz; simp [hz] at ha
  have hq : q ≠ 0 := by intro hz; simp [hz] at he; contradiction
  have hc := sturm_halfOpen_count hq h hab
  rw [hv, Nat.sub_self] at hc
  intro x hx
  by_contra! hn
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hx.1 p.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval a) from ⟨hn,ha.le⟩)
  have har : a < r := hr.1.lt_of_ne (by intro heq; subst r; exact ha.ne' hz)
  have hm : r ∈ q.roots.toFinset.filter (fun t => t ∈ Set.Ioc a b) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hq).mpr
      ((squareFreePart_roots_eq hp he hg).mp hz)), har, hr.2.trans hx.2⟩
  exact (Finset.card_pos.mpr ⟨r,hm⟩).ne' hc.symm

end Sublemma.Algebra.SturmSign
