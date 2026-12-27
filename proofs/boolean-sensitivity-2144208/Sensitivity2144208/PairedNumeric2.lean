module

public import Sensitivity2144208.PairedCert
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Basic

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Lean2144209.Numeric

theorem p2m_s2_of_allN {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)
theorem p2m_s2_le_foldMax {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    a ≤ xs.foldl (fun s x => max s (f x)) a ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun s x => max s (f x)) a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hb, hx⟩ := ih (max a (f x))
    simp only [List.foldl_cons, List.mem_cons]
    constructor
    · exact Nat.le_trans (Nat.le_max_left ..) hb
    · intro y hy
      rcases hy with heq | hs
      · subst y; exact Nat.le_trans (Nat.le_max_right ..) hb
      · exact hx y hs
theorem p2m_s2_le_maxN {n i : Nat} (f : Nat → Nat) (hi : i < n) : f i ≤ maxN n f :=
  (p2m_s2_le_foldMax (List.range n) f 0).2 i (List.mem_range.mpr hi)

end Lean2144209.Numeric

namespace Lean2144209.Numeric

theorem p2m_s2_sum_affine (s : List WeightedHead) (den slope intercept : Int)
    (h : ∀ v ∈ s, den*v.surplus ≤ intercept + slope*(v.degree : Int)) :
    den * totalSurplus s ≤ (s.length : Int)*intercept + slope*totalDegree s := by
  induction s with
  | nil => simp [totalSurplus, totalDegree]
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [totalSurplus, totalDegree, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
      Int.mul_add, Int.one_mul] at *
    omega
theorem p2m_s2_affine_tournament_bound (guards own : List WeightedHead)
    (den : Nat) (slope cG cP base limit : Int) (hd : 0 < den)
    (hg : ∀ v ∈ guards, (den : Int)*v.surplus ≤ cG + slope*(v.degree : Int))
    (hp : ∀ v ∈ own, (den : Int)*v.surplus ≤ cP + slope*(v.degree : Int))
    (ht : totalDegree guards + totalDegree own = (tri (guards.length + own.length) : Int))
    (hv : (den : Int)*base + slope*(tri (guards.length + own.length) : Int) +
      (guards.length : Int)*cG + (own.length : Int)*cP < (den : Int)*(limit+1)) :
    base + totalSurplus guards + totalSurplus own ≤ limit := by
  have A := p2m_s2_sum_affine guards (den : Int) slope cG hg
  have B := p2m_s2_sum_affine own (den : Int) slope cP hp
  rw [← ht, Int.mul_add] at hv
  have hscaled : (den : Int)*(base+totalSurplus guards+totalSurplus own) < (den : Int)*(limit+1) := by
    simp only [Int.mul_add] at hv ⊢
    omega
  by_cases hn : base + totalSurplus guards + totalSurplus own ≤ limit
  · exact hn
  have hd' : (0 : Int) ≤ den := by omega
  have hrev := Int.mul_le_mul_of_nonneg_left (show limit+1 ≤ base+totalSurplus guards+totalSurplus own by omega) hd'
  omega

end Lean2144209.Numeric

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

theorem p2m_s2_max_some_le {xs : List Int} {x : Int} (hx : x ∈ xs) :
    ∃ y ∈ xs.max?, x ≤ y := by
  cases H : xs.max? with
  | none =>
    have h := List.max?_eq_none_iff.mp H
    simp [h] at hx
  | some y => exact ⟨y, by simp, (List.max?_eq_some_iff.mp H).2 x hx⟩
theorem p2m_s2_markedFit_degreePrice {p : PairedFees} {m u n0 : Nat} {b : Bool} {v : HeadToken}
    (hv : markedFit p m u n0 b v) :
    ∃ z : Int, (v.degree,z) ∈ degreePrices p m u n0 b ∧ markedTokenScore p m u b v ≤ z := by
  let o := v.degree
  let k := v.failures-v.degree
  have ho : o ∈ List.range (min (m+u-1) (p.q+(if b then 1 else 0))+1) := by
    exact List.mem_range.mpr (Nat.succ_le_succ (le_min hv.1 hv.2.1))
  have hd := hv.2.2.1
  have hq := hv.2.2.2.1
  have hk : k ∈ List.range (p.q+2-o) := List.mem_range.mpr (by dsimp [k,o]; omega)
  have eq : (⟨o,o+k⟩ : HeadToken) = v := by
    cases v with
    | mk o' d' =>
      change o' ≤ d' at hd
      change HeadToken.mk o' (o'+(d'-o')) = _
      rw [Nat.add_sub_of_le hd]
  let sc := (List.range (p.q+2-o)).filterMap fun j =>
    let w : HeadToken := ⟨o,o+j⟩
    if markedFit p m u n0 b w then some (markedTokenScore p m u b w) else none
  have mem : markedTokenScore p m u b v ∈ sc :=
    List.mem_filterMap.mpr ⟨k,hk,by
      change (if markedFit p m u n0 b ⟨o,o+k⟩ then
        some (markedTokenScore p m u b ⟨o,o+k⟩) else none) = _
      rw [eq, if_pos hv]⟩
  obtain ⟨z,hz,hv⟩ := p2m_s2_max_some_le mem
  have he : sc.max? = some z := hz
  refine ⟨z, List.mem_filterMap.mpr ⟨o,ho,?_⟩, hv⟩
  change sc.max?.map (o, ·) = some (v.degree,z)
  rw [he]
  rfl
theorem p2m_s2_getD_ofFn {α : Type} {n i : Nat} (f : Fin n → α) (z : α) (hi : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,hi⟩ := by
  simp [Array.getD,hi]
theorem p2m_s2_degreeConvolution_le (cap : Nat) (opts : Bool → List (Nat × Int))
    (s : List (Bool × WeightedHead))
    (hs : ∀ b v, (b,v) ∈ s → ∃ z : Int, (v.degree,z) ∈ opts b ∧ v.surplus ≤ z)
    (hcap : (s.map fun k => k.2.degree).sum < cap) :
    ∃ y ∈ (degreeConvolution cap opts (s.map Prod.fst)).getD
        ((s.map fun k => k.2.degree).sum) none,
      (s.map fun k => k.2.surplus).sum ≤ y := by
  induction s with
  | nil =>
    refine ⟨0,?_,le_rfl⟩
    simp only [List.map_nil,List.sum_nil,degreeConvolution,Option.mem_def]
    rw [p2m_s2_getD_ofFn _ _ (by simpa using hcap)]
    simp
  | cons p ps ih =>
    let k := (ps.map fun k => k.2.degree).sum
    have hpk : p.2.degree+k < cap := hcap
    have hks : k < cap := by omega
    have hLe : p.2.degree ≤ p.2.degree+k := by omega
    obtain ⟨v,hv,hvv⟩ := hs p.1 p.2 (by cases p; simp)
    obtain ⟨z,hz,hzz⟩ := ih (fun b v hv => hs b v (by simp [hv])) hks
    have hze : (degreeConvolution cap opts (ps.map Prod.fst)).getD k none = some z := hz
    have cand :
        v+z ∈ ((opts p.1).filterMap fun (o,w) =>
          if o ≤ p.2.degree+k then
            ((degreeConvolution cap opts (ps.map Prod.fst)).getD (p.2.degree+k-o) none).map (w+·)
          else none) := by
      refine List.mem_filterMap.mpr ⟨(p.2.degree,v),hv,?_⟩
      simp only [if_pos hLe, show p.2.degree+k-p.2.degree=k by omega, hze, Option.map_some]
    obtain ⟨y,hy,hy'⟩ := p2m_s2_max_some_le cand
    refine ⟨y,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,degreeConvolution,Option.mem_def]
      rw [p2m_s2_getD_ofFn _ _ hpk]
      exact hy
    · simp only [List.map_cons,List.sum_cons]
      omega
theorem p2m_s2_independentMaximum_le (opts : List (Nat × Int)) (ws : List WeightedHead)
    (h : ∀ v ∈ ws, ∃ z : Int, (v.degree,z) ∈ opts ∧ v.surplus ≤ z) :
    ∃ z ∈ independentMaximum opts ws.length, totalSurplus ws ≤ z := by
  cases ws with
  | nil => exact ⟨0,rfl,by simp [totalSurplus]⟩
  | cons w ws =>
    obtain ⟨z,hz,_⟩ := h w (by simp)
    have hm : z ∈ opts.map Prod.snd := List.mem_map.mpr ⟨(w.degree,z),hz,rfl⟩
    obtain ⟨hi,hhi,_⟩ := p2m_s2_max_some_le hm
    have E : (opts.map Prod.snd).max? = some hi := hhi
    refine ⟨((w::ws).length : Int)*hi,?_,?_⟩
    · simp [Option.mem_def,independentMaximum,E]
    · have H (v : WeightedHead) (hv : v ∈ w::ws) :
          (1 : Int)*v.surplus ≤ hi + 0*(v.degree : Int) := by
        obtain ⟨y,hy,hv⟩ := h v hv
        have hb := (List.max?_eq_some_iff.mp E).2 y
          (List.mem_map.mpr ⟨(v.degree,y),hy,rfl⟩)
        simpa using hv.trans hb
      simpa using p2m_s2_sum_affine (w::ws) 1 0 hi H
theorem p2m_s2_markedOK_of_cases {p : PairedFees} {bound : Nat}
    (empty : markedEmpty p ≤ bound)
    (h : ∀ m < 2*p.q+4, ∀ u < 2*p.q+2, ∀ n ≤ p.K, markedCase p bound m u n = true) :
    markedOK p bound = true := by
  unfold markedOK
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨empty,?_⟩
  unfold allN
  apply List.all_eq_true.mpr
  intro m hm
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro n hn
  exact h m (List.mem_range.mp hm) u (List.mem_range.mp hu) n
    (Nat.le_of_lt_succ (List.mem_range.mp hn))
theorem p2m_s2_degreePrices_small_low {p : PairedFees} (m u : Nat) (b : Bool) {n : Nat} (hn : n ≤ p.J) :
    degreePrices p m u n b = degreePrices p m u p.J b := by
  unfold degreePrices
  congr 1
  funext o
  dsimp only
  apply congrArg (fun s : List Int => s.max?.map (o, ·))
  congr 1
  funext k
  let v : HeadToken := ⟨o,o+k⟩
  have E : markedFit p m u n b v ↔ markedFit p m u p.J b v := by
    unfold markedFit
    simp [show n ≤ p.J+(v.failures-v.degree) by omega]
  by_cases H : markedFit p m u n b v
  · rw [if_pos (show markedFit p m u n b ⟨o,o+k⟩ from H),
        if_pos (show markedFit p m u p.J b ⟨o,o+k⟩ from E.mp H)]
  · rw [if_neg (show ¬ markedFit p m u n b ⟨o,o+k⟩ from H),
        if_neg (show ¬ markedFit p m u p.J b ⟨o,o+k⟩ from fun h => H (E.mpr h))]
theorem p2m_s2_markedBase_small_low {p : PairedFees} (m : Nat) {n : Nat} (hn : n ≤ p.J) :
    markedBase p m n ≤ markedBase p m p.J := by
  unfold markedBase
  simp only [Nat.sub_eq_zero_of_le hn,Nat.sub_self,Nat.mul_zero,Nat.zero_mul,Int.natCast_zero,sub_zero]
  exact Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
theorem p2m_s2_markedCase_small_low {p : PairedFees} {bound m u n : Nat} (hn : n ≤ p.J)
    (hno : markedJointCap p m u = none)
    (h : markedCase p bound m u p.J = true) : markedCase p bound m u n = true := by
  have dg := p2m_s2_degreePrices_small_low m u true hn
  have dp := p2m_s2_degreePrices_small_low m u false hn
  have hb := p2m_s2_markedBase_small_low m hn
  unfold markedCase at h ⊢
  have E : markedMaximum p m u n = markedMaximum p m u p.J := by simp [markedMaximum,dg,dp]
  have hjc (k : Nat) : markedJointCase p bound m u k = false := by simp [markedJointCase, hno]
  have Q : markedQuickOK p bound m u p.J = true → markedQuickOK p bound m u n = true := by
    unfold markedQuickOK
    rw [dg,dp]
    cases independentMaximum (degreePrices p m u p.J true) m <;>
      cases independentMaximum (degreePrices p m u p.J false) u <;>
      simp only [decide_eq_true_eq]
    all_goals try omega
    all_goals simp
  by_cases S : (m+u=0 || !feasibleShape p.q m u)=true
  · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n)=true := by
      simpa only [Bool.or_eq_true] using (Or.inl S : _ ∨ _)
    rw [if_pos R]
  · by_cases qb : markedQuickOK p bound m u p.J = true
    · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n)=true := by
        simpa only [Bool.or_eq_true] using (Or.inr (Q qb) : _ ∨ _)
      rw [if_pos R]
    · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u p.J) ≠ true := by
        intro h
        simp only [Bool.or_eq_true] at h
        rcases h with U | V
        · exact S (by simpa only [Bool.or_eq_true] using U)
        · exact qb V
      rw [if_neg R, hjc, Bool.or_false] at h
      rw [E, hjc, Bool.or_false]
      split
      · rfl
      · cases v : markedMaximum p m u p.J with
        | none => rfl
        | some i =>
          rw [v] at h
          apply decide_eq_true
          have z := of_decide_eq_true h
          omega

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

theorem p2m_s2_getD_ofFn' {α : Type} {n i : Nat} (f : Fin n → α) (z : α) (hi : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,hi⟩ := by simp [Array.getD,hi]
theorem p2m_s2_degreeConvolution_affine (cap : Nat) (opts : Bool → List (Nat × Int))
    (bs : List Bool) (D slope : Int) (cs : Bool → Int)
    (fit : ∀ b o v, (o,v) ∈ opts b → D*v ≤ cs b+slope*(o : Int))
    {k : Nat} {z : Int} (hk : k < cap)
    (hz : (degreeConvolution cap opts bs).getD k none = some z) :
    D*z ≤ (bs.map cs).sum + slope*(k : Int) := by
  induction bs generalizing k z with
  | nil =>
    unfold degreeConvolution at hz
    rw [p2m_s2_getD_ofFn' _ _ hk] at hz
    by_cases e : k = 0
    · simp [e] at hz
      subst z
      simp [e]
    · simp [e] at hz
  | cons b bs ih =>
    let old := degreeConvolution cap opts bs
    have S : degreeStep (opts b) old k = some z := by
      unfold degreeConvolution at hz
      rw [p2m_s2_getD_ofFn' _ _ hk] at hz
      exact hz
    unfold degreeStep at S
    obtain ⟨⟨o,v⟩,hm,he⟩ := List.mem_filterMap.mp (List.max?_eq_some_iff.mp S).1
    dsimp only at he
    split_ifs at he with ho
    have hk' : k-o < cap := by omega
    cases hprev : old.getD (k-o) none with
    | none => simp [hprev] at he
    | some w =>
      simp only [hprev, Option.map_some, Option.some.injEq] at he
      subst z
      have hv := fit b o v hm
      have hw := ih hk' hprev
      simp only [List.map_cons,List.sum_cons,Int.mul_add]
      have hcast : ((k-o : Nat) : Int) + (o : Int) = k := by omega
      have hre := congrArg (slope * ·) hcast
      simp only [Int.mul_add] at hre
      omega
theorem p2m_s2_intercept_bound (opts : List (Nat × Int)) (D slope : Int) {o : Nat} {v : Int}
    (h : (o,v) ∈ opts) : D*v ≤ markedIntercept opts D slope+slope*(o : Int) := by
  let f := fun (p : Nat × Int) => D*p.2-slope*(p.1 : Int)
  have mem : f (o,v) ∈ opts.map f := List.mem_map_of_mem h
  cases E : (opts.map f).max? with
  | none =>
    have he := List.max?_eq_none_iff.mp E
    rw [he] at mem
    simp at mem
  | some hi =>
    have hb := (List.max?_eq_some_iff.mp E).2 _ mem
    change D*v-slope*(o : Int) ≤ hi at hb
    unfold markedIntercept
    change D*v ≤ ((opts.map f).max?).getD 0 + slope*(o : Int)
    rw [E]
    simp
    omega
theorem p2m_s2_markedMaximum_le_of_affine {p : PairedFees} {m u n D bound : Nat} {slope : Int}
    (hD : 0 < D) (hv : markedAffineValue p m u n D slope < (D : Int)*((bound : Int)+1))
    {z : Int} (hz : markedMaximum p m u n = some z) :
    markedBase p m n + z ≤ (bound : Int) := by
  let opts := fun (b : Bool) => if b then degreePrices p m u n true else degreePrices p m u n false
  let cs := fun (b : Bool) => markedIntercept (opts b) D slope
  have hopt (b : Bool) (o : Nat) (v : Int) (hh : (o,v) ∈ opts b) :
      (D : Int)*v ≤ cs b+slope*(o : Int) := p2m_s2_intercept_bound _ _ _ hh
  have hs := p2m_s2_degreeConvolution_affine (tri (m+u)+1) opts
    (List.replicate m true ++ List.replicate u false) D slope cs hopt
    (k := tri (m+u)) (by omega) (by simpa [markedMaximum,opts] using hz)
  have E : ((List.replicate m true ++ List.replicate u false).map cs).sum =
      (m : Int)*cs true+(u : Int)*cs false := by simp [Int.nsmul_eq_mul]
  rw [E] at hs
  have hh : (D : Int)*markedBase p m n + (m : Int)*cs true+(u : Int)*cs false +
      slope*(tri (m+u) : Int) < (D : Int)*((bound : Int)+1) := hv
  have hstrict : (D : Int)*(markedBase p m n + z) < (D : Int)*((bound : Int)+1) := by
    rw [Int.mul_add]; omega
  by_contra H
  have hr := Int.mul_le_mul_of_nonneg_left (show (bound : Int)+1 ≤ markedBase p m n+z by omega)
    (show (0 : Int) ≤ D by omega)
  omega
theorem p2m_s2_markedJointMaximum_le_of_affine {p : PairedFees} {jc m u n D bound : Nat} {slope : Int}
    (hD : 0 < D) (hv : markedJointAffineValue p jc m u n D slope < (D : Int)*((bound : Int)+1))
    {z : Int} (hz : markedJointMaximum p m u n = some z) :
    markedJointBase p jc m n + z ≤ (bound : Int) := by
  let opts := fun (b : Bool) => if b then degreePricesJoint p m u n true else degreePricesJoint p m u n false
  let cs := fun (b : Bool) => markedIntercept (opts b) D slope
  have hopt (b : Bool) (o : Nat) (v : Int) (hh : (o,v) ∈ opts b) :
      (D : Int)*v ≤ cs b+slope*(o : Int) := p2m_s2_intercept_bound _ _ _ hh
  have hs := p2m_s2_degreeConvolution_affine (tri (m+u)+1) opts
    (List.replicate m true ++ List.replicate u false) D slope cs hopt
    (k := tri (m+u)) (by omega) (by simpa [markedJointMaximum,opts] using hz)
  have E : ((List.replicate m true ++ List.replicate u false).map cs).sum =
      (m : Int)*cs true+(u : Int)*cs false := by simp [Int.nsmul_eq_mul]
  rw [E] at hs
  have hh : (D : Int)*markedJointBase p jc m n + (m : Int)*cs true+(u : Int)*cs false +
      slope*(tri (m+u) : Int) < (D : Int)*((bound : Int)+1) := hv
  have hstrict : (D : Int)*(markedJointBase p jc m n + z) < (D : Int)*((bound : Int)+1) := by
    rw [Int.mul_add]; omega
  by_contra H
  have hr := Int.mul_le_mul_of_nonneg_left (show (bound : Int)+1 ≤ markedJointBase p jc m n+z by omega)
    (show (0 : Int) ≤ D by omega)
  omega

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

theorem p2m_s2_markedCase_of_plan {p : PairedFees} {bound m u n : Nat} {plan jplan : AffinePlan}
    (h : markedPlanCase p bound plan jplan m u n = true) :
    markedCase p bound m u n = true := by
  by_cases mark : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n) = true
  · rw [markedCase, if_pos mark]
  unfold markedPlanCase at h
  rw [if_neg mark] at h
  have stdBranch :
      (let (D, slope) := (plan m u n).getD (1, defaultSlope p bound m u n)
       if D = 0 then markedCase p bound m u n
       else decide (markedAffineValue p m u n D slope < (D : Int)*((bound : Int)+1))) = true →
      markedCase p bound m u n = true := by
    intro hs
    let aff := (plan m u n).getD (1, defaultSlope p bound m u n)
    change (if aff.1 = 0 then markedCase p bound m u n else
      decide (markedAffineValue p m u n aff.1 aff.2 < (aff.1 : Int)*((bound : Int)+1))) = true at hs
    by_cases d : aff.1 = 0
    · simpa only [if_pos d] using hs
    · have hi : markedAffineValue p m u n aff.1 aff.2 < (aff.1 : Int)*((bound : Int)+1) := by
        simpa only [if_neg d, decide_eq_true_eq] using hs
      rw [markedCase, if_neg mark, Bool.or_eq_true]
      left
      cases v : markedMaximum p m u n
      · rfl
      · exact decide_eq_true (p2m_s2_markedMaximum_le_of_affine (by omega : 0 < aff.1) hi v)
  cases hj : jplan m u n with
  | none =>
    simp only [hj] at h
    exact stdBranch h
  | some jaff =>
    cases hcap : markedJointCap p m u with
    | none =>
      simp only [hj, hcap] at h
      exact stdBranch h
    | some jc =>
      simp only [hj, hcap] at h
      by_cases d : jaff.1 = 0
      · have hjc : markedJointCase p bound m u n = true := by simpa only [if_pos d] using h
        rw [markedCase, if_neg mark, Bool.or_eq_true]
        exact Or.inr hjc
      · have hi : markedJointAffineValue p jc m u n jaff.1 jaff.2 < (jaff.1 : Int)*((bound : Int)+1) := by
          simpa only [if_neg d, decide_eq_true_eq] using h
        rw [markedCase, if_neg mark, Bool.or_eq_true]
        right
        unfold markedJointCase
        rw [hcap]
        cases v : markedJointMaximum p m u n
        · rfl
        · exact decide_eq_true (p2m_s2_markedJointMaximum_le_of_affine (by omega : 0 < jaff.1) hi v)
theorem p2m_s2_markedOK_of_certificate {p : PairedFees} {bound : Nat} {plan jplan : AffinePlan}
    (h : markedCertOK p bound plan jplan = true) : markedOK p bound = true := by
  unfold markedCertOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine p2m_s2_markedOK_of_cases h.1.1 ?_
  intro m hm u hu n hn
  have row := p2m_s2_of_allN h.2 hm
  have step := p2m_s2_of_allN row hu
  cases hcap : markedJointCap p m u with
  | some jc =>
    simp only [hcap, Option.isSome_some, ↓reduceIte] at step
    exact p2m_s2_markedCase_of_plan (p2m_s2_of_allN step (by omega : n < p.K+1))
  | none =>
    simp only [hcap, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at step
    by_cases ge : p.J ≤ n
    · have z := p2m_s2_of_allN step (i := n-p.J) (by omega)
      have y : p.J+(n-p.J)=n := by omega
      exact p2m_s2_markedCase_of_plan (by simpa only [y] using z)
    · have z := p2m_s2_of_allN step (i := 0) (by have := h.1.2; omega)
      have y : p.J+0=p.J := Nat.add_zero _
      exact p2m_s2_markedCase_small_low (by omega) hcap (p2m_s2_markedCase_of_plan (by simpa only [y] using z))

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

theorem p2m_s2_pairedGainOK_of_kernelOK {t code : Nat} (h : pairedKernelOK t code = true) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  unfold pairedKernelOK at h
  dsimp only at h
  by_cases hq : 5 ≤ (entries t (gainC code)).quota
  · rw [if_pos hq] at h
    unfold pairedGainOK
    rw [if_pos hq]
    exact h
  · rw [if_neg hq] at h
    unfold pairedGainOK
    rw [if_neg hq]
    unfold nonuniformGainOK
    dsimp only
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    by_cases hh : (witnessFees t (gainA code) (gainC code)).q ≤ 1
    · simpa only [if_pos hh] using h.2
    · rw [if_neg hh]
      apply p2m_s2_markedOK_of_certificate
      simpa only [if_neg hh] using h.2
theorem p2m_s2_pairedGainOK_of_cases {t code : Nat}
    (hb : pairedKernelBaseOK t code = true)
    (hr : ∀ m < 2*(witnessFees t (gainA code) (gainC code)).q + 4,
      pairedMarkedCaseOK t code m = true) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  apply p2m_s2_pairedGainOK_of_kernelOK (t := t) (code := code)
  unfold pairedKernelBaseOK at hb
  unfold pairedKernelOK
  dsimp only at hb ⊢
  by_cases hq : 5 ≤ (entries t (gainC code)).quota
  · simpa only [if_pos hq] using hb
  · rw [if_neg hq] at hb ⊢
    simp only [Bool.and_eq_true] at hb ⊢
    refine ⟨hb.1,?_⟩
    by_cases hs : (witnessFees t (gainA code) (gainC code)).q ≤ 1
    · simpa only [if_pos hs] using hb.2
    · rw [if_neg hs] at hb ⊢
      unfold markedCertOK
      rw [Bool.and_eq_true]
      exact ⟨hb.2, List.all_eq_true.mpr fun m hm => hr m (List.mem_range.mp hm)⟩
theorem p2m_s2_pairedGainOK_easy {t code : Nat} (hb : pairedKernelBaseOK t code = true)
    (h : (witnessFees t (gainA code) (gainC code)).q ≤ 1 ∨
      5 ≤ (entries t (gainC code)).quota) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  apply p2m_s2_pairedGainOK_of_kernelOK (t := t) (code := code)
  unfold pairedKernelBaseOK at hb
  unfold pairedKernelOK
  dsimp only at hb ⊢
  rcases h with h | h
  · simpa only [if_pos h] using hb
  · simpa only [if_pos h] using hb

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric


theorem p2m_s2_row_0_0 : pairedMarkedCaseOK 2 0 0 = true := by decide +kernel
theorem p2m_s2_row_0_1 : pairedMarkedCaseOK 2 0 1 = true := by decide +kernel
theorem p2m_s2_row_0_2 : pairedMarkedCaseOK 2 0 2 = true := by decide +kernel
theorem p2m_s2_row_0_3 : pairedMarkedCaseOK 2 0 3 = true := by decide +kernel
theorem p2m_s2_row_0_4 : pairedMarkedCaseOK 2 0 4 = true := by decide +kernel
theorem p2m_s2_row_0_5 : pairedMarkedCaseOK 2 0 5 = true := by decide +kernel
theorem p2m_s2_row_0_6 : pairedMarkedCaseOK 2 0 6 = true := by decide +kernel
theorem p2m_s2_row_0_7 : pairedMarkedCaseOK 2 0 7 = true := by decide +kernel
theorem p2m_s2_row_0_8 : pairedMarkedCaseOK 2 0 8 = true := by decide +kernel
theorem p2m_s2_row_0_9 : pairedMarkedCaseOK 2 0 9 = true := by decide +kernel
theorem p2m_s2_row_0_10 : pairedMarkedCaseOK 2 0 10 = true := by decide +kernel
theorem p2m_s2_row_0_11 : pairedMarkedCaseOK 2 0 11 = true := by decide +kernel
theorem p2m_s2_good_0 : pairedGainOK 2 (gainA 0) (gainC 0) = true := by
  apply p2m_s2_pairedGainOK_of_cases (t := 2) (code := 0)
  · decide +kernel
  · intro m hm
    change m < 12 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_s2_row_0_0
    · exact p2m_s2_row_0_1
    · exact p2m_s2_row_0_2
    · exact p2m_s2_row_0_3
    · exact p2m_s2_row_0_4
    · exact p2m_s2_row_0_5
    · exact p2m_s2_row_0_6
    · exact p2m_s2_row_0_7
    · exact p2m_s2_row_0_8
    · exact p2m_s2_row_0_9
    · exact p2m_s2_row_0_10
    · exact p2m_s2_row_0_11
theorem p2m_s2_row_1_0 : pairedMarkedCaseOK 2 1 0 = true := by decide +kernel
theorem p2m_s2_row_1_1 : pairedMarkedCaseOK 2 1 1 = true := by decide +kernel
theorem p2m_s2_row_1_2 : pairedMarkedCaseOK 2 1 2 = true := by decide +kernel
theorem p2m_s2_row_1_3 : pairedMarkedCaseOK 2 1 3 = true := by decide +kernel
theorem p2m_s2_row_1_4 : pairedMarkedCaseOK 2 1 4 = true := by decide +kernel
theorem p2m_s2_row_1_5 : pairedMarkedCaseOK 2 1 5 = true := by decide +kernel
theorem p2m_s2_row_1_6 : pairedMarkedCaseOK 2 1 6 = true := by decide +kernel
theorem p2m_s2_row_1_7 : pairedMarkedCaseOK 2 1 7 = true := by decide +kernel
theorem p2m_s2_row_1_8 : pairedMarkedCaseOK 2 1 8 = true := by decide +kernel
theorem p2m_s2_row_1_9 : pairedMarkedCaseOK 2 1 9 = true := by decide +kernel
theorem p2m_s2_good_1 : pairedGainOK 2 (gainA 1) (gainC 1) = true := by
  apply p2m_s2_pairedGainOK_of_cases (t := 2) (code := 1)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_s2_row_1_0
    · exact p2m_s2_row_1_1
    · exact p2m_s2_row_1_2
    · exact p2m_s2_row_1_3
    · exact p2m_s2_row_1_4
    · exact p2m_s2_row_1_5
    · exact p2m_s2_row_1_6
    · exact p2m_s2_row_1_7
    · exact p2m_s2_row_1_8
    · exact p2m_s2_row_1_9
theorem p2m_s2_row_2_0 : pairedMarkedCaseOK 2 2 0 = true := by decide +kernel
theorem p2m_s2_row_2_1 : pairedMarkedCaseOK 2 2 1 = true := by decide +kernel
theorem p2m_s2_row_2_2 : pairedMarkedCaseOK 2 2 2 = true := by decide +kernel
theorem p2m_s2_row_2_3 : pairedMarkedCaseOK 2 2 3 = true := by decide +kernel
theorem p2m_s2_row_2_4 : pairedMarkedCaseOK 2 2 4 = true := by decide +kernel
theorem p2m_s2_row_2_5 : pairedMarkedCaseOK 2 2 5 = true := by decide +kernel
theorem p2m_s2_row_2_6 : pairedMarkedCaseOK 2 2 6 = true := by decide +kernel
theorem p2m_s2_row_2_7 : pairedMarkedCaseOK 2 2 7 = true := by decide +kernel
theorem p2m_s2_good_2 : pairedGainOK 2 (gainA 2) (gainC 2) = true := by
  apply p2m_s2_pairedGainOK_of_cases (t := 2) (code := 2)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_s2_row_2_0
    · exact p2m_s2_row_2_1
    · exact p2m_s2_row_2_2
    · exact p2m_s2_row_2_3
    · exact p2m_s2_row_2_4
    · exact p2m_s2_row_2_5
    · exact p2m_s2_row_2_6
    · exact p2m_s2_row_2_7
theorem p2m_s2_good_4 : pairedGainOK 2 (gainA 4) (gainC 4) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 4) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_5 : pairedGainOK 2 (gainA 5) (gainC 5) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 5) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_7 : pairedGainOK 2 (gainA 7) (gainC 7) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 7) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_10 : pairedGainOK 2 (gainA 10) (gainC 10) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 10) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_row_13_0 : pairedMarkedCaseOK 2 13 0 = true := by decide +kernel
theorem p2m_s2_row_13_1 : pairedMarkedCaseOK 2 13 1 = true := by decide +kernel
theorem p2m_s2_row_13_2 : pairedMarkedCaseOK 2 13 2 = true := by decide +kernel
theorem p2m_s2_row_13_3 : pairedMarkedCaseOK 2 13 3 = true := by decide +kernel
theorem p2m_s2_row_13_4 : pairedMarkedCaseOK 2 13 4 = true := by decide +kernel
theorem p2m_s2_row_13_5 : pairedMarkedCaseOK 2 13 5 = true := by decide +kernel
theorem p2m_s2_row_13_6 : pairedMarkedCaseOK 2 13 6 = true := by decide +kernel
theorem p2m_s2_row_13_7 : pairedMarkedCaseOK 2 13 7 = true := by decide +kernel
theorem p2m_s2_row_13_8 : pairedMarkedCaseOK 2 13 8 = true := by decide +kernel
theorem p2m_s2_row_13_9 : pairedMarkedCaseOK 2 13 9 = true := by decide +kernel
theorem p2m_s2_good_13 : pairedGainOK 2 (gainA 13) (gainC 13) = true := by
  apply p2m_s2_pairedGainOK_of_cases (t := 2) (code := 13)
  · decide +kernel
  · intro m hm
    change m < 10 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_s2_row_13_0
    · exact p2m_s2_row_13_1
    · exact p2m_s2_row_13_2
    · exact p2m_s2_row_13_3
    · exact p2m_s2_row_13_4
    · exact p2m_s2_row_13_5
    · exact p2m_s2_row_13_6
    · exact p2m_s2_row_13_7
    · exact p2m_s2_row_13_8
    · exact p2m_s2_row_13_9
theorem p2m_s2_row_14_0 : pairedMarkedCaseOK 2 14 0 = true := by decide +kernel
theorem p2m_s2_row_14_1 : pairedMarkedCaseOK 2 14 1 = true := by decide +kernel
theorem p2m_s2_row_14_2 : pairedMarkedCaseOK 2 14 2 = true := by decide +kernel
theorem p2m_s2_row_14_3 : pairedMarkedCaseOK 2 14 3 = true := by decide +kernel
theorem p2m_s2_row_14_4 : pairedMarkedCaseOK 2 14 4 = true := by decide +kernel
theorem p2m_s2_row_14_5 : pairedMarkedCaseOK 2 14 5 = true := by decide +kernel
theorem p2m_s2_row_14_6 : pairedMarkedCaseOK 2 14 6 = true := by decide +kernel
theorem p2m_s2_row_14_7 : pairedMarkedCaseOK 2 14 7 = true := by decide +kernel
theorem p2m_s2_good_14 : pairedGainOK 2 (gainA 14) (gainC 14) = true := by
  apply p2m_s2_pairedGainOK_of_cases (t := 2) (code := 14)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_s2_row_14_0
    · exact p2m_s2_row_14_1
    · exact p2m_s2_row_14_2
    · exact p2m_s2_row_14_3
    · exact p2m_s2_row_14_4
    · exact p2m_s2_row_14_5
    · exact p2m_s2_row_14_6
    · exact p2m_s2_row_14_7
theorem p2m_s2_good_16 : pairedGainOK 2 (gainA 16) (gainC 16) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 16) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_17 : pairedGainOK 2 (gainA 17) (gainC 17) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 17) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_19 : pairedGainOK 2 (gainA 19) (gainC 19) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 19) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_22 : pairedGainOK 2 (gainA 22) (gainC 22) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 22) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_row_26_0 : pairedMarkedCaseOK 2 26 0 = true := by decide +kernel
theorem p2m_s2_row_26_1 : pairedMarkedCaseOK 2 26 1 = true := by decide +kernel
theorem p2m_s2_row_26_2 : pairedMarkedCaseOK 2 26 2 = true := by decide +kernel
theorem p2m_s2_row_26_3 : pairedMarkedCaseOK 2 26 3 = true := by decide +kernel
theorem p2m_s2_row_26_4 : pairedMarkedCaseOK 2 26 4 = true := by decide +kernel
theorem p2m_s2_row_26_5 : pairedMarkedCaseOK 2 26 5 = true := by decide +kernel
theorem p2m_s2_row_26_6 : pairedMarkedCaseOK 2 26 6 = true := by decide +kernel
theorem p2m_s2_row_26_7 : pairedMarkedCaseOK 2 26 7 = true := by decide +kernel
theorem p2m_s2_good_26 : pairedGainOK 2 (gainA 26) (gainC 26) = true := by
  apply p2m_s2_pairedGainOK_of_cases (t := 2) (code := 26)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_s2_row_26_0
    · exact p2m_s2_row_26_1
    · exact p2m_s2_row_26_2
    · exact p2m_s2_row_26_3
    · exact p2m_s2_row_26_4
    · exact p2m_s2_row_26_5
    · exact p2m_s2_row_26_6
    · exact p2m_s2_row_26_7
theorem p2m_s2_good_28 : pairedGainOK 2 (gainA 28) (gainC 28) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 28) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_29 : pairedGainOK 2 (gainA 29) (gainC 29) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 29) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_31 : pairedGainOK 2 (gainA 31) (gainC 31) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 31) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_34 : pairedGainOK 2 (gainA 34) (gainC 34) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 34) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_row_39_0 : pairedMarkedCaseOK 2 39 0 = true := by decide +kernel
theorem p2m_s2_row_39_1 : pairedMarkedCaseOK 2 39 1 = true := by decide +kernel
theorem p2m_s2_row_39_2 : pairedMarkedCaseOK 2 39 2 = true := by decide +kernel
theorem p2m_s2_row_39_3 : pairedMarkedCaseOK 2 39 3 = true := by decide +kernel
theorem p2m_s2_row_39_4 : pairedMarkedCaseOK 2 39 4 = true := by decide +kernel
theorem p2m_s2_row_39_5 : pairedMarkedCaseOK 2 39 5 = true := by decide +kernel
theorem p2m_s2_row_39_6 : pairedMarkedCaseOK 2 39 6 = true := by decide +kernel
theorem p2m_s2_row_39_7 : pairedMarkedCaseOK 2 39 7 = true := by decide +kernel
theorem p2m_s2_good_39 : pairedGainOK 2 (gainA 39) (gainC 39) = true := by
  apply p2m_s2_pairedGainOK_of_cases (t := 2) (code := 39)
  · decide +kernel
  · intro m hm
    change m < 8 at hm
    have h : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2m_s2_row_39_0
    · exact p2m_s2_row_39_1
    · exact p2m_s2_row_39_2
    · exact p2m_s2_row_39_3
    · exact p2m_s2_row_39_4
    · exact p2m_s2_row_39_5
    · exact p2m_s2_row_39_6
    · exact p2m_s2_row_39_7
theorem p2m_s2_good_40 : pairedGainOK 2 (gainA 40) (gainC 40) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 40) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_41 : pairedGainOK 2 (gainA 41) (gainC 41) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 41) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_43 : pairedGainOK 2 (gainA 43) (gainC 43) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 43) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_46 : pairedGainOK 2 (gainA 46) (gainC 46) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 46) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_52 : pairedGainOK 2 (gainA 52) (gainC 52) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 52) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_53 : pairedGainOK 2 (gainA 53) (gainC 53) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 53) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_55 : pairedGainOK 2 (gainA 55) (gainC 55) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 55) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_58 : pairedGainOK 2 (gainA 58) (gainC 58) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 58) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_65 : pairedGainOK 2 (gainA 65) (gainC 65) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 65) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_67 : pairedGainOK 2 (gainA 67) (gainC 67) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 67) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_70 : pairedGainOK 2 (gainA 70) (gainC 70) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 70) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_78 : pairedGainOK 2 (gainA 78) (gainC 78) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 78) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_79 : pairedGainOK 2 (gainA 79) (gainC 79) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 79) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_82 : pairedGainOK 2 (gainA 82) (gainC 82) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 82) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_91 : pairedGainOK 2 (gainA 91) (gainC 91) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 91) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_93 : pairedGainOK 2 (gainA 93) (gainC 93) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 93) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_104 : pairedGainOK 2 (gainA 104) (gainC 104) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 104) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_105 : pairedGainOK 2 (gainA 105) (gainC 105) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 105) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_117 : pairedGainOK 2 (gainA 117) (gainC 117) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 117) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_118 : pairedGainOK 2 (gainA 118) (gainC 118) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 118) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_130 : pairedGainOK 2 (gainA 130) (gainC 130) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 130) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_131 : pairedGainOK 2 (gainA 131) (gainC 131) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 131) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_good_143 : pairedGainOK 2 (gainA 143) (gainC 143) = true := by
  exact p2m_s2_pairedGainOK_easy (t := 2) (code := 143) (by decide +kernel) (by decide +kernel)
theorem p2m_s2_checked (code : Nat) (h : code ∈ pairedCodes2) :
    pairedGainOK 2 (gainA code) (gainC code) = true := by
  simp only [pairedCodes2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2m_s2_good_0
  · exact p2m_s2_good_1
  · exact p2m_s2_good_2
  · exact p2m_s2_good_4
  · exact p2m_s2_good_5
  · exact p2m_s2_good_7
  · exact p2m_s2_good_10
  · exact p2m_s2_good_13
  · exact p2m_s2_good_14
  · exact p2m_s2_good_16
  · exact p2m_s2_good_17
  · exact p2m_s2_good_19
  · exact p2m_s2_good_22
  · exact p2m_s2_good_26
  · exact p2m_s2_good_28
  · exact p2m_s2_good_29
  · exact p2m_s2_good_31
  · exact p2m_s2_good_34
  · exact p2m_s2_good_39
  · exact p2m_s2_good_40
  · exact p2m_s2_good_41
  · exact p2m_s2_good_43
  · exact p2m_s2_good_46
  · exact p2m_s2_good_52
  · exact p2m_s2_good_53
  · exact p2m_s2_good_55
  · exact p2m_s2_good_58
  · exact p2m_s2_good_65
  · exact p2m_s2_good_67
  · exact p2m_s2_good_70
  · exact p2m_s2_good_78
  · exact p2m_s2_good_79
  · exact p2m_s2_good_82
  · exact p2m_s2_good_91
  · exact p2m_s2_good_93
  · exact p2m_s2_good_104
  · exact p2m_s2_good_105
  · exact p2m_s2_good_117
  · exact p2m_s2_good_118
  · exact p2m_s2_good_130
  · exact p2m_s2_good_131
  · exact p2m_s2_good_143
theorem p2m_s2_loss : ∀ i j : Fin 12, i ≤ j → pairedLossWitnessOK 2 i j := by decide +kernel
end Lean2144209.Numeric212

open Lean2144209.Numeric212 in
theorem SensitivityCampaign.pairedNumeric2144209_2 :
    (∀ code ∈ Lean2144209.Numeric212.pairedCodes2,
      Lean2144209.Numeric212.pairedGainOK 2 (Lean2144209.Numeric212.gainA code)
        (Lean2144209.Numeric212.gainC code) = true) ∧
    (∀ i j : Fin 12, i ≤ j → Lean2144209.Numeric212.pairedLossWitnessOK 2 i j) :=
  ⟨p2m_s2_checked, p2m_s2_loss⟩
