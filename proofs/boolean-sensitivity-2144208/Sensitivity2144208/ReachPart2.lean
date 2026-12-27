module

public import Sensitivity2144208.UnaryCert
public import Sensitivity2144208.UnaryNumerics0
public import Sensitivity2144208.PairedCert
public import Sensitivity2144208.PairedNumeric1
public import Sensitivity2144208.PairedNumeric2
public import Sensitivity2144208.PairedNumeric3
public import Sensitivity2144208.PairedNumeric4
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
public import Mathlib.Data.List.Pairwise
public import Init.Data.Nat.Bitwise.Lemmas
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Positivity
public import Sensitivity2144208.SignedOrdinary89
public import Sensitivity2144208.SignedSources89
public import Sensitivity2144208.SignedOrdinary181Part2
public import Sensitivity2144208.SignedSources181
public import Std
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.GCongr
public import Sensitivity2144208.Defs
public import Mathlib.Order.Fin.Basic
public import Sensitivity2144208.Paley2699
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pi
public import Sensitivity2144208.ReachPart1

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Source module: Unary144OrdinaryBound
namespace Lean2144209.Unary212

open scoped BigOperators Classical
open Lean2144209.Numeric212

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem ordinaryMarked_ge_high (t : Nat) (w s : Spec) :
    ordinaryHigh t w s ≤ ordinaryMarked t w s := by
  unfold ordinaryHigh
  generalize hc : min (w.target 0) (s.target 0) = m
  have bound (r : Nat) (hr : r < m) :
      (if s.soft ≤ r then unaryRise t r (s.target 0) else 0) ≤ ordinaryMarked t w s := by
    have hvalid : r < min (w.target 0) (s.target 0) := by omega
    split
    · rename_i active
      by_cases hz : unaryRise t r (s.target 0) = 0
      · simp [hz]
      · exact (Nat.le_add_right _ _).trans (ordinaryMarked_le hvalid active hz)
    · exact Nat.zero_le _
  have run (n : Nat) (hn : n ≤ m) :
      Numeric.maxN n (fun r => if s.soft ≤ r then unaryRise t r (s.target 0) else 0)
        ≤ ordinaryMarked t w s := by
    induction n with
    | zero => simp [Numeric.maxN]
    | succ n ih =>
      simp only [Numeric.maxN,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,max_le_iff]
      change Numeric.maxN n _ ≤ _ ∧ _
      exact ⟨ih (by omega),bound n (by omega)⟩
  exact run m le_rfl

theorem ordinary_input_rise (t : Nat) {child : (I → Bool) → Nat}
    (H : BoundsProfile 12 child (up t) (down t)) {x : I → Bool} {T : Nat}
    (hp : 0 < T) (hb : T ≤ 12) (h : child x < T) :
    (rising child x (T-1)).card ≤ unaryRise t (child x) T := by
  unfold unaryRise
  apply H.1
  · omega
  · omega
  · omega

theorem ordinary_input_drop (t : Nat) {child : (I → Bool) → Nat}
    (H : BoundsProfile 12 child (up t) (down t)) {x : I → Bool} {S : Nat}
    (hp : 0 < S) (hb : child x ≤ 12) (h : S ≤ child x) :
    (falling child x (S-1)).card ≤ unaryDrop t S (child x) := by
  unfold unaryDrop intervalEntry
  have hz : 0 < child x := hp.trans_le h
  have hs : S-1 ≤ child x-1 := by omega
  have hr : child x-1 < 12 := by omega
  have hx : child x = child x-1+1 := by omega
  simp only [if_pos (show 0 < S ∧ S ≤ child x ∧ child x ≤ 12 from ⟨hp,h,hb⟩)]
  exact H.2 x _ _ hs hr hx

/- Two disjoint cohorts and a subset of the second with its additional event charge. -/
theorem sum_marked_fee (A M : Finset V) (subset : M ⊆ A) (f : V → Nat)
    (high marked : Nat) (hle : high ≤ marked)
    (boundM : ∀ x ∈ M, f x ≤ marked)
    (bound : ∀ x ∈ A, x ∉ M → f x ≤ high) :
    ∑ x ∈ A, f x ≤ A.card*high + M.card*(marked-high) := by
  have dis : Disjoint (A \ M) M :=
    Finset.disjoint_left.mpr fun v hv hm => (Finset.mem_sdiff.mp hv).2 hm
  have hSplit : A \ M ∪ M = A := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have sumEq := Finset.sum_union (f := f) dis
  have sizeEq := Finset.card_union_of_disjoint dis
  rw [hSplit] at sumEq sizeEq
  have hs : (∑ v ∈ A \ M, f v) ≤ (A \ M).card*high := by
    calc
      _ ≤ ∑ _v ∈ A \ M, high := Finset.sum_le_sum fun v hv =>
        bound v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
      _ = _ := by simp
  have hm : (∑ v ∈ M, f v) ≤ M.card*marked := by
    calc
      _ ≤ ∑ _v ∈ M, marked := Finset.sum_le_sum boundM
      _ = _ := by simp
  calc
    _ ≤ (A \ M).card*high + M.card*marked := by omega
    _ = _ := by
      have he : marked-high+high=marked := by omega
      have hmul := congrArg (M.card * ·) he
      rw [Nat.mul_add] at hmul
      rw [sizeEq,Nat.add_mul]
      omega

end Lean2144209.Unary212

-- Source module: Unary144OrdinaryGain
namespace Lean2144209.Unary212

open scoped BigOperators Classical
open Lean2144209.Numeric212
set_option maxHeartbeats 625000

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/- A strict cap on candidates with few outward arcs to a fixed active set.
The second field covers the cycle case where the three active heads have
at most one outgoing failure apiece. -/
structure OrdinaryCaps (g : Graph V) : Prop where
  prefixBound : ∀ (A : Finset V) (q : Nat),
    (Finset.univ.filter fun v => v ∉ A ∧ inside g.out A v ≤ q).card
      ≤ Graph212.paleyCap A.card q
  cycle : ∀ (A : Finset V), A.card = 3 →
    (∀ v ∈ A, inside g.out A v ≤ 1) →
    (Finset.univ.filter fun v => v ∉ A ∧ inside g.out A v ≤ 1).card
      ≤ Graph212.paleyCycleCap

theorem low_card_cap (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (caps : OrdinaryCaps g) (p : Cohorts g w s r) :
    p.low.card ≤ ordinaryCap s.quota p.marker.card p.high.card (externalHeads g w s r p).card := by
  let E := externalHeads g w s r p
  let H := p.marker ∪ p.high
  let A := H ∪ E
  have hd : Disjoint p.marker p.high := (p.high_marker_disjoint g o).symm
  have he : Disjoint H E := Finset.disjoint_left.mpr fun v h mem => (external_mem g p mem).1 h
  have cardH : H.card=p.marker.card+p.high.card := Finset.card_union_of_disjoint hd
  have cardA : A.card=p.marker.card+p.high.card+E.card := by
    rw [show A.card = H.card+E.card from Finset.card_union_of_disjoint he,cardH]
  have hactive : ∀ v ∈ A, s.soft ≤ r v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · rcases Finset.mem_union.mp hv with hv|hv
      · exact o.active.trans ((p.marker_defs v).mp hv).1
      · exact ((p.high_defs v).mp hv).1
    · exact (external_mem g p hv).2.1
  have sub : p.low ⊆ (Finset.univ.filter fun v => v ∉ A ∧ inside g.out A v ≤ s.quota) := by
    intro v hv
    have h := (p.low_defs v).mp hv
    have no : v ∉ A := fun ha => (Nat.not_le_of_lt h.1) (hactive v ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,no,
      (ordinary_count_subset g.out r A hactive v).trans h.2.2⟩
  have plain := (Finset.card_le_card sub).trans (caps.prefixBound A s.quota)
  rw [cardA] at plain
  unfold ordinaryCap
  dsimp only
  split
  · rename_i special
    rcases special with ⟨one,zero,three,none⟩
    have emptyM : p.marker = ∅ := Finset.card_eq_zero.mp zero
    have emptyE : E = ∅ := Finset.card_eq_zero.mp none
    have equal : A=p.high := by simp [A,H,emptyM,emptyE]
    have cap3 := caps.cycle A (by rw [equal,three]) (fun v hv => by
      rw [equal] at hv ⊢
      exact (ordinary_count_subset g.out r p.high
        (fun v h => ((p.high_defs v).mp h).1) v).trans (one ▸ ((p.high_defs v).mp hv).2.2.1))
    rw [one] at sub
    exact le_min plain ((Finset.card_le_card sub).trans cap3)
  · exact plain

noncomputable def relevantMarker (g : Graph V) (w s : Spec) (r : V → Nat)
    (p : Cohorts g w s r) (v : V) : Prop :=
  w.soft ≤ r v ∧ ∃ a ∈ p.marker, v ∈ g.out a

theorem rising_le_ordinaryRaw (g : Graph V) (tournament : Tournament g.out)
    (caps : OrdinaryCaps g) (recipe : Fin 12 → Spec) (hn : Nested g recipe)
    (valid : ∀ j, Valid 12 (recipe j))
    (child : (I → Bool) → Nat) (child_le : ∀ x, child x ≤ 12)
    (t : Nat) (scale : Nat)
    (hp : BoundsProfile 12 child (fun i j => scale*up t i j) (fun i j => scale*down t i j))
    (x : V × I → Bool) (a c : Fin 12) (o : Ordinary 12 (recipe a) (recipe c))
    (old : ¬ levelWins g (recipe a) (socketRanks child x)) :
    (rising (compose g recipe child) x c).card ≤ scale*ordinaryRaw t (recipe a) (recipe c) := by
  classical
  let w := recipe a
  let s := recipe c
  have targetOrder : w.target 0 ≤ s.target 0 := o.target
  let r := socketRanks child x
  let p := cohorts g w s r (fun v => unaryRise t (r v) (s.target 0) ≠ 0)
  let own (v : V) := rising child (socketInput x v) (s.target 0-1)
  let fall (v : V) := falling child (socketInput x v) (s.soft-1)
  let ownActive (v : V) := v ∈ p.low ∨ v ∈ p.high
  let repairActive (v : V) := relevantMarker g w s r p v
  let charge (v : V) := (if ownActive v then own v else ∅) ∪ (if repairActive v then fall v else ∅)
  have cover (v : V) (b : I) (mem : (v,b) ∈ rising (compose g recipe child) x c) : b ∈ charge v := by
    have hh := (Finset.mem_filter.mp mem).2
    unfold compose at hh
    obtain ⟨z,hz⟩ := (levelWins_iff_le_rank g recipe hn _ _).mpr hh
    let next := socketRanks child (flip x {(v,b)})
    have away : ∀ u, u ≠ v → next u = r u := by
      intro u hu
      unfold next
      rw [socketRanks_flip, Function.update_of_ne hu]
    have hs : next v = child (flip (socketInput x v) {b}) := by
      unfold next
      rw [socketRanks_flip,Function.update_self]
    have includeOwn (hEq : v=z) (small : r z < w.target 0) (hit : s.target 0 ≤ next v) :
        p.highEnabled z := by
      subst z
      have pT : 0 < s.target 0 := (valid c).target_pos _ (Nat.zero_le _)
      have top : s.target 0 ≤ 12 := (valid c).target_le _ (Nat.zero_le _)
      have mem : b ∈ own v := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [←hs]
        omega
      have ub := hp.1 (socketInput x v) (r v) (s.target 0-1)
        (by have ht := o.target; omega) (by omega) (by change r v < r v+1; omega)
      change (own v).card ≤ scale*(unaryRise t (r v) (s.target 0)) at ub
      by_contra H0
      change ¬(unaryRise t (r v) (s.target 0) ≠ 0) at H0
      simp only [not_not] at H0
      rw [H0,Nat.mul_zero] at ub
      have hn := Finset.card_pos.mpr ⟨b,mem⟩
      omega
    have hrank (i : V) : r i ≤ 12 := child_le (socketInput x i)
    have hnext (i : V) : next i ≤ 12 := child_le (socketInput (flip x {(v,b)}) i)
    have o' : Ordinary 12 w s := o
    have zold : ¬ rowWins g w r z := fun h => old ⟨z,h⟩
    have znew : rowWins g s next z := by
      change rowWins g (recipe c) (socketRanks child (flip x {(v,b)})) z
      have flipEq (Da Db : DecidableEq (V × I)) :
          @flip _ Da x {(v,b)} = @flip _ Db x {(v,b)} := by
        rw [Subsingleton.elim Da Db]
      convert hz using 2 <;> apply flipEq
    obtain hself|hguard := repair_in_cohorts g o' hrank hnext p away zold znew includeOwn
    · obtain ⟨same,act,imp⟩ := hself
      subst z
      apply Finset.mem_union_left
      have ha : ownActive v := act
      rw [if_pos ha]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change s.target 0 - 1 + 1 ≤ child (flip (socketInput x v) {b})
      rw [←hs]
      have hT : 0 < s.target 0 := (valid c).target_pos _ (Nat.zero_le _)
      omega
    · obtain ⟨marker,test,act,imp⟩ := hguard
      apply Finset.mem_union_right
      have found : repairActive v := ⟨act,z,marker,test⟩
      simp only [if_pos found]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change child (flip (socketInput x v) {b}) < s.soft-1+1
      rw [←hs]
      have spos : 0 < s.soft := (valid c).soft_pos
      omega
  have card := card_le_socket_sum _ charge cover
  let E := externalHeads g w s r p
  let J := internalHeads g p.marker
  let M := simultaneousHeads g w s r p
  let m := p.marker.card
  let u := p.high.card
  let e := E.card
  let high := ordinaryHigh t w s
  let marked := ordinaryMarked t w s
  have posT : 0 < s.target 0 := (valid c).target_pos _ (Nat.zero_le _)
  have topT : s.target 0 ≤ 12 := (valid c).target_le _ (Nat.zero_le _)
  have posS : 0 < s.soft := (valid c).soft_pos
  have rh (v : V) : r v ≤ 12 := child_le _
  have own_bound (v : V) (hv : r v < w.target 0) :
      (own v).card ≤ scale*unaryRise t (r v) (s.target 0) := by
    unfold own
    unfold unaryRise
    have h1 : r v ≤ s.target 0-1 := by omega
    have h2 : s.target 0-1 < 12 := by omega
    have h3 : child (socketInput x v) < r v+1 := by change r v < r v+1; omega
    exact hp.1 _ _ _ h1 h2 h3
  have drop_bound (v : V) (ha : s.soft ≤ r v) :
      (fall v).card ≤ scale*unaryDrop t s.soft (r v) := by
    have h := hp.2 (socketInput x v) (s.soft-1) (r v-1) (by omega) (by have h := rh v; omega)
      (by change r v=r v-1+1; omega)
    simpa [fall,unaryDrop,intervalEntry,posS,ha,rh] using h
  have low_price (v : V) (hv : v ∈ p.low) :
      (own v).card ≤ scale*ordinaryLow t w s := by
    obtain ⟨quiet,small,_⟩ := (p.low_defs v).mp hv
    have hh : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    exact (own_bound v small).trans (Nat.mul_le_mul_left _ (ordinaryLow_le hh quiet))
  have high_price (v : V) (hv : v ∈ p.high) :
      (own v).card ≤ scale*high := by
    obtain ⟨active,small,_⟩ := (p.high_defs v).mp hv
    have hh : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    exact (own_bound v small).trans (Nat.mul_le_mul_left _ (ordinaryHigh_le hh active))
  -- Restricting to vertices with a possible positive profile is harmless.
  let extra (v : V) := if repairActive v then (fall v).card else 0
  let highFee (v : V) := (own v).card+extra v
  have high_plain (v : V) (hv : v ∈ p.high) (notM : v ∉ M) : highFee v ≤ scale*high := by
    have impossible : ¬ repairActive v := by
      intro a
      exact notM (Finset.mem_filter.mpr ⟨hv,a.2⟩)
    simpa [highFee,extra,impossible] using high_price v hv
  have hMarked := ordinaryMarked_ge_high t w s
  have high_special (v : V) (hv : v ∈ M) : highFee v ≤ scale*marked := by
    have highMem : v ∈ p.high := card_heads_out_subset _ _ _ hv
    obtain ⟨active,small,_,nz⟩ := (p.high_defs v).mp highMem
    have validR : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    by_cases act : repairActive v
    · have rankOld : w.soft ≤ r v := act.1
      have nonzero : unaryRise t (r v) (s.target 0) ≠ 0 := nz
      have hh := ordinaryMarked_le (t:=t) validR active nonzero
      simp only [if_pos rankOld] at hh
      have sides := Nat.add_le_add (own_bound v small) (drop_bound v active)
      rw [←Nat.mul_add] at sides
      exact (by simpa [highFee,extra,act] using sides : highFee v ≤ _).trans (Nat.mul_le_mul_left _ hh)
    · simpa [highFee,extra,act] using (high_price v highMem).trans (Nat.mul_le_mul_left scale hMarked)
  have hnonzero : high = 0 → u = 0 := by
    intro zero
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨active,small,_,nz⟩ := (p.high_defs v).mp hv
    have hh : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    have hp' : unaryRise t (r v) (s.target 0) ≤ high := ordinaryHigh_le hh active
    exact nz (Nat.eq_zero_of_le_zero (zero ▸ hp'))
  have hdis : Disjoint p.marker p.high := (p.high_marker_disjoint g o).symm
  have notLow (v : V) (hv : v ∈ p.low) :
      v ∉ p.high ∧ v ∉ p.marker ∧ v ∉ E ∧ ¬ repairActive v := by
    have hm := ((p.low_defs v).mp hv).1
    refine ⟨fun hm' => ?_,fun hm' => ?_,fun hm' => ?_,fun hm' => ?_⟩
    · exact (Nat.not_le_of_lt hm) ((p.high_defs v).mp hm').1
    · exact (Nat.not_le_of_lt hm) (o.active.trans ((p.marker_defs v).mp hm').1)
    · exact (Nat.not_le_of_lt hm) (external_mem _ p hm').2.1
    · exact (Nat.not_le_of_lt hm) (o.cutoff.trans hm'.1)
  have noOwn (v : V) (hv : repairActive v) (notG : v ∉ p.marker) (notH : v ∉ p.high) :
      v ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,
      o.cutoff.trans hv.1⟩,hv.2⟩
    simpa using And.intro notG notH
  let bill (v : V) :=
    (if v ∈ p.low then (own v).card else 0) +
    (if v ∈ p.high then highFee v else 0) +
    (if v ∈ J then extra v else 0) +
    (if v ∈ E then extra v else 0)
  have charges (v : V) : (charge v).card ≤ bill v := by
    by_cases low : v ∈ p.low
    · have hn := notLow v low
      have hJ : v ∉ J := fun h => hn.2.1 (card_heads_out_subset _ _ _ h)
      have ho : ownActive v := .inl low
      simp [bill,charge,low,hn.1,hn.2.2.1,hn.2.2.2,hJ,ho]
    · by_cases hh : v ∈ p.high
      · have ho : ownActive v := .inr hh
        have union := Finset.card_union_le (own v) (if repairActive v then fall v else ∅)
        have eq : (if repairActive v then fall v else ∅).card = extra v := by
          by_cases act : repairActive v <;> simp [extra,act]
        rw [show charge v = own v ∪ (if repairActive v then fall v else ∅) by simp [charge,ho]]
        refine union.trans ?_
        rw [eq]
        unfold bill highFee
        simp only [if_neg low,if_pos hh,Nat.zero_add]
        omega
      · have oh : ¬ ownActive v := fun x => x.elim low hh
        by_cases act : repairActive v
        · by_cases gm : v ∈ p.marker
          · have hJ : v ∈ J := Finset.mem_filter.mpr ⟨gm,act.2⟩
            simp [charge,oh,act,bill,low,hh,hJ,extra]
          · have hE := noOwn v act gm hh
            simp [charge,oh,act,bill,low,hh,hE,extra]
        · simp [charge,oh,act]
  have lowSum : (∑ v ∈ p.low,(own v).card) ≤
      p.low.card*(scale*ordinaryLow t w s) := by
    simpa using Finset.sum_le_sum (s:=p.low) (fun v hv => low_price v hv)
  have highSum := sum_marked_fee p.high M (card_heads_out_subset _ _ _) highFee
    (scale*high) (scale*marked) (Nat.mul_le_mul_left _ hMarked) high_special high_plain
  have j_price (v : V) (hv : v ∈ J) : extra v ≤ scale*ordinaryInternal t w s := by
    by_cases act : repairActive v
    · have mm : v ∈ p.marker := card_heads_out_subset _ _ _ hv
      have br := ((p.marker_defs v).mp mm).1
      have dd := unaryDrop_le_tail (t:=t) (threshold:=s.soft) (base:=max w.soft (s.target 0))
        (r:=r v) (max_le act.1 br) (rh v)
      simpa [extra,act,ordinaryInternal] using
        (drop_bound v (o.cutoff.trans act.1)).trans (Nat.mul_le_mul_left scale dd)
    · simp [extra,act]
  have e_price (v : V) (_hv : v ∈ E) : extra v ≤ scale*ordinaryExternal t w s := by
    by_cases act : repairActive v
    · have dd := unaryDrop_le_tail (t:=t) (threshold:=s.soft) act.1 (rh v)
      simpa [extra,act,ordinaryExternal] using
        (drop_bound v (o.cutoff.trans act.1)).trans (Nat.mul_le_mul_left scale dd)
    · simp [extra,act]
  have jSum : (∑ v ∈ J,extra v) ≤ J.card*(scale*ordinaryInternal t w s) := by
    simpa using Finset.sum_le_sum (s:=J) (fun v hv => j_price v hv)
  have eSum : (∑ v ∈ E,extra v) ≤ e*(scale*ordinaryExternal t w s) := by
    simpa [e] using Finset.sum_le_sum (s:=E) (fun v hv => e_price v hv)
  have hc := low_card_cap g o caps p
  have hJ := card_internal_le g tournament p.marker
  have hd := marker_degrees g o tournament p
  have hx := external_number_le g o tournament p
  have spare := cross_spare g o tournament p
  have badq : w.quota ≠ s.quota → m = 0 := by
    intro hn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hn ((p.marker_defs v).mp hv).2.2.2
  have feasible : OrdinaryFeasible w.quota s.quota high m u e := by
    refine ⟨hd.1,badq,hd.2,hnonzero,?_,?_,?_,?_⟩ <;>
      simp only [binom_two_eq] <;> first | exact hx.1 | exact spare | exact hx.2.1 | exact hx.2.2.1
  have collapse (A : Finset V) (f : V → Nat) :
      (∑ v, if v ∈ A then f v else 0) = ∑ v ∈ A,f v := by
    rw [←Finset.sum_filter]
    simp
  have whole : (∑ v, (charge v).card) ≤
      (∑ v ∈ p.low,(own v).card)+(∑ v ∈ p.high,highFee v)+
      (∑ v ∈ J,extra v)+(∑ v ∈ E,extra v) := by
    refine (Finset.sum_le_sum fun v _ => charges v).trans ?_
    simp only [bill,Finset.sum_add_distrib,collapse, le_refl]
  have lowTerm := lowSum.trans (Nat.mul_le_mul_right _ hc)
  have jTerm := jSum.trans (Nat.mul_le_mul_right _ hJ)
  have highTerm := highSum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx.2.2.2) _)
  have terms := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lowTerm highTerm) jTerm) eSum
  have stated : (∑ v ∈ p.low,(own v).card)+(∑ v ∈ p.high,highFee v)+
      (∑ v ∈ J,extra v)+(∑ v ∈ E,extra v) ≤ scale*ordinaryState t w s m u e := by
    have eq : scale*marked-scale*high = scale*(marked-high) :=
      (Nat.mul_sub_left_distrib scale marked high).symm
    simp only [eq] at terms
    refine terms.trans (le_of_eq ?_)
    unfold ordinaryState
    simp only [binom_two_eq]
    ring
  exact card.trans (whole.trans (stated.trans (Nat.mul_le_mul_left _ (ordinaryState_le_ordinaryRaw feasible))))

end Lean2144209.Unary212

-- Source module: Unary144ConcreteOrdinary
namespace Lean2144209.Concrete212

open Lean2144209.Unary212 Lean2144209.Graph212 Lean2144209.Numeric212

theorem inside_eq (H : Finset Paley) (v : Paley) :
    inside paleyOut H v = (paleyOut v ∩ H).card := by
  unfold inside
  congr 1

theorem unaryCaps : OrdinaryCaps unaryGraph := by
  refine ⟨?_,?_⟩
  · intro A q
    simpa [unaryGraph,inside_eq,prefixRows] using paleyPrefixCap_bound A q
  · intro A h ha
    have hh : ∀ v ∈ A, (paleyOut v ∩ A).card ≤ 1 := by
      simpa [unaryGraph,inside_eq] using ha
    simpa [unaryGraph,inside_eq,prefixRows] using paleyCycleCap_bound A h hh

theorem unaryTournament : Tournament unaryGraph.out :=
  ⟨paleyOut_loopless,paleyTournament⟩

theorem unary_ord_data :
    ∀ a c : Fin 12, a ≤ c → (unarySpecs c).hard = 13 →
      let w := unarySpecs a
      let s := unarySpecs c
      12 < w.hard ∧ 12 < s.hard ∧ s.soft ≤ w.soft ∧ s.quota ≤ w.quota ∧
        w.target 0 ≤ s.target 0 ∧ s.soft ≤ s.target 0 ∧
        (∀ d : Fin 5, d.val ≤ w.quota → w.target d.val = w.target 0) ∧
        (∀ d : Fin 5, d.val ≤ s.quota → s.target d.val = s.target 0) ∧
        w.quota < 5 ∧ s.quota < 5 := by
  decide +kernel

theorem unaryOrdinary (a c : Fin 12) (hac : a ≤ c) (hc : (unarySpecs c).hard = 13) :
    Ordinary 12 (unarySpecs a) (unarySpecs c) := by
  obtain ⟨hw,hs,cor,quo,tar,act,consW,consS,qW,qS⟩ := unary_ord_data a c hac hc
  exact ⟨hw,hs,cor,quo,tar,fun d h => consW ⟨d,h.trans_lt qW⟩ h,
    fun d h => consS ⟨d,h.trans_lt qS⟩ h,act⟩

end Lean2144209.Concrete212

-- Source module: Unary144Stage
namespace Lean2144209.Concrete212

open Lean2144209.Unary212 Lean2144209.Graph212 Lean2144209.Numeric212
open scoped Classical

/- The remaining warm transfer can be checked independently of the ordinary
gain and all loss cases. -/
def WarmTransfer212 : Prop :=
  ∀ {I : Type} [Fintype I] (child : (I → Bool) → Nat) (child_le : ∀ x, child x ≤ 12)
    (scale t : Nat) (ht : t = 0)
    (hp : BoundsProfile 12 child (fun i j => scale*up t i j) (fun i j => scale*down t i j))
    (x : Paley × I → Bool) (a c : Fin 12) (ac : a ≤ c)
    (hc : (unarySpecs c).hard ≠ 13)
    (ok : warmOK t (unarySpecs a) (unarySpecs c) (warmSummary t a c) = true)
    (old : ¬ Unary212.levelWins unaryGraph (unarySpecs a) (socketRanks child x)),
    (rising (compose unaryGraph unarySpecs child) x c).card ≤
      scale * warmRaw t (unarySpecs c).quota (warmSummary t a c)

theorem unaryStageTransfer (warm : WarmTransfer212) (t : Nat) (ht : t = 0) :
    StageBounds unaryGate t := by
  unfold StageBounds unaryGate
  apply Gate212.stageTransfer_ofUnary
  intro I _ child C child_le P
  apply profile_of_local
  · intro x i j ij old
    obtain ⟨a,c,ia,ac,cj,hcalc⟩ := unary_gain_witness ht ij
    have newOld : ¬ Unary212.levelWins unaryGraph (unarySpecs a) (socketRanks child x) :=
      fun h => old (unaryNested _ i a ia h)
    have different := Finset.card_le_card (rising_antitone (compose unaryGraph unarySpecs child) x cj)
    refine different.trans ?_
    by_cases isOrd : (unarySpecs c).hard = 13
    · rw [if_pos isOrd] at hcalc
      have core := rising_le_ordinaryRaw unaryGraph unaryTournament unaryCaps unarySpecs unaryNested
        unary_valid child child_le t C P x a c (unaryOrdinary a c ac isOrd) newOld
      exact core.trans (Nat.mul_le_mul_left _ hcalc)
    · rw [if_neg isOrd] at hcalc
      exact (warm child child_le C t ht P x a c ac isOrd hcalc.1 newOld).trans
        (Nat.mul_le_mul_left _ hcalc.2)
  · intro x i j ij ranks
    exact unaryConcreteLoss child child_le C t ht P x i j ij ranks

end Lean2144209.Concrete212

-- Source module: Final212
namespace Lean2144209.Concrete212

/- The graph tuple used by the five-stage profile certificate. -/
def signedStages212 : SignedStages :=
  ⟨Graph212.signed181, Graph212.signed89⟩

/- For integration, isolate the paired-stage transfers from the unary transfer. -/
theorem assembleStages212 (warm : WarmTransfer212)
    (pair :
      ∀ t : Fin 5, t.val % 5 ≠ 0 →
        StageBounds (stages signedStages212 t) t.val) :
    SensitivityCampaign.AchievesExponent (2.144208 : ℝ) := by
  apply achieve signedStages212
  intro t
  by_cases h : t.val % 5 = 0
  · have ts : t.val = 0 := by have := t.isLt; omega
    have he : t = 0 := Fin.ext ts
    rw [he]
    exact unaryStageTransfer warm 0 rfl
  · exact pair t h

end Lean2144209.Concrete212

-- Source module: Unary144WarmLocal
namespace Lean2144209.Unary212

open scoped Classical

variable {V : Type} [DecidableEq V]

/- A touched outgoing guard contributes its old or new indicator to the same
remaining count. -/
theorem countAt_change_one (g : Graph V) {r r' : V → Nat} {v w : V} (t : Nat)
    (hw : w ∈ g.out v) (away : ∀ u, u ≠ w → r' u = r u) :
    countAt g t r v = Transfer.failures ((g.out v).erase w) t r + (if t ≤ r w then 1 else 0) ∧
    countAt g t r' v = Transfer.failures ((g.out v).erase w) t r + (if t ≤ r' w then 1 else 0) := by
  constructor
  · exact Transfer.failures_split hw t r
  · unfold countAt
    rw [Transfer.failures_split hw]
    congr 1
    apply Transfer.failures_congr
    intro u hu
    exact away u (Finset.ne_of_mem_erase hu)

theorem repair_self (g : Graph V) (s : Spec) {r r' : V → Nat} {v : V}
    (away : ∀ u, u ≠ v → r' u = r u)
    (old : ¬ rowWins g s r v) (new : rowWins g s r' v) :
    hardCount g s r v = 0 ∧ softCount g s r v ≤ s.quota ∧
      r v < s.target (softCount g s r v) ∧ s.target (softCount g s r v) ≤ r' v := by
  have hc (t : Nat) : countAt g t r' v = countAt g t r v := by
    apply countAt_congr
    intro u hu
    exact away u (fun e => g.loopless v (e ▸ hu))
  obtain ⟨hh, hs, ht⟩ := new
  change countAt g s.hard r' v = 0 at hh
  change countAt g s.soft r' v ≤ s.quota at hs
  change s.target (countAt g s.soft r' v) ≤ r' v at ht
  rw [hc] at hh hs ht
  refine ⟨hh, hs, ?_, ht⟩
  exact lt_of_not_ge (fun h => old ⟨hh,hs,h⟩)

structure GuardRepair (g : Graph V) (s : Spec) (r r' : V → Nat) (v w : V) : Prop where
  edge : w ∈ g.out v
  old_soft : s.soft ≤ r w
  quota : softCount g s r v ≤ s.quota + 1
  hard : hardCount g s r v = if s.hard ≤ r w then 1 else 0
  new_below_hard : r' w < s.hard
  soft_changes : r' w < s.soft →
    0 < softCount g s r v ∧ softCount g s r' v = softCount g s r v - 1
  soft_unchanged : s.soft ≤ r' w →
    hardCount g s r v = 1 ∧ softCount g s r' v = softCount g s r v
  new_quota : softCount g s r' v ≤ s.quota
  new_target : s.target (softCount g s r' v) ≤ r v

theorem repair_guard (g : Graph V) {k : Nat} (s : Spec) (ok : Valid k s)
    {r r' : V → Nat} {v w : V} (ne : v ≠ w) (away : ∀ u, u ≠ w → r' u = r u)
    (old : ¬ rowWins g s r v) (new : rowWins g s r' v) :
    GuardRepair g s r r' v w := by
  have hv := away v ne
  have edge : w ∈ g.out v := by
    by_contra! hn
    have h : rowWins g s r' v ↔ rowWins g s r v :=
      rowWins_congr g s v hv (fun u hu => away u (fun he => hn (he ▸ hu)))
    exact old (h.mp new)
  have ⟨hb₁,hb₂⟩ := countAt_change_one g s.hard edge away
  have ⟨hs₁,hs₂⟩ := countAt_change_one g s.soft edge away
  change hardCount g s r v = _ at hb₁
  change hardCount g s r' v = _ at hb₂
  change softCount g s r v = _ at hs₁
  change softCount g s r' v = _ at hs₂
  obtain ⟨newH, newS, newT⟩ := new
  rw [hv] at newT
  have hhNew := (countAt_eq_zero g).mp newH _ edge
  simp only [Nat.not_le_of_lt hhNew, if_false, Nat.add_zero] at hb₂
  have hHard : hardCount g s r v = if s.hard ≤ r w then 1 else 0 := by omega
  have hSoft : s.soft ≤ r w := by
    by_contra! hl
    have hh := hl.trans_le ok.soft_le_hard
    have hard0 : hardCount g s r v = 0 := by simp [hHard, Nat.not_le_of_lt hh]
    simp only [Nat.not_le_of_lt hl, if_false, Nat.add_zero] at hs₁
    have softle : softCount g s r v ≤ softCount g s r' v := by omega
    exact old ⟨hard0, softle.trans newS, (ok.target_mono _ _ softle newS).trans newT⟩
  simp only [hSoft, if_true] at hs₁
  have hCount : 0 < softCount g s r v := by omega
  refine ⟨edge,hSoft,by omega,hHard,hhNew,?_,?_,newS,newT⟩
  · intro h
    simp only [Nat.not_le_of_lt h, if_false, Nat.add_zero] at hs₂
    exact ⟨hCount, by omega⟩
  · intro h
    simp only [h, if_true] at hs₂
    have he : softCount g s r' v = softCount g s r v := hs₂.trans hs₁.symm
    refine ⟨?_,he⟩
    by_cases h0 : s.hard ≤ r w
    · simp [hHard,h0]
    · have hard0 : hardCount g s r v = 0 := by simp [hHard,h0]
      exact (old ⟨hard0,he ▸ newS,he ▸ newT⟩).elim

/- Guard repairs occur only at a head already satisfying the minimum possible
target for the strong predicate. -/
theorem GuardRepair.head_satisfies_hard {g : Graph V} {s : Spec} {r r' : V → Nat}
    {v w : V} (h : GuardRepair g s r r' v w)
    (targetGe : ∀ d ≤ s.quota, s.hard ≤ s.target d) : s.hard ≤ r v :=
  (targetGe _ h.new_quota).trans h.new_target

end Lean2144209.Unary212

-- Source module: Unary144WarmEncode
namespace Lean2144209.Unary212

open Numeric212
open scoped Classical BigOperators

variable {V : Type} [DecidableEq V]

def softBlockers (g : Graph V) (s : Spec) (r : V → Nat) (v : V) : Finset V :=
  (g.out v).filter fun w => s.soft ≤ r w

structure WarmEncoding (g : Graph V) (s : Spec) (r : V → Nat) (v : V) where
  first : V
  second : V
  elems : softBlockers g s r v =
    (if 0 < softCount g s r v then {first} else ∅) ∪
      (if 1 < softCount g s r v then {second} else ∅)
  distinct : 1 < softCount g s r v → first ≠ second

noncomputable def chooseWarmEncoding (g : Graph V) (s : Spec) (r : V → Nat) (v : V)
    (h : softCount g s r v ≤ 2) : WarmEncoding g s r v := by
  have hd : (softBlockers g s r v).card = softCount g s r v := rfl
  by_cases h0 : softCount g s r v = 0
  · refine ⟨v,v,?_,by omega⟩
    have he := Finset.card_eq_zero.mp (hd.trans h0)
    simp [he,h0]
  by_cases h1 : softCount g s r v = 1
  · let u := Classical.choose (Finset.card_eq_one.mp (hd.trans h1))
    refine ⟨u,v,?_,by omega⟩
    have he : softBlockers g s r v = {u} :=
      Classical.choose_spec (Finset.card_eq_one.mp (hd.trans h1))
    simp [he,h1]
  · have h2 : softCount g s r v = 2 := by omega
    let u := Classical.choose (Finset.card_eq_two.mp (hd.trans h2))
    have hu : ∃ w, u ≠ w ∧ softBlockers g s r v = {u,w} :=
      Classical.choose_spec (Finset.card_eq_two.mp (hd.trans h2))
    let w := Classical.choose hu
    have hw : u ≠ w ∧ softBlockers g s r v = {u,w} := Classical.choose_spec hu
    refine ⟨u,w,?_,fun _ => hw.1⟩
    rw [hw.2,h2]
    ext y
    simp

variable {g : Graph V} {s : Spec} {r : V → Nat} {v : V}

def WarmEncoding.rank0 (E : WarmEncoding g s r v) : Nat :=
  if 0 < softCount g s r v then r E.first else 0

def WarmEncoding.rank1 (E : WarmEncoding g s r v) : Nat :=
  if 1 < softCount g s r v then r E.second else 0

theorem WarmEncoding.mem {E : WarmEncoding g s r v} {w : V} :
    w ∈ softBlockers g s r v ↔
      (0 < softCount g s r v ∧ w = E.first) ∨ (1 < softCount g s r v ∧ w = E.second) := by
  rw [E.elems, Finset.mem_union]
  by_cases h0 : 0 < softCount g s r v <;> by_cases h1 : 1 < softCount g s r v <;>
    simp [h0,h1]

theorem WarmEncoding.rank0_spec (E : WarmEncoding g s r v) :
    if 0 < softCount g s r v then s.soft ≤ E.rank0 else E.rank0 = 0 := by
  by_cases hd : 0 < softCount g s r v
  · have h := (Finset.mem_filter.mp (E.mem.mpr (.inl ⟨hd,rfl⟩))).2
    simpa [rank0,hd] using h
  · simp [rank0,hd]

theorem WarmEncoding.rank1_spec (E : WarmEncoding g s r v) :
    if 1 < softCount g s r v then s.soft ≤ E.rank1 else E.rank1 = 0 := by
  by_cases hd : 1 < softCount g s r v
  · have h := (Finset.mem_filter.mp (E.mem.mpr (.inr ⟨hd,rfl⟩))).2
    simpa [rank1,hd] using h
  · simp [rank1,hd]

theorem WarmEncoding.rank0_le (E : WarmEncoding g s r v) {k : Nat} (K : ∀ w, r w ≤ k) :
    E.rank0 ≤ k := by
  unfold rank0
  split
  · exact K _
  · exact Nat.zero_le _

theorem WarmEncoding.rank1_le (E : WarmEncoding g s r v) {k : Nat} (K : ∀ w, r w ≤ k) :
    E.rank1 ≤ k := by
  unfold rank1
  split
  · exact K _
  · exact Nat.zero_le _

theorem WarmEncoding.count (E : WarmEncoding g s r v) {t : Nat} (ht : s.soft ≤ t) :
    countAt g t r v =
      (if 0 < softCount g s r v ∧ t ≤ E.rank0 then 1 else 0) +
      (if 1 < softCount g s r v ∧ t ≤ E.rank1 then 1 else 0) := by
  have he : (g.out v).filter (fun u => t ≤ r u) =
      (softBlockers g s r v).filter (fun u => t ≤ r u) := by
    ext w
    simp only [softBlockers, Finset.mem_filter]
    exact ⟨fun ⟨ho,hr⟩ => ⟨⟨ho,ht.trans hr⟩,hr⟩,fun ⟨⟨ho,_⟩,hr⟩ => ⟨ho,hr⟩⟩
  change ((g.out v).filter _).card = _
  rw [he,E.elems,Finset.filter_union]
  have eq0 : (Finset.filter (fun u => t ≤ r u)
      (if 0 < softCount g s r v then {E.first} else ∅)).card =
      if 0 < softCount g s r v ∧ t ≤ E.rank0 then 1 else 0 := by
    by_cases h : 0 < softCount g s r v
    · by_cases hr : t ≤ r E.first <;> simp [h,hr,rank0,Finset.filter_singleton]
    · simp [h]
  have eq1 : (Finset.filter (fun u => t ≤ r u)
      (if 1 < softCount g s r v then {E.second} else ∅)).card =
      if 1 < softCount g s r v ∧ t ≤ E.rank1 then 1 else 0 := by
    by_cases h : 1 < softCount g s r v
    · by_cases hr : t ≤ r E.second <;> simp [h,hr,rank1,Finset.filter_singleton]
    · simp [h]
  rw [Finset.card_union_of_disjoint,eq0,eq1]
  refine Finset.disjoint_left.mpr fun u hu hv => ?_
  have h0 : 0 < softCount g s r v ∧ u = E.first := by
    by_cases h : 0 < softCount g s r v
    · simpa [h] using (Finset.mem_filter.mp hu).1
    · simp [h] at hu
  have h1 : 1 < softCount g s r v ∧ u = E.second := by
    by_cases h : 1 < softCount g s r v
    · simpa [h] using (Finset.mem_filter.mp hv).1
    · simp [h] at hv
  exact E.distinct h1.1 (h0.2.symm.trans h1.2)

theorem WarmEncoding.hard (E : WarmEncoding g s r v) {a : Spec} (ha : s.soft ≤ a.hard) :
    warmHard a (softCount g s r v) E.rank0 E.rank1 = hardCount g a r v :=
  (E.count ha).symm

theorem WarmEncoding.old (E : WarmEncoding g s r v) {a : Spec} (ha : s.soft ≤ a.soft)
    (ha' : a.soft ≤ a.hard) :
    (let d := softCount g s r v
      let b := (if 0 < d ∧ a.soft ≤ E.rank0 then 1 else 0) +
        (if 1 < d ∧ a.soft ≤ E.rank1 then 1 else 0)
      warmHard a d E.rank0 E.rank1 = 0 ∧ b ≤ a.quota ∧ a.target b ≤ r v) ↔ rowWins g a r v := by
  simp only [rowWins, E.hard (ha.trans ha'), ← E.count ha]

theorem warmOwnTarget_of_self {k : Nat} {r' : V → Nat} (ok : Valid k s)
    (away : ∀ u, u ≠ v → r' u = r u) (old : ¬ rowWins g s r v)
    (new : rowWins g s r' v) :
    let a := warmOwnTarget s (r v) (softCount g s r v) (hardCount g s r v)
    0 < a ∧ r v < a ∧ a ≤ r' v := by
  obtain ⟨hh,hq,hr,hr'⟩ := repair_self g s away old new
  have he : warmOwnTarget s (r v) (softCount g s r v) (hardCount g s r v) =
      s.target (softCount g s r v) := by simp [warmOwnTarget,hh,hq,hr]
  simp only [he]
  exact ⟨ok.target_pos _ hq,hr,hr'⟩

theorem GuardRepair.warmCutoff {r' : V → Nat} {w : V} {k : Nat}
    (h : GuardRepair g s r r' v w) (ok : Valid k s) :
    let a := warmGuardCutoff s (r v) (softCount g s r v) (hardCount g s r v) (r w)
    r' w < a ∧ a ≤ r w := by
  have hd : 0 < softCount g s r v :=
    Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨h.edge,h.old_soft⟩⟩
  have hp : 0 < softCount g s r v ∧ (hardCount g s r v = if s.hard ≤ r w then 1 else 0) := ⟨hd,h.hard⟩
  unfold warmGuardCutoff
  simp only [if_pos hp]
  by_cases hh : hardCount g s r v = 1 ∧ softCount g s r v ≤ s.quota ∧
      s.target (softCount g s r v) ≤ r v
  · rw [if_pos hh]
    have hRank : s.hard ≤ r w := by
      by_contra! hlt
      have hz := h.hard
      rw [hh.1,if_neg (Nat.not_le_of_lt hlt)] at hz
      omega
    exact ⟨h.new_below_hard,hRank⟩
  · rw [if_neg hh]
    have hl : r' w < s.soft := by
      by_contra! hge
      obtain ⟨hz,he⟩ := h.soft_unchanged hge
      exact hh ⟨hz,he ▸ h.new_quota,he ▸ h.new_target⟩
    have he := (h.soft_changes hl).2
    have ht := h.new_target
    rw [he] at ht
    simpa [ht] using (show _ ∧ _ from ⟨hl,h.old_soft⟩)

end Lean2144209.Unary212

-- Source module: Unary144WarmCost
namespace Lean2144209.Unary212

open Numeric212
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

noncomputable def rowRepairs (g : Graph V) (s : Spec) (child : (I → Bool) → Nat)
    (x : V × I → Bool) (v : V) : Finset (V × I) :=
  Finset.univ.filter fun p => rowWins g s (socketRanks child (flip x {p})) v

def liftSocket (v : V) : I ↪ V × I :=
  ⟨fun p => (v,p), fun _ _ h => congrArg Prod.snd h⟩

noncomputable def ownCharge (child : (I → Bool) → Nat) (x : V × I → Bool)
    (v : V) (p : Nat) : Finset (V × I) :=
  if p = 0 then ∅ else (rising child (socketInput x v) (p-1)).map (liftSocket v)

noncomputable def guardCharge (child : (I → Bool) → Nat) (x : V × I → Bool)
    (w : V) (c : Nat) : Finset (V × I) :=
  if c = 0 ∨ child (socketInput x w) < c then ∅
    else (falling child (socketInput x w) (c-1)).map (liftSocket w)

theorem ownCharge_mem {child : (I → Bool) → Nat} {x : V × I → Bool}
    {v : V} {p : I} {c : Nat} (cpos : 0 < c) (h : c ≤ child (flip (socketInput x v) {p})) :
    (v,p) ∈ ownCharge child x v c := by
  rw [ownCharge,if_neg (Nat.ne_of_gt cpos)]
  refine Finset.mem_map.mpr ⟨p,?_ ,rfl⟩
  unfold rising
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem guardCharge_mem {child : (I → Bool) → Nat} {x : V × I → Bool}
    {v : V} {p : I} {c : Nat}
    (h : child (flip (socketInput x v) {p}) < c)
    (h' : c ≤ child (socketInput x v)) : (v,p) ∈ guardCharge child x v c := by
  have hn : ¬ (c = 0 ∨ child (socketInput x v) < c) := by omega
  rw [guardCharge,if_neg hn]
  refine Finset.mem_map.mpr ⟨p,?_ ,rfl⟩
  unfold falling
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem card_guardCharge {t C : Nat} {child : (I → Bool) → Nat} {x : V × I → Bool}
    (B : BoundsProfile 12 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 12)
    (w : V) (c : Nat) :
    (guardCharge child x w c).card ≤ C * unaryDrop t c (child (socketInput x w)) := by
  unfold guardCharge
  split
  · simp
  · rename_i hc
    rw [Finset.card_map]
    have h := card_falling_le_entry B K (socketInput x w) (i := c) (by omega) (by omega)
    simp only [unaryDrop,intervalEntry]
    split <;> simp_all [intervalEntry]

theorem card_ownCharge {t C : Nat} {child : (I → Bool) → Nat} {x : V × I → Bool}
    (B : BoundsProfile 12 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 12)
    (v : V) (s : Spec) (valid : Valid 12 s) (d z : Nat) :
    let c := warmOwnTarget s (child (socketInput x v)) d z
    (ownCharge child x v c).card ≤ C * (if c = 0 then 0 else unaryRise t (child (socketInput x v)) c) := by
  unfold warmOwnTarget
  split
  · rename_i h
    have hp := valid.target_pos d h.2.1
    have hk := valid.target_le d h.2.1
    simp only [ownCharge, if_neg (Nat.ne_of_gt hp), Finset.card_map, unaryRise]
    exact B.1 _ _ _ (by omega) (by omega) (by omega)
  · simp [ownCharge]

theorem rowRepairs_change {g : Graph V} {s : Spec} {child : (I → Bool) → Nat}
    {x : V × I → Bool} {v w : V} {p : I} (hm : (w,p) ∈ rowRepairs g s child x v) :
    rowWins g s (Function.update (socketRanks child x) w (child (flip (socketInput x w) {p}))) v := by
  have hh := (Finset.mem_filter.mp hm).2
  have hh' : rowWins g s (socketRanks child (flip x {(w,p)})) v := by
    convert hh using 2
  rwa [socketRanks_flip] at hh'

/- A candidate head and its exact finite model, with paid repair sets and
an additional shared payment when its sole hard blocker is another head. -/
structure WarmRowBound {g : Graph V} (a s : Spec) (t C : Nat) (w : WarmSummary)
    (child : (I → Bool) → Nat) (x : V × I → Bool) (v : V) where
  enc : WarmEncoding g s (socketRanks child x) v
  quota : softCount g s (socketRanks child x) v ≤ s.quota+1
  hard : hardCount g s (socketRanks child x) v ≤ 1
  bounds : w.Bounds t s (socketRanks child x v) enc.rank0 enc.rank1
    (warmState t a s (socketRanks child x v) (softCount g s (socketRanks child x) v) enc.rank0 enc.rank1)
  bill : (rowRepairs g s child x v).card ≤ C * (warmStateBill t enc.rank0 enc.rank1
    (warmState t a s (socketRanks child x v) (softCount g s (socketRanks child x) v) enc.rank0 enc.rank1))
  quiet :
    socketRanks child x v < s.hard →
      hardCount g s (socketRanks child x) v = 0 ∧ softCount g s (socketRanks child x) v ≤ s.quota ∧
      (rowRepairs g s child x v).card ≤ C * (if socketRanks child x v < s.soft then w.low else w.middle)
  hardBill :
    hardCount g s (socketRanks child x) v = 1 →
    ∀ u ∈ g.out v, s.hard ≤ socketRanks child x u →
      (rowRepairs g s child x v).card ≤
        C * unaryDrop t (w.donorCutoff (socketRanks child x u)) (socketRanks child x u)

theorem warmRowBound {g : Graph V} {a s : Spec} {t C : Nat} {w : WarmSummary}
    {child : (I → Bool) → Nat} {x : V × I → Bool} {v : V}
    (B : BoundsProfile 12 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 12)
    (va : Valid 12 a) (vs : Valid 12 s) (ord : Ordered a s) (smallQ : s.quota ≤ 1)
    (highTarget : ∀ d ≤ s.quota, s.hard ≤ s.target d)
    (summary : warmOK t a s w = true)
    (boundedCut : ∀ r ≤ 12, w.donorCutoff r ≤ r)
    (old : ¬ rowWins g a (socketRanks child x) v)
    (nonempty : (rowRepairs g s child x v).Nonempty) :
    Nonempty (WarmRowBound (g := g) a s t C w child x v) := by
  let r := socketRanks child x
  let d := softCount g s r v
  let z := hardCount g s r v
  have failOld : ¬ rowWins g s r v := fun h => old (rowWins_of_ordered g ord h)
  have localFix (u : V) (p : I) (hm : (u,p) ∈ rowRepairs g s child x v) :
      (u = v ∧ 0 < warmOwnTarget s (r v) d z ∧
        warmOwnTarget s (r v) d z ≤ child (flip (socketInput x u) {p}) ∧ z = 0 ∧ d ≤ s.quota) ∨
      (u ∈ g.out v ∧ s.soft ≤ r u ∧ s.hard ≤ r v ∧ d ≤ s.quota+1 ∧
        z = (if s.hard ≤ r u then 1 else 0) ∧
        child (flip (socketInput x u) {p}) < warmGuardCutoff s (r v) d z (r u) ∧
        warmGuardCutoff s (r v) d z (r u) ≤ r u) := by
    let ru := child (flip (socketInput x u) {p})
    let r' := Function.update r u ru
    have hf : rowWins g s r' v := rowRepairs_change hm
    have away : ∀ y, y ≠ u → r' y = r y := fun y hy => Function.update_of_ne hy _ _
    have hu : r' u = ru := Function.update_self _ _ _
    by_cases he : u = v
    · subst u
      obtain ⟨hp, _, ht⟩ := warmOwnTarget_of_self vs away failOld hf
      obtain ⟨hh,hq,_,_⟩ := repair_self g s away failOld hf
      rw [hu] at ht
      exact .inl ⟨rfl,hp,ht,hh,hq⟩
    · have h := repair_guard g s vs (Ne.symm he) away failOld hf
      obtain ⟨ha,hb⟩ := h.warmCutoff vs
      rw [hu] at ha
      exact .inr ⟨h.edge,h.old_soft,h.head_satisfies_hard highTarget,h.quota,h.hard,ha,hb⟩
  obtain ⟨⟨u,p⟩,hm⟩ := nonempty
  have limits : d ≤ s.quota+1 ∧ z ≤ 1 := by
    obtain h | h := localFix u p hm
    · exact ⟨h.2.2.2.2.trans (Nat.le_succ _),h.2.2.2.1.trans_le (by decide)⟩
    · have hz := h.2.2.2.2.1
      split at hz <;> omega
  let en := chooseWarmEncoding g s r v (by omega : d ≤ 2)
  let b0 := en.rank0
  let b1 := en.rank1
  let state := warmState t a s (r v) d b0 b1
  let own := warmOwnTarget s (r v) d z
  have stateHard : state.hardCount = z := en.hard vs.soft_le_hard
  have stateOwn : state.own = if own = 0 then 0 else unaryRise t (r v) own := by
    unfold state warmState
    dsimp only
    rw [show warmHard s d b0 b1 = z from stateHard]
  have cut0 : state.cut0 = if 0 < d then warmGuardCutoff s (r v) d z b0 else 0 := by
    unfold state warmState
    dsimp only
    rw [show warmHard s d b0 b1 = z from stateHard]
  have cut1 : state.cut1 = if 1 < d then warmGuardCutoff s (r v) d z b1 else 0 := by
    unfold state warmState
    dsimp only
    rw [show warmHard s d b0 b1 = z from stateHard]
  have ownBound : (ownCharge child x v own).card ≤ C * state.own := by
    rw [stateOwn]
    exact card_ownCharge B K v s vs d z
  have cord (u : V) (p : I) (he : (u,p) ∈ rowRepairs g s child x v) :
      (u,p) ∈ ownCharge child x v own ∨
      (u,p) ∈ guardCharge child x en.first state.cut0 ∨
      (u,p) ∈ guardCharge child x en.second state.cut1 := by
    obtain h | h := localFix u p he
    · obtain ⟨rfl,hp,ht,_,_⟩ := h
      exact .inl (ownCharge_mem hp ht)
    · have hs : u ∈ softBlockers g s r v := Finset.mem_filter.mpr ⟨h.1,h.2.1⟩
      obtain ⟨hd,rfl⟩ | ⟨hd,rfl⟩ := en.mem.mp hs
      · right; left
        rw [cut0,if_pos hd]
        have hb : b0 = r en.first := if_pos hd
        rw [hb]
        exact guardCharge_mem h.2.2.2.2.2.1 h.2.2.2.2.2.2
      · right; right
        rw [cut1,if_pos hd]
        have hb : b1 = r en.second := if_pos hd
        rw [hb]
        exact guardCharge_mem h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have live : state.live = true := by
    have hh : state.own ≠ 0 ∨ state.cut0 ≠ 0 ∨ state.cut1 ≠ 0 := by
      obtain h|h|h := cord u p hm
      · left
        have hh := Finset.card_pos.mpr ⟨(u,p),h⟩
        intro hz
        rw [hz,Nat.mul_zero] at ownBound
        exact (Nat.not_le_of_gt hh) ownBound
      · right; left
        intro he
        simp [guardCharge,he] at h
      · right; right
        intro he
        simp [guardCharge,he] at h
    have hn := (en.old ord.soft_anti va.soft_le_hard).not.mpr old
    change decide _ = true
    apply decide_eq_true
    change d ≤ s.quota+1 ∧ warmHard s d b0 b1 ≤ 1 ∧ _ ∧ _ ∧ _ ∧
      (state.own ≠ 0 ∨ state.cut0 ≠ 0 ∨ state.cut1 ≠ 0)
    exact ⟨limits.1, (show warmHard s d b0 b1 = z from stateHard).trans_le limits.2,en.rank0_spec,en.rank1_spec,hn,hh⟩
  have bounds : w.Bounds t s (r v) b0 b1 state :=
    warmState_sound summary (K _) (by omega : d ≤ 2)
      (en.rank0_le (fun _ => K _)) (en.rank1_le (fun _ => K _)) live
  have g0 : (guardCharge child x en.first state.cut0).card ≤ C * unaryDrop t state.cut0 b0 := by
    by_cases hh : 0 < d
    · exact (show b0 = r en.first from if_pos hh) ▸ card_guardCharge B K en.first state.cut0
    · simp [cut0,hh,guardCharge]
  have g1 : (guardCharge child x en.second state.cut1).card ≤ C * unaryDrop t state.cut1 b1 := by
    by_cases hh : 1 < d
    · exact (show b1 = r en.second from if_pos hh) ▸ card_guardCharge B K en.second state.cut1
    · simp [cut1,hh,guardCharge]
  refine ⟨⟨en,limits.1,limits.2,bounds,?_,?_,?_⟩⟩
  · apply le_trans (Finset.card_le_card (t := ownCharge child x v own ∪
        (guardCharge child x en.first state.cut0 ∪ guardCharge child x en.second state.cut1)) ?_)
    · refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ownBound
        ((Finset.card_union_le _ _).trans (Nat.add_le_add g0 g1))).trans ?_)
      rw [← Nat.mul_add, ← Nat.mul_add]
      simp only [warmStateBill,Nat.add_assoc]
      exact le_rfl
    · rintro ⟨u,p⟩ h
      simpa only [Finset.mem_union] using cord u p h
  · intro low
    change r v < s.hard at low
    obtain ⟨h0,h1,hOwn⟩ : state.cut0 = 0 ∧ state.cut1 = 0 ∧
        state.own ≤ if r v < s.soft then w.low else w.middle := by
      by_cases h : r v < s.soft
      · simpa [h] using bounds.1 h
      · simpa [h] using bounds.2.1 (Nat.le_of_not_gt h) low
    have hzq : z = 0 ∧ d ≤ s.quota := by
      obtain hl | hr := localFix u p hm
      · exact ⟨hl.2.2.2.1,hl.2.2.2.2⟩
      · have := hr.2.2.1
        omega
    refine ⟨hzq.1,hzq.2,(Finset.card_le_card (t := ownCharge child x v own) ?_).trans (ownBound.trans (Nat.mul_le_mul_left C hOwn))⟩
    rintro ⟨u,p⟩ he
    simpa [guardCharge,h0,h1] using cord u p he
  · intro hz W hW hrW
    change z = 1 at hz
    have hcut : ∀ {u p}, (u,p) ∈ rowRepairs g s child x v →
        u = W ∧ child (flip (socketInput x u) {p}) < w.donorCutoff (r W) := by
      intro u p he
      obtain hl|hr := localFix u p he
      · have := hl.2.2.2.1; omega
      have hu : s.hard ≤ r u := by
        have he := hr.2.2.2.2.1
        split at he <;> omega
      have equal : W = u := by
        have hcard : ((g.out v).filter (fun u => s.hard ≤ r u)).card ≤ 1 := hz.le
        exact Finset.card_le_one.mp hcard W (Finset.mem_filter.mpr ⟨hW,hrW⟩)
          u (Finset.mem_filter.mpr ⟨hr.1,hu⟩)
      subst u
      have hz' : state.hardCount = 1 := stateHard.trans hz
      have price := bounds.2.2.2.2 hz'
      refine ⟨rfl,?_⟩
      have one : W ∈ softBlockers g s r v := Finset.mem_filter.mpr ⟨hW,hr.2.1⟩
      obtain ⟨hd,hw⟩ | ⟨hd,hw⟩ := en.mem.mp one
      · have hb : b0 = r W := by rw [hw]; exact if_pos hd
        have he : state.cut0 = warmGuardCutoff s (r v) d z (r W) := by rw [cut0,if_pos hd,hb]
        exact hr.2.2.2.2.2.1.trans_le (by simpa [he,hb] using price.1)
      · have hb : b1 = r W := by rw [hw]; exact if_pos hd
        have he : state.cut1 = warmGuardCutoff s (r v) d z (r W) := by rw [cut1,if_pos hd,hb]
        exact hr.2.2.2.2.2.1.trans_le (by simpa [he,hb] using price.2)
    apply le_trans (Finset.card_le_card (t := guardCharge child x W (w.donorCutoff (r W))) ?_)
      (card_guardCharge B K W _)
    rintro ⟨u,p⟩ hp
    obtain ⟨rfl,hh⟩ := hcut hp
    exact guardCharge_mem hh (boundedCut _ (K _))

end Lean2144209.Unary212

-- Source module: Unary144WarmLower
namespace Lean2144209.Unary212

open Numeric212
open scoped Classical BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

theorem warmLowerBill_bound (w : WarmSummary) {Q h e l m : Nat}
    (cap : l + m ≤ Graph212.paleyCap (h+e) 0) (mid : m ≤ warmMidCap Q h) :
    l*w.low + m*w.middle ≤ warmLowerBill w Q h e := by
  let C := Graph212.paleyCap (h+e) 0
  have hmain := Nat.mul_le_mul_right w.low cap
  have hmid : m ≤ min (warmMidCap Q h) C := le_min mid (by omega)
  by_cases hx : w.middle ≤ w.low
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left m hx) _) (by
      simp only [warmLowerBill, Nat.sub_eq_zero_of_le hx, Nat.mul_zero, Nat.add_zero]
      simpa only [Nat.add_mul] using hmain)
  · have hx' : w.middle = w.low + (w.middle-w.low) := by omega
    calc
      _ = (l+m)*w.low + m*(w.middle-w.low) := by
        conv_lhs => rw [hx']
        rw [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add hmain (Nat.mul_le_mul_right _ hmid)

theorem warmLower_counts (g : Graph V) (tour : Tournament g.out)
    (prefixBound : ∀ H : Finset V,
      (Finset.univ.filter fun v => v ∉ H ∧ inside g.out H v = 0).card ≤
        Graph212.paleyCap H.card 0)
    (s : Spec) (hs : s.soft ≤ s.hard) (r : V → Nat)
    (L M H E : Finset V) (lm : Disjoint L M) (he : Disjoint H E)
    (lRank : ∀ v ∈ L, r v < s.hard)
    (mRank : ∀ v ∈ M, s.soft ≤ r v ∧ r v < s.hard)
    (hRank : ∀ v ∈ H, s.hard ≤ r v)
    (eRank : ∀ v ∈ E, s.hard ≤ r v)
    (quiet : ∀ v ∈ L ∪ M, hardCount g s r v = 0)
    (mQuota : ∀ v ∈ M, softCount g s r v ≤ s.quota)
    (hQuota : ∀ v ∈ H, softCount g s r v ≤ s.quota+1) :
    L.card + M.card ≤ Graph212.paleyCap (H.card+E.card) 0 ∧
      M.card ≤ warmMidCap s.quota H.card := by
  have cap : (L ∪ M).card ≤ Graph212.paleyCap (H ∪ E).card 0 := by
    apply (Finset.card_le_card ?_).trans (prefixBound (H∪E))
    intro v hv
    have hr : r v < s.hard := (Finset.mem_union.mp hv).elim (lRank v) (fun hm => (mRank v hm).2)
    have hHE : ∀ u ∈ H ∪ E, s.hard ≤ r u :=
      fun u hu => (Finset.mem_union.mp hu).elim (hRank u) (eRank u)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (Nat.not_le_of_lt hr) (hHE v h),?_⟩
    exact Nat.eq_zero_of_le_zero ((ordinary_count_subset g.out r (H∪E) hHE v).trans (quiet v hv).le)
  rw [Finset.card_union_of_disjoint lm, Finset.card_union_of_disjoint he] at cap
  have bd : M.card ≤ 2*s.quota+1 := by
    apply tournament_order_le g.out tour
    intro v hv
    exact (ordinary_count_subset g.out r M (fun u hu => (mRank u hu).1) v).trans (mQuota v hv)
  have dm : Disjoint M H :=
    Finset.disjoint_left.mpr (fun v hm hh => (Nat.not_le_of_lt (mRank v hm).2) (hRank v hh))
  let A := M ∪ H
  have hAct : ∀ v ∈ A, s.soft ≤ r v := by
    intro v hv
    exact (Finset.mem_union.mp hv).elim (fun hm => (mRank v hm).1) (fun hh => hs.trans (hRank v hh))
  have hmid : (∑ v ∈ M, inside g.out A v) ≤ M.card*s.quota := by
    calc
      _ ≤ ∑ _v ∈ M, s.quota := Finset.sum_le_sum (fun v hv =>
        (ordinary_count_subset g.out r A hAct v).trans (mQuota v hv))
      _ = _ := by simp
  have hhi : (∑ v ∈ H, inside g.out A v) ≤ H.card*(s.quota+1) := by
    calc
      _ ≤ ∑ _v ∈ H, (s.quota+1) := Finset.sum_le_sum (fun v hv =>
        (ordinary_count_subset g.out r A hAct v).trans (hQuota v hv))
      _ = _ := by simp
  refine ⟨cap, le_warmMidCap bd ?_⟩
  have hEq : (∑ v ∈ A, inside g.out A v) = (M.card+H.card).choose 2 := by
    rw [sum_inside_eq g.out tour A, Nat.choose_two_right]
    simp [triangular,A,Finset.card_union_of_disjoint dm]
  rw [← hEq]
  change (∑ v ∈ M ∪ H, inside g.out A v) ≤ _
  rw [Finset.sum_union dm]
  simpa only [Nat.mul_comm] using Nat.add_le_add hmid hhi

end Lean2144209.Unary212

-- Source module: Unary144WarmGeometry
namespace Lean2144209.Unary212

open scoped BigOperators

variable {V : Type} [DecidableEq V]

theorem heads_card_pos_of_pos_arcs (out : V → Finset V) {A B : Finset V}
    (h : 0 < ∑ v ∈ A, inside out B v) : 0 < (heads out A B).card := by
  classical
  by_contra! hn
  have zero (v : V) (hv : v ∈ A) : inside out B v = 0 := by
    unfold inside
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh : w ∈ heads out A B := by
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw2, v, hv, hw1⟩
    have hpos := Finset.card_pos.mpr ⟨w,hh⟩
    omega
  have hsum := Finset.sum_eq_zero zero
  omega

/- A zero-outdegree and a one-outdegree cohort have only six possible
configurations. The third number counts distinct external heads. -/
theorem warm_heads_geometry (out : V → Finset V) (T : Tournament out) (S P G : Finset V)
    (hP : P ⊆ S) (hG : G ⊆ S) (dis : Disjoint P G)
    (hPN : ∀ v ∈ P, inside out S v = 0) (hGN : ∀ v ∈ G, inside out S v = 1) :
    let E := heads out G (S \ (P ∪ G))
    ((P.card = 0 ∧ G.card = 0 ∧ E.card = 0) ∨
      (P.card = 1 ∧ G.card = 0 ∧ E.card = 0) ∨
      (P.card = 0 ∧ G.card = 1 ∧ E.card = 1) ∨
      (P.card = 0 ∧ G.card = 2 ∧ E.card = 1) ∨
      (P.card = 0 ∧ G.card = 3 ∧ E.card = 0) ∨
      (P.card = 1 ∧ G.card = 1 ∧ E.card = 0)) ∧
    2*(heads out G G).card+G.card ≤ G.card*G.card ∧
    heads out G P ⊆ P := by
  classical
  dsimp only
  let B := S \ (P ∪ G)
  let e := (heads out G B).card
  have hp : P.card ≤ 1 := by
    have h := tournament_order_le out T P 0 (fun v hv => by
      rw [← hPN v hv]
      exact inside_mono out hP v)
    simpa using h
  have hg : G.card ≤ 3 := by
    have h := tournament_order_le out T G 1 (fun v hv => by
      rw [← hGN v hv]
      exact inside_mono out hG v)
    simpa using h
  have towards_P (v : V) (hv : v ∈ G) : inside out P v = P.card := by
    unfold inside
    congr 1
    ext w
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hw
    have hn : v ≠ w := fun he => Finset.disjoint_left.mp dis hw (he ▸ hv)
    apply (T.2 v w hn).mpr
    intro h
    have hm : v ∈ (out w).filter (· ∈ S) := Finset.mem_filter.mpr ⟨h, hG hv⟩
    have hh : 0 < inside out S w := Finset.card_pos.mpr ⟨v,hm⟩
    rw [hPN w hw] at hh
    omega
  have dB : Disjoint (P ∪ G) B := by
    apply Finset.disjoint_left.mpr
    intro v hv hB
    exact (Finset.mem_sdiff.mp hB).2 hv
  have union : (P ∪ G) ∪ B = S := by
    apply Finset.union_sdiff_of_subset
    exact Finset.union_subset hP hG
  have ownEq (v : V) (hv : v ∈ G) :
      P.card + inside out G v + inside out B v = 1 := by
    rw [← towards_P v hv, ← inside_union out dis, ← inside_union out dB, union, hGN v hv]
  have sumEq : G.card * P.card + (∑ v ∈ G, inside out G v) +
      (∑ v ∈ G, inside out B v) = G.card := by
    calc
      _ = ∑ v ∈ G, (P.card + inside out G v + inside out B v) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rfl
      _ = ∑ _v ∈ G, 1 := Finset.sum_congr rfl ownEq
      _ = _ := by simp
  have intern := twice_sum_inside out T G
  have e_upper : e ≤ ∑ v ∈ G, inside out B v := card_heads_le_arcs out G B
  have e_pos : 0 < (∑ v ∈ G, inside out B v) → 0 < e := heads_card_pos_of_pos_arcs out
  have hae : (heads out G G).card ≤ ∑ v ∈ G, inside out G v := card_heads_le_arcs out G G
  refine ⟨?_, by omega, card_heads_out_subset _ _ _⟩
  change (P.card = 0 ∧ G.card = 0 ∧ e = 0) ∨
    (P.card = 1 ∧ G.card = 0 ∧ e = 0) ∨
    (P.card = 0 ∧ G.card = 1 ∧ e = 1) ∨
    (P.card = 0 ∧ G.card = 2 ∧ e = 1) ∨
    (P.card = 0 ∧ G.card = 3 ∧ e = 0) ∨
    (P.card = 1 ∧ G.card = 1 ∧ e = 0)
  let a := ∑ v ∈ G, inside out G v
  let b := ∑ v ∈ G, inside out B v
  change G.card * P.card + a + b = G.card at sumEq
  change 2 * a + G.card = G.card * G.card at intern
  change e ≤ b at e_upper
  change 0 < b → 0 < e at e_pos
  have casesP : P.card = 0 ∨ P.card = 1 := by omega
  have casesG : G.card = 0 ∨ G.card = 1 ∨ G.card = 2 ∨ G.card = 3 := by omega
  rcases casesP with hpa | hpa <;> rcases casesG with hga | hga | hga | hga <;>
    rw [hpa, hga] at sumEq <;> rw [hga] at intern <;> norm_num1 at sumEq intern <;>
    omega

end Lean2144209.Unary212

-- Source module: Unary144WarmBound
namespace Lean2144209.Unary212

open Numeric212
open scoped Classical BigOperators

set_option maxHeartbeats 1000000

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

theorem warmRaw_le0 {w : WarmSummary} {t q : Nat} :
    warmLowerBill w q 0 0 ≤ warmRaw t q w := le_max_left _ _

theorem warmRaw_leP {w : WarmSummary} {t q : Nat} (P : hasWarmP w = true) :
    warmLowerBill w q 1 0 + warmStandalone w ≤ warmRaw t q w := by
  simp only [warmRaw, P, if_true]
  exact le_max_of_le_right (le_max_left _ _)

theorem warmRaw_leG {w : WarmSummary} {t q : Nat} (G : hasWarmG w = true) :
    warmLowerBill w q 1 1 + w.external ≤ warmRaw t q w := by
  simp only [warmRaw, G, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

theorem warmRaw_leGG {w : WarmSummary} {t q : Nat} (G : hasWarmG w = true) :
    warmLowerBill w q 2 1 + w.external + warmInternal t w ≤ warmRaw t q w := by
  simp only [warmRaw, G, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

theorem warmRaw_leGGG {w : WarmSummary} {t q : Nat} (G : hasWarmG w = true) :
    warmLowerBill w q 3 0 + 3*warmInternal t w ≤ warmRaw t q w := by
  simp only [warmRaw, G, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))

theorem warmRaw_lePG {w : WarmSummary} {t q : Nat} (P : hasWarmP w = true) (G : hasWarmG w = true) :
    warmLowerBill w q 2 0 + warmPaired t w ≤ warmRaw t q w := by
  simp only [warmRaw, G, P, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

theorem warm_high_payment (g : Graph V) (T : Tournament g.out)
    (s : Spec) (r f : V → Nat) (w : WarmSummary) (t : Nat)
    (K : ∀ v, r v ≤ 12) (P G : Finset V) (dis : Disjoint P G)
    (pRank : ∀ v ∈ P, s.hard ≤ r v)
    (gRank : ∀ v ∈ G, s.hard ≤ r v)
    (pQuiet : ∀ v ∈ P, hardCount g s r v = 0)
    (gOne : ∀ v ∈ G, hardCount g s r v = 1)
    (pFee : ∀ v ∈ P, ∃ n, w.noHard (r v) = some n ∧ f v ≤ n)
    (gFee : ∀ v ∈ G, w.oneHard (r v) = true ∧ f v ≤ w.external)
    (gBill : ∀ v ∈ G, ∀ u ∈ g.out v, s.hard ≤ r u →
      f v ≤ unaryDrop t (w.donorCutoff (r u)) (r u))
    (lower : Nat) (lo : lower ≤ warmLowerBill w s.quota (P∪G).card
      (heads g.out G ((Finset.univ.filter fun v => s.hard ≤ r v) \ (P ∪ G))).card) :
    lower + (∑ v ∈ P, f v) + (∑ v ∈ G, f v) ≤ warmRaw t s.quota w := by
  let S := Finset.univ.filter fun v => s.hard ≤ r v
  let E := heads g.out G (S \ (P∪G))
  have pSub : P ⊆ S := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,pRank v hv⟩
  have gSub : G ⊆ S := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,gRank v hv⟩
  have eqCount (v : V) : inside g.out S v = hardCount g s r v := by
    simp [inside,S,countAt,Transfer.failures]
  obtain ⟨cases, _,_⟩ := warm_heads_geometry g.out T S P G pSub gSub dis
    (fun v hv => (eqCount v).trans (pQuiet v hv)) (fun v hv => (eqCount v).trans (gOne v hv))
  have lo' : lower ≤ warmLowerBill w s.quota (P.card+G.card) E.card := by
    simpa [Finset.card_union_of_disjoint dis,E,S] using lo
  have oneP (v : V) (hv : v ∈ P) : hasWarmP w = true := by
    obtain ⟨n,h,_⟩ := pFee v hv
    exact List.any_eq_true.mpr ⟨r v, List.mem_range.mpr (by have := K v; omega), by simp [h]⟩
  have oneG (v : V) (hv : v ∈ G) : hasWarmG w = true :=
    List.any_eq_true.mpr ⟨r v,List.mem_range.mpr (by have := K v; omega),(gFee v hv).1⟩
  have int (v : V) (hv : v ∈ G) (u : V) (hu : u ∈ G) (edge : u ∈ g.out v) :
      f v ≤ warmInternal t w := by
    refine (gBill v hv u edge (gRank u hu)).trans ?_
    unfold warmInternal
    have hk : r u < 13 := by have := K u; omega
    simpa only [(gFee u hu).1, if_true] using
      (Numeric.le_maxN (fun n => if w.oneHard n then unaryDrop t (w.donorCutoff n) n else 0) hk)
  rcases cases with empty | one | one | two | three | mixed
  · obtain ⟨hp,hg,he⟩ := empty
    have lo0 : lower ≤ warmLowerBill w s.quota 0 0 := by simpa only [E, hp,hg,he] using lo'
    rw [Finset.card_eq_zero.mp hp, Finset.card_eq_zero.mp hg, Finset.sum_empty, Nat.add_zero, Nat.add_zero]
    exact lo0.trans warmRaw_le0
  · obtain ⟨hp,hg,he⟩ := one
    have loP : lower ≤ warmLowerBill w s.quota 1 0 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hp
    have hv' : v ∈ P := by simp [hv]
    obtain ⟨n,hn,hf⟩ := pFee v hv'
    have price : n ≤ warmStandalone w := by
      unfold warmStandalone
      have hk : r v < 13 := by have := K v; omega
      simpa [hn] using Numeric.le_maxN (fun a => (w.noHard a).getD 0) hk
    simp only [hv, Finset.card_eq_zero.mp hg,Finset.sum_singleton,Finset.sum_empty,Nat.add_zero]
    exact (Nat.add_le_add loP (hf.trans price)).trans (warmRaw_leP (oneP v hv'))
  · obtain ⟨hp,hg,he⟩ := one
    have loG : lower ≤ warmLowerBill w s.quota 1 1 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hg
    have hv' : v ∈ G := by simp [hv]
    simp only [hv, Finset.card_eq_zero.mp hp,Finset.sum_singleton,Finset.sum_empty,Nat.add_zero]
    exact (Nat.add_le_add loG (gFee v hv').2).trans (warmRaw_leG (oneG v hv'))
  · obtain ⟨hp,hg,he⟩ := two
    have loG : lower ≤ warmLowerBill w s.quota 2 1 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨u,v,hn,hG⟩ := Finset.card_eq_two.mp hg
    have hu : u ∈ G := by simp [hG]
    have hv : v ∈ G := by simp [hG]
    have price : f u + f v ≤ w.external + warmInternal t w := by
      by_cases h : v ∈ g.out u
      · rw [Nat.add_comm]
        exact Nat.add_le_add (gFee v hv).2 (int u hu v hv h)
      · exact Nat.add_le_add (gFee u hu).2 (int v hv u hu ((T.2 v u (Ne.symm hn)).mpr h))
    have hIns : u ∉ ({v} : Finset V) := by simpa using hn
    rw [Finset.card_eq_zero.mp hp,Finset.sum_empty,Nat.add_zero,hG,Finset.sum_insert hIns,
      Finset.sum_singleton]
    have paid : lower + f u + f v ≤ warmLowerBill w s.quota 2 1 + w.external + warmInternal t w := by
      simpa only [Nat.add_assoc] using Nat.add_le_add loG price
    simpa only [Nat.add_assoc] using paid.trans (warmRaw_leGG (t := t) (q := s.quota) (oneG u hu))
  · obtain ⟨hp,hg,he⟩ := three
    have loG : lower ≤ warmLowerBill w s.quota 3 0 := by simpa only [E, hp,hg,he] using lo'
    have price : ∑ v ∈ G, f v ≤ 3 * warmInternal t w := by
      calc
        _ ≤ ∑ _v ∈ G, warmInternal t w := by
          apply Finset.sum_le_sum
          intro v hv
          have h1 : 0 < ((g.out v).filter (fun u => u ∈ S)).card := by
            change 0 < inside g.out S v
            rw [eqCount,gOne v hv]
            decide
          obtain ⟨u,hu⟩ := Finset.card_pos.mp h1
          obtain ⟨edge,hS⟩ := Finset.mem_filter.mp hu
          have hG : u ∈ G := by
            by_contra hG
            have hB : u ∈ S \ (P ∪ G) := by
              simp [Finset.card_eq_zero.mp hp,hS,hG]
            have hE : u ∈ E := Finset.mem_filter.mpr ⟨hB,v,hv,edge⟩
            exact (Finset.ne_empty_of_mem hE) (Finset.card_eq_zero.mp he)
          exact int v hv u hG edge
        _ = _ := by simp [hg]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
    rw [Finset.card_eq_zero.mp hp,Finset.sum_empty,Nat.add_zero]
    exact (Nat.add_le_add loG price).trans (warmRaw_leGGG (oneG v hv))
  · obtain ⟨hp,hg,he⟩ := mixed
    have loG : lower ≤ warmLowerBill w s.quota 2 0 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨u,hU⟩ := Finset.card_eq_one.mp hp
    obtain ⟨v,hV⟩ := Finset.card_eq_one.mp hg
    have hu : u ∈ P := by simp [hU]
    have hv : v ∈ G := by simp [hV]
    have hne : v ≠ u := fun h => Finset.disjoint_left.mp dis hu (h ▸ hv)
    have edge : u ∈ g.out v := by
      apply (T.2 v u hne).mpr
      intro h
      exact ((countAt_eq_zero g).mp (pQuiet u hu) v h).not_ge (gRank v hv)
    obtain ⟨n,hn,hn'⟩ := pFee u hu
    have price : f u + f v ≤ warmPaired t w := by
      refine (Nat.add_le_add hn' (gBill v hv u edge (pRank u hu))).trans ?_
      let fee (a : Nat) := match w.noHard a with
        | none => 0
        | some n => n + unaryDrop t (w.donorCutoff a) a
      have hk : r u < 13 := by have := K u; omega
      have hmax : fee (r u) ≤ warmPaired t w := Numeric.le_maxN fee hk
      have eq : fee (r u) = n + unaryDrop t (w.donorCutoff (r u)) (r u) := by simp [fee,hn]
      exact eq.ge.trans hmax
    rw [hU,hV,Finset.sum_singleton,Finset.sum_singleton,Nat.add_assoc]
    exact (Nat.add_le_add loG price).trans (warmRaw_lePG (oneP u hu) (oneG v hv))

/- Normalize integer fees against a common positive profile scale. -/
def roundedCharge (C n : Nat) : Nat :=
  if C = 0 then 0 else (n+C-1)/C

theorem round_le {C n b : Nat} (h : n ≤ C*b) : roundedCharge C n ≤ b := by
  unfold roundedCharge
  split
  · exact Nat.zero_le _
  · rename_i hc
    apply (Nat.div_le_iff_le_mul (by omega : 0 < C)).mpr
    rw [Nat.mul_comm b C]
    omega

theorem le_scale_round {C n b : Nat} (h : n ≤ C*b) :
    n ≤ C * roundedCharge C n := by
  unfold roundedCharge
  split
  · simp_all
  · rename_i hc
    have hp : 0 < C := by omega
    have h1 := Nat.mod_add_div (n+C-1) C
    have h2 := Nat.mod_lt (n+C-1) hp
    omega

/- The upward crossing bound for unary predicates with an attainable hard
cutoff and strong quota at most one. -/
theorem warm_rise {ko : Nat} (g : Graph V) (T : Tournament g.out)
    (prefixBound : ∀ H : Finset V,
      (Finset.univ.filter fun v => v ∉ H ∧ inside g.out H v = 0).card ≤ Graph212.paleyCap H.card 0)
    (recipe : Fin ko → Spec) {t C : Nat} {w : WarmSummary}
    {child : (I → Bool) → Nat} {x : V × I → Bool} {i j : Fin ko}
    (B : BoundsProfile 12 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 12)
    (valid : ∀ i, Valid 12 (recipe i))
    (ordered : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j))
    (le : i ≤ j) (smallQ : (recipe j).quota ≤ 1)
    (highTarget : ∀ d ≤ (recipe j).quota, (recipe j).hard ≤ (recipe j).target d)
    (summary : warmOK t (recipe i) (recipe j) w = true)
    (boundedCut : ∀ r ≤ 12, w.donorCutoff r ≤ r)
    (old : ¬ levelWins g (recipe i) (socketRanks child x)) :
    (rising (compose g recipe child) x j).card ≤ C * warmRaw t (recipe j).quota w := by
  classical
  let r := socketRanks child x
  let s := recipe j
  let a := recipe i
  let repairs := rowRepairs g s child x
  let fee (v : V) := roundedCharge C (repairs v).card
  let A := Finset.univ.filter fun v => (repairs v).Nonempty
  have bound (v : V) (hv : v ∈ A) : WarmRowBound (g := g) a s t C w child x v :=
    Classical.choice (warmRowBound B K (valid i) (valid j) (ordered i j le) smallQ highTarget
      summary boundedCut (fun h => old ⟨v,h⟩) (Finset.mem_filter.mp hv).2)
  have coverRaw : (rising (compose g recipe child) x j).card ≤ ∑ v ∈ A, (repairs v).card := by
    apply card_le_sum_of_cover (rising (compose g recipe child) x j) A repairs
    intro p hp
    obtain ⟨v,hv⟩ := (levelWins_iff_le_rank g recipe (nested_of_ordered g recipe ordered) _ j).mpr
      (Finset.mem_filter.mp hp).2
    have h : p ∈ repairs v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      convert hv using 2
      congr 1
      exact Subsingleton.elim _ _
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨p,h⟩⟩,h⟩
  have cover : (rising (compose g recipe child) x j).card ≤ C * ∑ v ∈ A, fee v := by
    refine coverRaw.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v hv => le_scale_round (bound v hv).bill)
  let L := A.filter fun v => r v < s.soft
  let M := A.filter fun v => s.soft ≤ r v ∧ r v < s.hard
  let P := A.filter fun v => s.hard ≤ r v ∧ hardCount g s r v = 0
  let G := A.filter fun v => s.hard ≤ r v ∧ hardCount g s r v = 1
  let H := P ∪ G
  let S := Finset.univ.filter fun v => s.hard ≤ r v
  let E := heads g.out G (S \ H)
  have lm : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro v hl hm
    exact (Finset.mem_filter.mp hl).2.not_ge (Finset.mem_filter.mp hm).2.1
  have pg : Disjoint P G := by
    apply Finset.disjoint_left.mpr
    intro v hp hg
    exact Nat.zero_ne_one ((Finset.mem_filter.mp hp).2.2.symm.trans (Finset.mem_filter.mp hg).2.2)
  have he : Disjoint H E :=
    Finset.disjoint_left.mpr (fun v hh hE => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hE).1).2 hh)
  have hrP : ∀ v ∈ P, s.hard ≤ r v := fun _ h => (Finset.mem_filter.mp h).2.1
  have hrG : ∀ v ∈ G, s.hard ≤ r v := fun _ h => (Finset.mem_filter.mp h).2.1
  have hrH : ∀ v ∈ H, s.hard ≤ r v :=
    fun v h => (Finset.mem_union.mp h).elim (hrP v) (hrG v)
  have hrL : ∀ v ∈ L, r v < s.hard :=
    fun _ h => (Finset.mem_filter.mp h).2.trans_le (valid j).soft_le_hard
  have hrM : ∀ v ∈ M, s.soft ≤ r v ∧ r v < s.hard :=
    fun _ h => (Finset.mem_filter.mp h).2
  have lmH : Disjoint (L ∪ M) H := by
    apply Finset.disjoint_left.mpr
    intro v hv hh
    exact ((Finset.mem_union.mp hv).elim (hrL v) (fun hm => (hrM v hm).2)).not_ge (hrH v hh)
  have subsetH : H ⊆ A := fun _ h =>
    (Finset.mem_union.mp h).elim (fun hp => (Finset.mem_filter.mp hp).1) (fun hg => (Finset.mem_filter.mp hg).1)
  have part : A = (L ∪ M) ∪ H := by
    ext v
    simp only [L,M,H,P,G,Finset.mem_union,Finset.mem_filter]
    refine ⟨fun hv => ?_, fun h => h.elim (fun hom => hom.elim And.left And.left) (fun hpg => hpg.elim And.left And.left)⟩
    by_cases hL : r v < s.soft
    · exact .inl (.inl ⟨hv,hL⟩)
    by_cases hM : r v < s.hard
    · exact .inl (.inr ⟨hv,Nat.le_of_not_gt hL,hM⟩)
    have hb := (bound v hv).hard
    change hardCount g s r v ≤ 1 at hb
    have z : hardCount g s r v = 0 ∨ hardCount g s r v = 1 := by omega
    exact .inr (z.imp (fun h => ⟨hv,Nat.le_of_not_gt hM,h⟩) (fun h => ⟨hv,Nat.le_of_not_gt hM,h⟩))
  have quiet : ∀ v ∈ L ∪ M, hardCount g s r v = 0 := by
    intro v hv
    obtain hl | hm := Finset.mem_union.mp hv
    · exact ((bound v (Finset.mem_filter.mp hl).1).quiet (hrL v hl)).1
    · exact ((bound v (Finset.mem_filter.mp hm).1).quiet (hrM v hm).2).1
  have mQuota : ∀ v ∈ M, softCount g s r v ≤ s.quota :=
    fun v hv => ((bound v (Finset.mem_filter.mp hv).1).quiet (hrM v hv).2).2.1
  have hQuota : ∀ v ∈ H, softCount g s r v ≤ s.quota+1 :=
    fun v hv => (bound v (subsetH hv)).quota
  obtain ⟨hlCap,hMCap⟩ := warmLower_counts g T prefixBound s (valid j).soft_le_hard r L M H E
    lm he hrL hrM hrH (fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2)
    quiet mQuota hQuota
  have lowFee : ∑ v ∈ L, fee v ≤ L.card*w.low := by
    calc
      _ ≤ ∑ _v ∈ L, w.low := by
        apply Finset.sum_le_sum
        intro v hv
        apply round_le
        simpa only [if_pos (show socketRanks child x v < s.soft from (Finset.mem_filter.mp hv).2)] using
          ((bound v (Finset.mem_filter.mp hv).1).quiet (hrL v hv)).2.2
      _ = _ := by simp
  have midFee : ∑ v ∈ M, fee v ≤ M.card*w.middle := by
    calc
      _ ≤ ∑ _v ∈ M, w.middle := by
        apply Finset.sum_le_sum
        intro v hv
        apply round_le
        simpa only [if_neg (show ¬socketRanks child x v < s.soft from (hrM v hv).1.not_gt)] using
          ((bound v (Finset.mem_filter.mp hv).1).quiet (hrM v hv).2).2.2
      _ = _ := by simp
  have lowTotal := (Nat.add_le_add lowFee midFee).trans (warmLowerBill_bound w hlCap hMCap)
  have pFee : ∀ v ∈ P, ∃ n, w.noHard (r v) = some n ∧ fee v ≤ n := by
    intro v hv
    let b := bound v (Finset.mem_filter.mp hv).1
    have hz : (warmState t a s (r v) (softCount g s r v) b.enc.rank0 b.enc.rank1).hardCount = 0 :=
      (b.enc.hard (valid j).soft_le_hard).trans (Finset.mem_filter.mp hv).2.2
    obtain ⟨n,hn,hp⟩ := b.bounds.2.2.1 (hrP v hv) hz
    exact ⟨n,hn,round_le (b.bill.trans (Nat.mul_le_mul_left C hp))⟩
  have gFee : ∀ v ∈ G, w.oneHard (r v) = true ∧ fee v ≤ w.external := by
    intro v hv
    let b := bound v (Finset.mem_filter.mp hv).1
    have hz : (warmState t a s (r v) (softCount g s r v) b.enc.rank0 b.enc.rank1).hardCount = 1 :=
      (b.enc.hard (valid j).soft_le_hard).trans (Finset.mem_filter.mp hv).2.2
    obtain ⟨hG,hp⟩ := b.bounds.2.2.2.1 (hrG v hv) hz
    exact ⟨hG,round_le (b.bill.trans (Nat.mul_le_mul_left C hp))⟩
  refine cover.trans (Nat.mul_le_mul_left C ?_)
  rw [part,Finset.sum_union lmH,Finset.sum_union lm]
  change _ + (∑ v ∈ P ∪ G, fee v) ≤ _
  rw [Finset.sum_union pg, ← Nat.add_assoc]
  exact warm_high_payment g T s r fee w t (fun _ => K _) P G pg hrP hrG
    (fun v hv => (Finset.mem_filter.mp hv).2.2) (fun v hv => (Finset.mem_filter.mp hv).2.2)
    pFee gFee (fun v hv u hu hr => round_le ((bound v (Finset.mem_filter.mp hv).1).hardBill
      (Finset.mem_filter.mp hv).2.2 u hu hr)) _ lowTotal

end Lean2144209.Unary212

-- Source module: Unary144ConcreteWarm
namespace Lean2144209.Concrete212

open Lean2144209.Unary212 Lean2144209.Graph212 Lean2144209.Numeric212
open scoped Classical

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem warmRecipeFacts :
    ∀ c : Fin 12, (unarySpecs c).hard ≠ 13 →
      (unarySpecs c).quota ≤ 1 ∧
      ∀ d : Fin 2, d.val ≤ (unarySpecs c).quota →
        (unarySpecs c).hard ≤ (unarySpecs c).target d.val := by
  decide +kernel

theorem warmCutsZero : ∀ (i j : Fin 12) (r : Fin 13),
    (warmSummary 0 i j).donorCutoff r ≤ r.val := by
  decide +kernel

theorem warmCutsFive : ∀ (i j : Fin 12) (r : Fin 13),
    (warmSummary 5 i j).donorCutoff r ≤ r.val := by
  decide +kernel

theorem unaryConcreteWarm : WarmTransfer212 := by
  intro I _ child K C t ht B x i j ij hj summary old
  obtain ⟨small,target⟩ := warmRecipeFacts j hj
  have prefixBound (S : Finset Paley) :
      (Finset.univ.filter fun v => v ∉ S ∧ inside unaryGraph.out S v = 0).card ≤
        paleyCap S.card 0 := by
    simpa only [Nat.le_zero] using unaryCaps.prefixBound S 0
  apply warm_rise unaryGraph unaryTournament prefixBound unarySpecs B K
    unary_valid unaryOrdered ij small (fun d hd => target ⟨d,by omega⟩ hd) summary _ old
  intro r hr
  let z : Fin 13 := ⟨r,by omega⟩
  subst ht
  exact warmCutsZero i j z

end Lean2144209.Concrete212

-- Source module: TransferLossNumeric
namespace Lean2144209.Numeric

open Transfer

theorem accepts_iff_target (e : Entry) (d x y : Nat) :
    e.accepts d x y = true ↔ target e.quota e.toRowSpec.lower e.toRowSpec.upper d (x+1) (y+1) := by
  simp [Entry.accepts, target,meets_iff_min_max,Entry.toRowSpec, and_assoc]

theorem needed_eq_need (e : Entry) (d x : Nat) (h : e.lo d ≤ x) :
    needed (e.toRowSpec.lower d) (e.toRowSpec.upper d) (x+1) = some (e.need d x+1) := by
  by_cases hhi : e.hi d ≤ x <;> simp [needed, Entry.toRowSpec, Entry.need,h,hhi]

theorem maxN_upper {n : Nat} (f : Nat → Nat) {m : Nat} (h : ∀ i < n, f i ≤ m) :
    maxN n f ≤ m := by
  have aux (xs : List Nat) (g : ∀ i ∈ xs, f i ≤ m) (z : Nat) (hz : z ≤ m) :
      xs.foldl (fun a i => max a (f i)) z ≤ m := by
    induction xs generalizing z with
    | nil => exact hz
    | cons x xs ih =>
      exact ih (fun i hi => g i (by simp [hi])) _ (max_le hz (g x (by simp)))
  exact aux _ (fun i hi => h i (List.mem_range.mp hi)) _ (Nat.zero_le _)

theorem capacity1_eq {e : Entry} {x y d : Nat}
    (h : isCapacity e.toRowSpec (x+1) (y+1) d) : e.capacity1 x y = d+1 := by
  have hd := (h d).2 le_rfl
  have ha := (accepts_iff_target e d x y).2 hd
  apply Nat.le_antisymm
  · apply maxN_upper
    intro i _
    by_cases hi : e.accepts i x y = true
    · simp only [hi,if_true]
      have := (h i).1 ((accepts_iff_target e i x y).1 hi)
      omega
    · simp [hi]
  · have hb := le_maxN (fun i => if e.accepts i x y then i+1 else 0) (show d < e.quota+1 by have := hd.1; exact Nat.lt_succ_of_le this)
    change d+1 ≤ maxN _ _
    simpa only [ha,if_true] using hb

theorem cap_le_next_contradiction {e : Entry} {x y d : Nat} (reg : Regular e.toRowSpec)
    (nt : ¬ target e.quota e.toRowSpec.lower e.toRowSpec.upper d (x+1) (y+1)) :
    e.capacity1 x y ≤ d := by
  apply maxN_upper
  intro i _
  by_cases hi : e.accepts i x y = true
  · simp only [hi,if_true]
    by_contra! hb
    apply nt
    exact target_mono_count reg.lower_mono reg.upper_mono (by omega) ((accepts_iff_target e i x y).1 hi)
  · simp [hi]

theorem capacity1_comm (e : Entry) (x y : Nat) : e.capacity1 x y = e.capacity1 y x := by
  unfold Entry.capacity1
  congr 1
  funext d
  have h : e.accepts d x y = e.accepts d y x := by simp only [Entry.accepts,min_comm x y,max_comm x y]
  rw [h]

theorem lossAt_comm (p : Profile) (a c : Entry) (n : Option Entry) (x y : Nat) :
    lossAt p a c n x y = lossAt p a c n y x := by
  cases n with
  | none => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,Nat.add_comm]
  | some e => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,capacity1_comm e x y,Nat.add_comm]

open scoped Classical

/- The exact checker price covers all bit flips that kill a fixed winning row,
including the optional discard at the next level. -/
theorem row_loss_le_lossAt {N : Nat} {I : Type} [Fintype I] [DecidableEq I]
    {rank : (I → Bool) → Nat} {P : Profile} (C : Nat)
    (H : BoundsProfile 22 rank (fun i j => C*P.up i j) (fun i j => C*P.down i j))
    (height : ∀ z, rank z ≤ 22) (input : Fin N → Bool → I → Bool)
    {A : Arena N} {a c : Entry} (ra : Regular a.toRowSpec) (rc : Regular c.toRowSpec)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) (gb : a.guard < 22)
    (v : Fin N) (hD : (guardSockets A v).card ≤ 3014)
    (wins : rowWins A c.toRowSpec (fun w b => rank (input w b)) v)
    (next : Option Entry) (rn : ∀ e ∈ next, Regular e.toRowSpec)
    (excluded : ∀ e ∈ next, e.guard = c.guard →
      ¬ rowWins A e.toRowSpec (fun w b => rank (input w b)) v) :
    ((Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z : (Fin N × Bool) × I =>
        ¬rowWins A a.toRowSpec (postAt rank input z.1 z.2) v)).card ≤
      C * lossAt P a c next (rank (input v false)-1) (rank (input v true)-1) := by
  classical
  let r := fun w b => rank (input w b)
  let X := r v false-1
  let Y := r v true-1
  have hw := (wins_iff_target _ _ _ _).mp wins
  have positive (b : Bool) : 0 < r v b := by
    have hgl := rc.above_guard _ hw.1
    have hcg : 0 < c.toRowSpec.guard := Nat.zero_lt_succ _
    cases b
    · exact hcg.trans_le (hgl.trans hw.2.1)
    · exact hcg.trans_le (hgl.trans hw.2.2.1)
  have hx : X+1 = r v false := Nat.sub_add_cancel (positive false)
  have hy : Y+1 = r v true := Nat.sub_add_cancel (positive true)
  obtain ⟨d, hs, hd⟩ := exists_capacity rc hw
  have hs' : isCapacity c.toRowSpec (X+1) (Y+1) d := by rw [hx,hy]; exact hs
  have cc : c.capacity1 X Y = d+1 := capacity1_eq hs'
  have ws := target_weaken_same ord ((hs d).2 le_rfl)
  obtain ⟨w, hwc, hwd⟩ := exists_capacity ra ws
  have hwc' : isCapacity a.toRowSpec (X+1) (Y+1) w := by rw [hx,hy]; exact hwc
  have cw : a.capacity1 X Y = w+1 := capacity1_eq hwc'
  have capIff : isCapacity a.toRowSpec (r v false) (r v true) d ↔ w = d := by
    constructor
    · intro h
      have wd := (h w).1 ((hwc w).2 le_rfl)
      omega
    · rintro rfl; exact hwc
  let need := fun b => a.need d (r v (!b)-1)+1
  have hn (b : Bool) :
      needed (a.toRowSpec.lower d) (a.toRowSpec.upper d) (r v (!b)) = some (need b) := by
    have eq := Nat.sub_add_cancel (positive (!b))
    have hlow : a.toRowSpec.lower d ≤ r v (!b) := by cases b <;> first | exact ws.2.1 | exact ws.2.2.1
    have le : a.lo d ≤ r v (!b)-1 := by change a.lo d+1 ≤ r v (!b) at hlow; omega
    have hh := needed_eq_need a d _ le
    rw [eq] at hh
    exact hh
  have old := row_loss_count H height input ra rc ord (Nat.zero_lt_succ _) gb v 3014 hD wins d hs need hn
  have nNext : next.any (fun e => e.guard == c.guard && c.capacity1 X Y ≤ e.capacity1 X Y) = false := by
    cases next with
    | none => rfl
    | some e =>
      simp only [Option.any_some, Bool.and_eq_false_iff]
      by_cases he : e.guard=c.guard
      · right
        have nc := capacity_discard (A:=A) (c:=c.toRowSpec) (next:=e.toRowSpec)
          (show c.toRowSpec.guard = e.toRowSpec.guard by simp [Entry.toRowSpec,he])
          (rn e (by simp)) hd (excluded e (by simp) he)
        have nx := cap_le_next_contradiction (x:=X) (y:=Y) (rn e (by simp))
          (by rw [hx,hy]; exact nc)
        rw [cc]
        simp only [decide_eq_false_iff_not]
        omega
      · left; simpa using he
  change _ ≤ C * lossAt P a c next X Y
  change _ ≤ C * P.down (need false-1) (r v false-1) +
    C * P.down (need true-1) (r v true-1) +
    (if isCapacity a.toRowSpec (r v false) (r v true) d then
      (3014-d)*(C*P.up (c.toRowSpec.guard-1) (a.toRowSpec.guard-1)) else 0) at old
  apply old.trans
  unfold lossAt
  dsimp only
  rw [nNext,cc,cw]
  simp only [Nat.add_sub_cancel, Bool.or_false, beq_iff_eq,
    Nat.add_right_cancel_iff, Nat.add_one_ne_zero]
  change _ ≤ C * (P.down (a.need d Y) X + P.down (a.need d X) Y +
    (if w=d then (3014-d)*P.up c.guard a.guard else 0))
  simp only [capIff]
  by_cases he : w=d <;>
    simp [he,need,X,Y,Entry.toRowSpec,Nat.mul_add,Nat.mul_left_comm,Nat.mul_assoc]

end Lean2144209.Numeric

-- Source module: Paired144Loss
namespace Lean2144209.Paired212
open Transfer Numeric

/- Finite upper price of destroying a fixed paired winner. -/
theorem lossAt_comm (up down : Nat → Nat → Nat) (D : Nat) (a c : Entry) (n : Option Entry) (x y : Nat) :
    lossAt up down D a c n x y = lossAt up down D a c n y x := by
  cases n with
  | none => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,Nat.add_comm]
  | some e => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,capacity1_comm e x y,Nat.add_comm]

open scoped Classical

/- The exact checker price covers all bit flips that kill a fixed winning row,
including the optional discard at the next level. -/
theorem row_loss_le_lossAt {N : Nat} {I : Type} [Fintype I] [DecidableEq I]
    {rank : (I → Bool) → Nat} (up down : Nat → Nat → Nat) (C D : Nat)
    (H : BoundsProfile 12 rank (fun i j => C*up i j) (fun i j => C*down i j))
    (height : ∀ z, rank z ≤ 12) (input : Fin N → Bool → I → Bool)
    {A : Arena N} {a c : Entry} (ra : Regular a.toRowSpec) (rc : Regular c.toRowSpec)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) (gb : a.guard < 12)
    (v : Fin N) (hD : (A.slots v).card ≤ D)
    (wins : rowWins A c.toRowSpec (fun w b => rank (input w b)) v)
    (next : Option Entry) (rn : ∀ e ∈ next, Regular e.toRowSpec)
    (excluded : ∀ e ∈ next, e.guard = c.guard →
      ¬ rowWins A e.toRowSpec (fun w b => rank (input w b)) v) :
    ((Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z : (Fin N × Bool) × I =>
        ¬rowWins A a.toRowSpec (postAt rank input z.1 z.2) v)).card ≤
      C * lossAt up down D a c next (rank (input v false)-1) (rank (input v true)-1) := by
  classical
  let r := fun w b => rank (input w b)
  let X := r v false-1
  let Y := r v true-1
  have hw := (wins_iff_target _ _ _ _).mp wins
  have positive (b : Bool) : 0 < r v b := by
    have hgl := rc.above_guard _ hw.1
    have hcg : 0 < c.toRowSpec.guard := Nat.zero_lt_succ _
    cases b
    · exact hcg.trans_le (hgl.trans hw.2.1)
    · exact hcg.trans_le (hgl.trans hw.2.2.1)
  have hx : X+1 = r v false := Nat.sub_add_cancel (positive false)
  have hy : Y+1 = r v true := Nat.sub_add_cancel (positive true)
  obtain ⟨d, hs, hd⟩ := exists_capacity rc hw
  have hs' : isCapacity c.toRowSpec (X+1) (Y+1) d := by rw [hx,hy]; exact hs
  have cc : c.capacity1 X Y = d+1 := capacity1_eq hs'
  have ws := target_weaken_same ord ((hs d).2 le_rfl)
  obtain ⟨w, hwc, hwd⟩ := exists_capacity ra ws
  have hwc' : isCapacity a.toRowSpec (X+1) (Y+1) w := by rw [hx,hy]; exact hwc
  have cw : a.capacity1 X Y = w+1 := capacity1_eq hwc'
  have capIff : isCapacity a.toRowSpec (r v false) (r v true) d ↔ w = d := by
    constructor
    · intro h
      have wd := (h w).1 ((hwc w).2 le_rfl)
      omega
    · rintro rfl; exact hwc
  let need := fun b => a.need d (r v (!b)-1)+1
  have hn (b : Bool) :
      needed (a.toRowSpec.lower d) (a.toRowSpec.upper d) (r v (!b)) = some (need b) := by
    have eq := Nat.sub_add_cancel (positive (!b))
    have hlow : a.toRowSpec.lower d ≤ r v (!b) := by cases b <;> first | exact ws.2.1 | exact ws.2.2.1
    have le : a.lo d ≤ r v (!b)-1 := by change a.lo d+1 ≤ r v (!b) at hlow; omega
    have hh := needed_eq_need a d _ le
    rw [eq] at hh
    exact hh
  have old := row_loss_count H height input ra rc ord (Nat.zero_lt_succ _) gb v D hD wins d hs need hn
  have nNext : next.any (fun e => e.guard == c.guard && c.capacity1 X Y ≤ e.capacity1 X Y) = false := by
    cases next with
    | none => rfl
    | some e =>
      simp only [Option.any_some, Bool.and_eq_false_iff]
      by_cases he : e.guard=c.guard
      · right
        have nc := capacity_discard (A:=A) (c:=c.toRowSpec) (next:=e.toRowSpec)
          (show c.toRowSpec.guard = e.toRowSpec.guard by simp [Entry.toRowSpec,he])
          (rn e (by simp)) hd (excluded e (by simp) he)
        have nx := cap_le_next_contradiction (x:=X) (y:=Y) (rn e (by simp))
          (by rw [hx,hy]; exact nc)
        rw [cc]
        simp only [decide_eq_false_iff_not]
        omega
      · left; simpa using he
  change _ ≤ C * lossAt up down D a c next X Y
  change _ ≤ C * down (need false-1) (r v false-1) +
    C * down (need true-1) (r v true-1) +
    (if isCapacity a.toRowSpec (r v false) (r v true) d then
      (D-d)*(C*up (c.toRowSpec.guard-1) (a.toRowSpec.guard-1)) else 0) at old
  apply old.trans
  unfold lossAt
  dsimp only
  rw [nNext,cc,cw]
  simp only [Nat.add_sub_cancel, Bool.or_false, beq_iff_eq,
    Nat.add_right_cancel_iff, Nat.add_one_ne_zero]
  change _ ≤ C * (down (a.need d Y) X + down (a.need d X) Y +
    (if w=d then (D-d)*up c.guard a.guard else 0))
  simp only [capIff]
  by_cases he : w=d <;>
    simp [he,need,X,Y,Entry.toRowSpec,Nat.mul_add,Nat.mul_left_comm,Nat.mul_assoc]


end Lean2144209.Paired212

-- Source module: Paired144LossStage
namespace Lean2144209.Paired212
open Transfer Numeric Numeric212
open scoped Classical

noncomputable def composed {N k : Nat} {I : Type*} (A : Arena N) (R : Fin k → RowSpec)
    (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool) : Nat :=
  gateRank A R (fun v b => rank (fun w => x ((v,b),w)))

/- A single flip projects to the prescribed socket of the paired gate. -/
theorem composed_flip {N k : Nat} {I : Type} [DecidableEq I] (A : Arena N) (R : Fin k → RowSpec)
    (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool) (z : (Fin N × Bool) × I) :
    composed A R rank (flip x {z}) =
      gateRank A R (postAt rank (fun v b w => x ((v,b),w)) z.1 z.2) := by
  apply congrArg (gateRank A R)
  funext p b
  rw [postAt]
  split_ifs with h
  · apply congrArg rank
    funext w
    have eq : ((p,b),w) = z ↔ w = z.2 := by
      exact ⟨fun hz => congrArg Prod.snd hz,fun hw => Prod.ext h hw⟩
    simp [flip, eq]
  · apply congrArg rank
    funext w
    have ne : ((p,b),w) ≠ z := fun eq => h (congrArg Prod.fst eq)
    simp [flip, ne]

/- Losing the weak level destroys every row that could witness it. -/
theorem falling_le_row_losses {N k : Nat} {I : Type} [Fintype I] (A : Arena N)
    (R : Fin k → RowSpec) (rank : (I → Bool) → Nat)
    (x : ((Fin N × Bool) × I) → Bool) (i : Fin k) (v : Fin N) :
    (falling (composed A R rank) x i.val).card ≤
      ((Finset.univ : Finset ((Fin N × Bool) × I)).filter fun z =>
        ¬ rowWins A (R i) (postAt rank (fun v b w => x ((v,b),w)) z.1 z.2) v).card := by
  classical
  apply Finset.card_le_card
  intro z hz
  have hz' := (Finset.mem_filter.mp hz).2
  change composed A R rank (@flip _ (Classical.decEq _) x {z}) < _ at hz'
  have he : @flip _ (Classical.decEq _) x {z} = flip x {z} :=
    congrArg (fun dec => @flip _ dec x {z}) (Subsingleton.elim _ _)
  rw [he, composed_flip] at hz'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hw => hz'.not_ge
    (le_gateRank_of_wins _ _ _ i ⟨v,hw⟩)⟩

/- Price for either a lower crossing or an exact shell of the strong level. -/
theorem loss_stage {N : Nat} {I : Type} [Fintype I] (A : Arena N)
    (E : Fin 12 → Entry) (regular : ∀ i, Regular (E i).toRowSpec)
    (ordered : ∀ i j, i ≤ j → OrderedEntries (E i).toRowSpec (E j).toRowSpec)
    (nested : LevelsNested A (fun i => (E i).toRowSpec))
    (guard_lt : ∀ i, (E i).guard < 12)
    (rank : (I → Bool) → Nat) (height : ∀ x, rank x ≤ 12)
    (up down : Nat → Nat → Nat) (C D : Nat) (slotBound : ∀ v, (A.slots v).card ≤ D)
    (child : BoundsProfile 12 rank (fun i j => C*up i j) (fun i j => C*down i j))
    (x : ((Fin N × Bool) × I) → Bool) (i j : Fin 12) (hij : i ≤ j)
    (strong : j.val+1 ≤ composed A (fun i => (E i).toRowSpec) rank x)
    (next : Option (Fin 12))
    (excluded : ∀ n ∈ next, composed A (fun i => (E i).toRowSpec) rank x < n.val+1)
    (amount : Nat) (check : ∀ (u v : Fin 12), u ≤ v →
      lossAt up down D (E i) (E j) (next.map E) u.val v.val ≤ amount) :
    (falling (composed A (fun i => (E i).toRowSpec) rank) x i.val).card ≤ C*amount := by
  classical
  let r := fun v b => rank (fun w => x ((v,b),w))
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A _ nested r j).2 strong
  have validNext : ∀ e ∈ next.map E, Regular e.toRowSpec := by
    intro e he
    obtain ⟨n,hn,rfl⟩ := Option.mem_map.mp he
    exact regular n
  have excludeNext : ∀ e ∈ next.map E, e.guard = (E j).guard → ¬ rowWins A e.toRowSpec r v := by
    intro e he _ hrow
    obtain ⟨n,hn,rfl⟩ := Option.mem_map.mp he
    exact (excluded n hn).not_ge (le_gateRank_of_wins A _ r n ⟨v,hrow⟩)
  let u : Fin 12 := ⟨r v false - 1, by have := height (fun w => x ((v,false),w)); dsimp [r]; omega⟩
  let w : Fin 12 := ⟨r v true - 1, by have := height (fun w => x ((v,true),w)); dsimp [r]; omega⟩
  have verify : lossAt up down D (E i) (E j) (next.map E) u.val w.val ≤ amount := by
    rcases le_total u w with h|h
    · exact check u w h
    · rw [lossAt_comm]; exact check w u h
  have cnt := row_loss_le_lossAt up down C D child height (fun v b w => x ((v,b),w))
    (regular i) (regular j) (ordered i j hij) (guard_lt i) v (slotBound v) hv _ validNext excludeNext
  exact (falling_le_row_losses A _ rank x i v).trans (cnt.trans (Nat.mul_le_mul_left C verify))

end Lean2144209.Paired212

-- Source module: Numeric144PairedLoss
namespace Lean2144209.Numeric212

open Transfer Numeric Paired212

theorem pairedLossAt_le_raw (t code : Nat) (x y : Fin 12) (hxy : x ≤ y) :
    Paired212.lossAt (up t) (down t) (slots t) (entries t (pairedLossA code))
      (entries t (pairedLossC code)) ((pairedLossNext code).map (entries t)) x y ≤
    pairedLossRaw t code := by
  unfold pairedLossRaw
  dsimp only
  apply le_trans _ (le_maxN _ x.isLt)
  have hx : x.val ≤ y.val := hxy
  have hy := y.isLt
  have h := le_maxN (fun d => Paired212.lossAt (up t) (down t) (slots t)
    (entries t (pairedLossA code)) (entries t (pairedLossC code))
      ((pairedLossNext code).map (entries t)) x (x + d)) (i := y.val-x.val) (by omega : y.val-x.val < 12-x.val)
  simpa only [Nat.add_sub_of_le hx] using h

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem chk1 : ∀ i j : Fin 12, i ≤ j → pairedLossWitnessOK 1 i j := SensitivityCampaign.pairedNumeric2144209_1.2
theorem chk2 : ∀ i j : Fin 12, i ≤ j → pairedLossWitnessOK 2 i j := SensitivityCampaign.pairedNumeric2144209_2.2
theorem chk3 : ∀ i j : Fin 12, i ≤ j → pairedLossWitnessOK 3 i j := SensitivityCampaign.pairedNumeric2144209_3.2
theorem chk4 : ∀ i j : Fin 12, i ≤ j → pairedLossWitnessOK 4 i j := SensitivityCampaign.pairedNumeric2144209_4.2

theorem pairedLossChecked {t : Nat} (ht : t < 5) (hp : t % 5 ≠ 0)
    {i j : Fin 12} (hij : i ≤ j) : pairedLossWitnessOK t i j := by
  have ht' : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  rcases ht' with rfl|rfl|rfl|rfl
  · exact chk1 i j hij
  · exact chk2 i j hij
  · exact chk3 i j hij
  · exact chk4 i j hij

theorem paired_falling_le {N : Nat} {I : Type} [Fintype I] (A : Paired212.Arena N)
    (t : Nat) (ht : t < 5) (hp : t % 5 ≠ 0)
    (rank : (I → Bool) → Nat) (height : ∀ x, rank x ≤ 12) (C : Nat)
    (slotBound : ∀ v, (A.slots v).card ≤ slots t)
    (child : BoundsProfile 12 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Fin N × Bool) × I) → Bool) (i j : Fin 12) (hij : i ≤ j)
    (heq : composed A (recipe t) rank x = j.val+1) :
    (falling (composed A (recipe t) rank) x i.val).card ≤ C*down (t+1) i j := by
  let l := lossWitness t i j
  let a := pairedLossA l
  let c := pairedLossC l
  let n := pairedLossNext l
  have W := pairedLossChecked ht hp hij
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧
    lossNextOK n j ∧ _ at W
  obtain ⟨hia,hac,hcj,hn,hfee⟩ := W
  have succBound : ∀ p ∈ n, composed A (recipe t) rank x < p.val+1 := by
    intro p hpt
    cases he : n with
    | none => simp [he] at hpt
    | some pp =>
      have E : pp = p := by simpa [he] using hpt
      have ep : pp.val = j.val+1 := by simpa [lossNextOK, he] using hn
      rw [heq, ← E, ep]
      omega
  have st := loss_stage A (entries t) (recipe_regular t hp) (recipe_entries t hp)
    (recipe_nested A t hp) (fun r => by
      have h := (recipe_valid t hp r).lower_zero_le
      change (entries t r).lo 0 + 1 ≤ 12 at h
      exact (show (entries t r).guard ≤ (entries t r).lo 0 from
        Nat.le_of_succ_le_succ ((recipe_regular t hp r).above_guard 0 (Nat.zero_le _))).trans_lt (by omega))
    rank height (up t) (down t) C (slots t) slotBound child x a c hac
    (heq.symm ▸ Nat.succ_le_succ hcj) n succBound (pairedLossRaw t l)
    (fun u v huv => pairedLossAt_le_raw t l u v huv)
  exact (Finset.card_le_card (falling_monotone _ _ hia)).trans
    (st.trans (Nat.mul_le_mul_left _ hfee))

end Lean2144209.Numeric212

-- Source module: Paired144Stage
namespace Lean2144209.Concrete212

open Graph212 Numeric212

/- Upward transfer for one of the paired gates on the given finite graph. -/
def PairedRise212 {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) : Prop :=
  ∀ {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (C : Nat)
    (height : ∀ w, rank w ≤ 12)
    (child : BoundsProfile 12 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Paired212.Rows G d × Bool) × I) → Bool) (i j : Fin 12) (ij : i ≤ j),
    Paired212.composed (Paired212.arena g) (Paired212.recipe t) rank x < i.val+1 →
    (rising (Paired212.composed (Paired212.arena g) (Paired212.recipe t) rank) x j.val).card ≤
      C*up (t+1) i j

theorem pairedStageWithRise {G d t : Nat} [NeZero G] (g : Signed G)
    (ht : t < 5) (hp : t % 5 ≠ 0)
    (slotBound : ∀ v : Paired212.Rows G d, ((Paired212.arena g).slots v).card ≤ slots t)
    (rise : PairedRise212 (d := d) g t) :
    StageBounds (pairedGate g d t hp) t := by
  intro I _ rank C height before
  constructor
  · intro x i j ij jlt old
    exact rise rank C height before x ⟨i,ij.trans_lt jlt⟩ ⟨j,jlt⟩ ij old
  · intro x i j ij jlt old
    exact paired_falling_le (Paired212.arena g) t ht hp rank height C slotBound before x
      ⟨i,ij.trans_lt jlt⟩ ⟨j,jlt⟩ ij old

end Lean2144209.Concrete212

-- Source module: Concrete144StageCases
namespace Lean2144209.Concrete212

open Graph212 Numeric212 Paired212

theorem paired89firstSlot (v : Rows 89 15) :
    ((arena signed89).slots v).card = 1394 := arena_slots_card signed89 v

theorem paired89secondSlot (v : Rows 89 29) :
    ((arena signed89).slots v).card = 2654 := arena_slots_card signed89 v

theorem paired181thirdSlot (v : Rows 181 14) :
    ((arena signed181).slots v).card = 2638 := arena_slots_card signed181 v

theorem paired181fourthSlot (v : Rows 181 15) :
    ((arena signed181).slots v).card = 2820 := arena_slots_card signed181 v

/- Apply the independently verified upward transfers at the paired stages. -/
theorem achieveOfPairedRise
    (up1 : PairedRise212 (d:=15) signed89 1)
    (up2 : PairedRise212 (d:=29) signed89 2)
    (up3 : PairedRise212 (d:=14) signed181 3)
    (up4 : PairedRise212 (d:=15) signed181 4) :
    SensitivityCampaign.AchievesExponent (2.144208 : ℝ) := by
  apply assembleStages212 unaryConcreteWarm
  intro t ht
  fin_cases t
  · exact (ht rfl).elim
  · exact pairedStageWithRise signed89 (t:=1) (by decide) (by decide)
      (fun v => (paired89firstSlot v).le) up1
  · exact pairedStageWithRise signed89 (t:=2) (by decide) (by decide)
      (fun v => (paired89secondSlot v).le) up2
  · exact pairedStageWithRise signed181 (t:=3) (by decide) (by decide)
      (fun v => (paired181thirdSlot v).le) up3
  · exact pairedStageWithRise signed181 (t:=4) (by decide) (by decide)
      (fun v => (paired181fourthSlot v).le) up4

end Lean2144209.Concrete212

-- Source module: TransferGeometry
namespace Lean2144209.Transfer

open scoped BigOperators Classical

noncomputable abbrev hotRows {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) :
    Finset (Fin N) := Finset.univ.filter (isHigh A c x)

noncomputable abbrev guardRows {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) :
    Finset (Fin N) := Finset.univ.filter (isGuard A c x)

structure Tournament {N : Nat} (A : Arena N) : Prop where
  asymmetric : ∀ v w, w ∈ A.arrows v → v ∉ A.arrows w
  complete : ∀ v w, v ≠ w → w ∈ A.arrows v ∨ v ∈ A.arrows w

theorem guards_subset_hot {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    (rc : Regular c) : guardRows A c x ⊆ hotRows A c x :=
  fun _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_high rc (Finset.mem_filter.mp hv).2⟩

theorem high_degrees_sum {N : Nat} {A : Arena N} (t : Tournament A) (H : Finset (Fin N)) :
    ∑ v ∈ H, (A.arrows v ∩ H).card = Numeric.tri H.card := by
  let R := fun (v w : Fin N) => w ∈ A.arrows v
  have e : ∀ v, H.filter (R v) = A.arrows v ∩ H := by
    intro v
    ext w
    simp [R,and_comm]
  calc
    _ = ∑ v ∈ H, (H.filter (R v)).card :=
      Finset.sum_congr rfl fun v _ => congrArg Finset.card (e v).symm
    _ = (internalArcs R H).card := sum_outdegree R H
    _ = _ := by
      rw [card_arcs R H (fun {_ _} h => t.asymmetric _ _ h) (fun {_ _} h => t.complete _ _ h)]
      exact Nat.choose_two_right H.card

theorem length_bound {n cap : Nat} (h : Numeric.tri n ≤ n*cap) : n ≤ 2*cap+1 := by
  by_contra! neg
  have a : 2*cap + 1 ≤ n-1 := by omega
  have mul := Nat.mul_le_mul_left n a
  have eq : n*(2*cap+1) = 2*(n*cap)+n := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
  rw [eq] at mul
  unfold Numeric.tri at h
  omega

theorem all_lengths {N : Nat} {A : Arena N} (t : Tournament A) (S : Finset (Fin N))
    (L : Nat) (hs : ∀ v ∈ S, ((A.arrows v) ∩ S).card ≤ L) :
    S.card ≤ 2*L + 1 := by
  apply length_bound
  rw [← high_degrees_sum t S]
  calc
    _ ≤ ∑ _v ∈ S, L := Finset.sum_le_sum hs
    _ = S.card*L := by simp

theorem guard_count_bound {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    {v : Fin N} (h : isGuard A c x v) : failCount A c x v ≤ c.quota+1 := by
  have l := h.1
  have u := h.2.1
  omega

theorem hot_non_guard_bound {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    {v : Fin N} (h : isHigh A c x v) (ng : ¬isGuard A c x v) : failCount A c x v ≤ c.quota :=
  (h.2.resolve_right ng).1

theorem incoming_card_limit {N : Nat} {A : Arena N} (t : Tournament A)
    {G H : Finset (Fin N)} (incl : G ⊆ H) {v : Fin N} (hv : v ∈ H) :
    let o := ((A.arrows v) ∩ H).card
    let incoming := (G.filter fun w => v ∈ A.arrows w).card
    incoming ≤ G.card - (if v ∈ G then 1 else 0) ∧ incoming ≤ H.card-1-o := by
  dsimp only
  let I := G.filter fun w => v ∈ A.arrows w
  let O := A.arrows v ∩ H
  have noSelf : ∀ w ∈ I, w ≠ v := by
    intro w hw eq; subst w
    exact A.loopless _ (Finset.mem_filter.mp hw).2
  have ig : I ⊆ G.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨noSelf w hw,(Finset.mem_filter.mp hw).1⟩
  have oh : O ⊆ H.erase v := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨wo,wh⟩
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact A.loopless _ wo,wh⟩
  have io : I ⊆ (H.erase v) \ O := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨wg,wa⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨noSelf w hw,incl wg⟩,
      fun h => t.asymmetric _ _ wa (Finset.mem_inter.mp h).1⟩
  constructor
  · have b := Finset.card_le_card ig
    by_cases hg : v ∈ G
    · simpa [hg, Finset.card_erase_of_mem hg] using b
    · simpa [hg] using b
  · have b := Finset.card_le_card io
    rw [Finset.card_sdiff_of_subset oh,Finset.card_erase_of_mem hv] at b
    exact b

/- The actual incoming rows may charge fewer sockets when multiple
guard sources select the same socket; the numeric certificate only needs this cap. -/
theorem hit_limit {N : Nat} {A : Arena N} (t : Tournament A) {G H : Finset (Fin N)}
    (incl : G ⊆ H) {v : Fin N} (hv : v ∈ H) (x : Fin N → Bool → Nat) :
    let active := (G.filter (fun w => v ∈ A.arrows w)).image (fun w => chosen (A.selector w v) (x v))
    active.card ≤ min 2 (min (G.card - (if v ∈ G then 1 else 0))
      (H.card-1-(A.arrows v ∩ H).card)) := by
  have size := charged_sockets_le A x G v
  obtain ⟨a,b⟩ := incoming_card_limit t incl hv
  obtain ⟨two,inc⟩ := le_min_iff.mp size
  exact le_min two (le_min (inc.trans a) (inc.trans b))

end Lean2144209.Transfer

-- Source module: Paired144Packing
namespace Lean2144209.Paired212
open Graph212 Transfer
open scoped Classical BigOperators

/- Two rows conflict if an outgoing guard of the first fails at the second. -/
def Conflict {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (g : Nat)
    (v w : Fin N) : Prop := ∃ b, (w,b) ∈ A.slots v ∧ g ≤ x w b

instance {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (g : Nat) :
    DecidableRel (Conflict A x g) := by unfold Conflict; infer_instance

theorem conflict_irrefl {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (g : Nat)
    (v : Fin N) : ¬ Conflict A x g v v := by
  rintro ⟨b, h, _⟩
  exact A.loopless v b h

theorem conflict_arrows {N : Nat} {A : Arena N} {x : Fin N → Bool → Nat} {g : Nat}
    {v w : Fin N} (h : Conflict A x g v w) : w ∈ arrows A v := by
  obtain ⟨b,hb,_⟩ := h
  exact mem_arrows.mpr ⟨b,hb⟩

def active {N : Nat} (x : Fin N → Bool → Nat) (g : Nat) (v : Fin N) : Prop :=
  ∃ b, g ≤ x v b

def full {N : Nat} (x : Fin N → Bool → Nat) (g : Nat) (v : Fin N) : Prop :=
  ∀ b, g ≤ x v b

theorem conflict_of_full {N : Nat} {A : Arena N} {x : Fin N → Bool → Nat} {g : Nat}
    {v w : Fin N} (ha : w ∈ arrows A v) (hh : full x g w) : Conflict A x g v w := by
  obtain ⟨b,hb⟩ := mem_arrows.mp ha
  exact ⟨b,hb,hh b⟩

theorem conflict_image {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (c : RowSpec) (v : Fin N) :
    (failedSlots A x c v).image Prod.fst = Finset.univ.filter (Conflict A x c.guard v) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Conflict]
  constructor
  · rintro ⟨⟨u,b⟩,h,rfl⟩
    exact ⟨b,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨b,mem,act⟩
    exact ⟨(w,b),Finset.mem_filter.mpr ⟨mem,act⟩,rfl⟩

theorem conflict_out_le {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (c : RowSpec)
    (S : Finset (Fin N)) (v : Fin N) : (S.filter (Conflict A x c.guard v)).card ≤ failCount A c x v := by
  have subs := Finset.filter_subset_filter (Conflict A x c.guard v) (Finset.subset_univ S)
  apply (Finset.card_le_card subs).trans
  rw [← conflict_image]
  exact Finset.card_image_le

theorem conflict_zero {N : Nat} {A : Arena N} {x : Fin N → Bool → Nat} {c : RowSpec}
    {v : Fin N} (h : failCount A c x v = 0) (w : Fin N) : ¬ Conflict A x c.guard v w := by
  intro hc
  have hf := conflict_out_le A x c {w} v
  simp [hc, h] at hf

def quiet {N : Nat} (x : Fin N → Bool → Nat) (g : Nat) (v : Fin N) : Bool :=
  if g ≤ x v false then true else false

theorem quiet_eq {N : Nat} {x : Fin N → Bool → Nat} {g : Nat} {v : Fin N} (ha : active x g v)
    {b : Bool} (h : x v b < g) : quiet x g v = b := by
  obtain ⟨b', hb⟩ := ha
  cases b' <;> cases b <;> simp_all [quiet] <;> omega

section Geometry

variable {G d : Nat} [NeZero G] {g : Signed G} {x : Rows G d → Bool → Nat} {a : Nat}

theorem same_group_conflict {v w : Rows G d} (eq : rowGroup v = rowGroup w) (ne : v ≠ w)
    (hv : active x a v) (hw : active x a w) :
    Conflict (arena g) x a v w ∨ Conflict (arena g) x a w v := by
  have hf : fiber v ≠ fiber w := fun he => ne (rowEquiv.symm.injective (Prod.ext eq he))
  rcases halfArc_total (d:=d) hf with h | h
  · obtain ⟨b,bh⟩ := hw
    exact Or.inl ⟨b,mem_slots.mpr (Or.inr ⟨eq.symm,h⟩),bh⟩
  · obtain ⟨b,bh⟩ := hv
    exact Or.inr ⟨b,mem_slots.mpr (Or.inr ⟨eq,h⟩),bh⟩

def signedRow (x : Rows G d → Bool → Nat) (a : Nat) (v : Rows G d) : ZMod G × Bool :=
  (rowGroup v, quiet x a v)

theorem group_inj {I : Finset (Rows G d)} (act : ∀ v ∈ I, active x a v)
    (ind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ¬ Conflict (arena g) x a v w) :
    Set.InjOn rowGroup (I : Set (Rows G d)) := by
  intro v hv w hw he
  by_contra ne
  rcases same_group_conflict (g:=g) he ne (act v hv) (act w hw) with h|h
  · exact ind v hv w hw ne h
  · exact ind w hw v hv (Ne.symm ne) h

theorem coherent_rows {I : Finset (Rows G d)} (act : ∀ v ∈ I, active x a v)
    (ind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ¬ Conflict (arena g) x a v w) :
    (I.image (signedRow x a)).card = I.card ∧ g.coherent (I.image (signedRow x a)) := by
  refine ⟨Finset.card_image_of_injOn (fun v hv w hw e =>
    group_inj (g:=g) act ind hv hw (show rowGroup v = rowGroup w from congrArg (fun s : ZMod G × Bool => s.1) e)),?_⟩
  intro p hp q hq ne
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  have hne : v ≠ w := fun e => ne (congrArg (signedRow x a) e)
  have hgrp : rowGroup v ≠ rowGroup w := fun he => hne (group_inj (g:=g) act ind hv hw he)
  have hy {v w : Rows G d} (hw : active x a w) (hn : ¬ Conflict (arena g) x a v w)
      (edge : rowGroup w ∈ g.arrows (rowGroup v)) :
      g.label (rowGroup w - rowGroup v) = some (quiet x a w) := by
    cases he : g.label (rowGroup w - rowGroup v) with
    | none => simp [he] at edge
    | some b =>
      have hlt : x w b < a := by
        by_contra! hhigh
        exact hn ⟨b,mem_slots.mpr (Or.inl he),hhigh⟩
      have hq := quiet_eq hw hlt
      rw [hq]
  rcases g.arrows_total hgrp with h|h
  · exact Or.inl (hy (act _ hw) (ind _ hv _ hw hne) h)
  · exact Or.inr (hy (act _ hv) (ind _ hw _ hv hne.symm) h)

theorem sourced_rows {I M : Finset (Rows G d)} (act : ∀ v ∈ I, active x a v)
    (src : ∀ v ∈ M, full x a v)
    (diff : Disjoint M I)
    (sep : ∀ v ∈ M, ∀ w ∈ I, ¬ Conflict (arena g) x a v w ∧ ¬ Conflict (arena g) x a w v) :
    g.sourced (M.image rowGroup) (I.image (signedRow x a)) := by
  intro p hp q hq
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  have hne : v ≠ w := by rintro rfl; exact Finset.disjoint_left.mp diff hv hw
  have hw' := act w hw
  have hn := sep v hv w hw
  have hm := src v hv
  have actv : active x a v := ⟨false, hm false⟩
  have hgrp : rowGroup v ≠ rowGroup w := by
    intro he
    exact (same_group_conflict (g:=g) he hne actv hw').elim hn.1 hn.2
  have hdir : rowGroup w ∈ g.arrows (rowGroup v) := (g.arrows_total hgrp).resolve_right (fun har =>
    hn.2 (conflict_of_full (mem_arena_arrows.mpr (Or.inl har)) hm))
  change g.label (rowGroup w - rowGroup v) = some (quiet x a w)
  cases he : g.label (rowGroup w - rowGroup v) with
  | none => simp [he] at hdir
  | some b =>
    have hlt : x w b < a := by
      by_contra! hhigh
      exact hn.1 ⟨b,mem_slots.mpr (Or.inl he),hhigh⟩
    have hq := quiet_eq hw' hlt
    rw [hq]

/- Ordinary cap from the signed group graph. -/
theorem pack_bound (K t : Nat) (hK : ∀ S, g.coherent S → S.card ≤ K)
    {S : Finset (Rows G d)} (act : ∀ v ∈ S, active x a v)
    (out : ∀ v ∈ S, (S.filter (Conflict (arena g) x a v)).card ≤ t) :
    S.card ≤ K * (2*t+1) := by
  apply directed_packing (Conflict (arena g) x a) K t S out
  intro I hs hi
  obtain ⟨eq,hcoh⟩ := coherent_rows (g:=g) (fun v hv => act v (hs hv)) hi
  exact eq ▸ hK _ hcoh

/- Grade zero rows receive no test from a compatible marker into their active socket.
Deleting failing heads makes every retained group compatible with all selected markers. -/
theorem marked_zero_bound {M L : Finset (Rows G d)}
    (J : Nat) (hJ : ∀ S, g.coherent S → g.sourced (M.image rowGroup) S → S.card ≤ J) {c : RowSpec} (act : ∀ v ∈ L, active x c.guard v)
    (src : ∀ v ∈ M, full x c.guard v) (dis : Disjoint M L)
    (hz : ∀ v ∈ L, failCount (arena g) c x v = 0) (price : Rows G d → Nat)
    (hp : ∀ v ∈ M, (L.filter (Conflict (arena g) x c.guard v)).card ≤ price v) :
    L.card ≤ J + ∑ v ∈ M, price v := by
  let B := M.biUnion fun v => L.filter (Conflict (arena g) x c.guard v)
  let I := L \ B
  have inc : I ⊆ L := Finset.sdiff_subset
  have sa : ∀ v ∈ I, active x c.guard v := fun v hv => act v (inc hv)
  have ind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ¬ Conflict (arena g) x c.guard v w :=
    fun v hv w _ _ => conflict_zero (hz v (inc hv)) w
  have sep : ∀ v ∈ M, ∀ w ∈ I, ¬ Conflict (arena g) x c.guard v w ∧ ¬ Conflict (arena g) x c.guard w v := by
    intro v hv w hw
    refine ⟨fun hc => (Finset.mem_sdiff.mp hw).2 ?_, conflict_zero (hz w (inc hw)) v⟩
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨inc hw,hc⟩⟩
  obtain ⟨he,hc⟩ := coherent_rows (g:=g) sa ind
  have hI := he ▸ hJ _ hc (sourced_rows sa src (dis.mono_right inc) sep)
  have hb := Finset.card_biUnion_le.trans (Finset.sum_le_sum hp)
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add hI hb)

end Geometry

end Lean2144209.Paired212

-- Source module: Paired144Charges
namespace Lean2144209.Paired212
open Graph212 Transfer Numeric
open scoped Classical BigOperators

section

variable {G d : Nat} [NeZero G] (g : Signed G)
  (x : Rows G d → Bool → Nat) (c : RowSpec)

/- All tested high-row slots at small quota, one representative per edge otherwise. -/
noncomputable def paidSlots (all : Bool) (v : Rows G d) : Finset (Rows G d × Bool) :=
  ((arena g).slots v).filter fun p =>
    p.1 ∈ highCandidates (arena g) x c ∧ (all = true ∨ rowGroup p.1 ≠ rowGroup v ∨ p.2 = false)

theorem paid_high {all : Bool} {v : Rows G d} {p : Rows G d × Bool}
    (hp : p ∈ paidSlots g x c all v) : p.1 ∈ highCandidates (arena g) x c :=
  (Finset.mem_filter.mp hp).2.1

theorem paid_failed {all : Bool} (v : Rows G d) :
    paidSlots g x c all v ⊆ failedSlots (arena g) x c v := by
  intro p hp
  have h := (Finset.mem_filter.mp (paid_high g x c hp)).2.1
  have hh := le_min_iff.mp h
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,?_⟩
  rcases p with ⟨w,b⟩
  cases b
  · exact hh.1
  · exact hh.2

@[simp] theorem paid_image (all : Bool) (v : Rows G d) :
    (paidSlots g x c all v).image Prod.fst = arrows (arena g) v ∩ highCandidates (arena g) x c := by
  ext w
  rw [Finset.mem_inter, mem_arrows]
  constructor
  · intro h
    obtain ⟨⟨u,b⟩,hu,rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨b,(Finset.mem_filter.mp hu).1⟩,paid_high g x c hu⟩
  · rintro ⟨⟨b,hb⟩,hw⟩
    rcases mem_slots.mp hb with hg|⟨he,hf⟩
    · refine Finset.mem_image.mpr ⟨(w,b),Finset.mem_filter.mpr ⟨hb,hw,Or.inr (Or.inl ?_)⟩,rfl⟩
      intro eq
      simp [eq,g.label_zero] at hg
    · exact Finset.mem_image.mpr ⟨(w,false),Finset.mem_filter.mpr
        ⟨mem_slots.mpr (Or.inr ⟨he,hf⟩),hw,Or.inr (Or.inr rfl)⟩,rfl⟩

theorem paid_unique {v : Rows G d} :
    Set.InjOn Prod.fst (paidSlots g x c false v : Set (Rows G d × Bool)) := by
  rintro ⟨w,b⟩ hp ⟨u,e⟩ hq he
  change w = u at he
  subst u
  have h₁ := Finset.mem_filter.mp hp
  have h₂ := Finset.mem_filter.mp hq
  by_cases hg : rowGroup w = rowGroup v
  · have hb : b = false := by simpa [hg] using h₁.2.2
    have he : e = false := by simpa [hg] using h₂.2.2
    exact Prod.ext rfl (hb.trans he.symm)
  · obtain hs | hh := mem_slots.mp h₁.1
    · obtain ht | hh := mem_slots.mp h₂.1
      · exact Prod.ext rfl (Option.some.inj (hs.symm.trans ht))
      · exact (hg hh.1).elim
    · exact (hg hh.1).elim

theorem paid_card_rep (v : Rows G d) :
    (paidSlots g x c false v).card = (arrows (arena g) v ∩ highCandidates (arena g) x c).card := by
  rw [← Finset.card_image_of_injOn (paid_unique g x c), paid_image]

theorem paid_card_le_fail (all : Bool) (v : Rows G d) :
    (paidSlots g x c all v).card ≤ failCount (arena g) c x v :=
  Finset.card_le_card (paid_failed g x c v)

theorem residual_count (all : Bool) (v : Rows G d) :
    (residual (arena g) x (paidSlots g x c all) c v).card =
      failCount (arena g) c x v - (paidSlots g x c all v).card :=
  Finset.card_sdiff_of_subset (paid_failed g x c v)

theorem paid_hit_card (v : Rows G d) :
    (hitSockets (arena g) x (paidSlots g x c false) c v).card ≤
      min 2 ((guardCandidates (arena g) x c).filter (fun w => v ∈ arrows (arena g) w)).card := by
  apply le_min
  · exact Finset.card_le_univ _ |>.trans_eq (by simp)
  · let S := (hitSockets (arena g) x (paidSlots g x c false) c v)
    have hS : ∀ b ∈ S, ∃ u ∈ guardCandidates (arena g) x c, (v,b) ∈ paidSlots g x c false u := by
      intro b hb
      exact (Finset.mem_filter.mp hb).2
    let f (b : Bool) : Rows G d := if hb : b ∈ S then (hS b hb).choose else v
    have hf (b : Bool) (hb : b ∈ S) : f b ∈ guardCandidates (arena g) x c ∧ (v,b) ∈ paidSlots g x c false (f b) := by
      rw [show f b = (hS b hb).choose from dif_pos hb]
      exact (hS b hb).choose_spec
    apply Finset.card_le_card_of_injOn f
    · intro b hb
      have h := hf b hb
      exact Finset.mem_filter.mpr ⟨h.1,mem_arrows.mpr ⟨b,(Finset.mem_filter.mp h.2).1⟩⟩
    · intro b hb e he eq
      have h₁ := (hf b hb).2
      have h₂ := (hf e he).2
      rw [←eq] at h₂
      exact congrArg Prod.snd (paid_unique g x c h₁ h₂ rfl)

noncomputable def lowPrefix (t : Nat) : Finset (Rows G d) :=
  (lowCandidates (arena g) x c).filter fun v => failCount (arena g) c x v ≤ t

theorem low_at_least_target {v : Rows G d} {b : Bool}
    (hL : v ∈ lowCandidates (arena g) x c) (hb : c.guard ≤ x v b) :
    c.lower (failCount (arena g) c x v) ≤ x v b := by
  have ho := (Finset.mem_filter.mp hL).2
  have maxv := ho.1.2.2
  have hn : ¬ c.guard ≤ min (x v false) (x v true) := fun h => ho.2 ⟨h,Or.inl ho.1⟩
  cases b <;> rw [le_min_iff] at hn <;> omega

theorem prefix_active (reg : Regular c) {t : Nat} {v : Rows G d} (hv : v ∈ lowPrefix g x c t) :
    active x c.guard v := by
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
  have bound := (reg.above_guard _ h.1).trans h.2.2
  rcases le_max_iff.mp bound with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem high_full {v : Rows G d} (hv : v ∈ highCandidates (arena g) x c) :
    full x c.guard v := by
  have hp := le_min_iff.mp ((Finset.mem_filter.mp hv).2.1)
  intro b; cases b <;> first | exact hp.1 | exact hp.2

/- The residual failure slots whose heads are low candidates of grade zero. -/
noncomputable def convertedSlots (all : Bool) (v : Rows G d) : Finset (Rows G d × Bool) :=
  (residual (arena g) x (paidSlots g x c all) c v).filter fun p => p.1 ∈ lowPrefix g x c 0

theorem converted_conflict_le (all : Bool) (v : Rows G d) :
    ((lowPrefix g x c 0).filter (Conflict (arena g) x c.guard v)).card ≤
      (convertedSlots g x c all v).card := by
  have hs : (lowPrefix g x c 0).filter (Conflict (arena g) x c.guard v) ⊆
      (convertedSlots g x c all v).image Prod.fst := by
    intro w hw
    obtain ⟨hL,b,hb,act⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨(w,b),Finset.mem_filter.mpr ⟨?_,hL⟩,rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb,act⟩,?_⟩
    intro hp
    have hlow := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.2
    exact hlow (Finset.mem_filter.mp (paid_high g x c hp)).2
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem converted_floor (all : Bool) (v : Rows G d) {p : Rows G d × Bool}
    (h : p ∈ convertedSlots g x c all v) : c.lower 0 ≤ x p.1 p.2 := by
  obtain ⟨hp,hL⟩ := Finset.mem_filter.mp h
  have hh := Finset.mem_filter.mp hL
  have hd : failCount (arena g) c x p.1 = 0 := by omega
  rw [←hd]
  exact low_at_least_target g x c hh.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2

end

end Lean2144209.Paired212

-- Source module: Paired144UniformGeometry
namespace Lean2144209.Paired212

open Graph212 Transfer
open scoped Classical BigOperators

variable {G d : Nat} [NeZero G]

/- The uniform entry requires both sockets at the same fixed target. -/
def UniformEntry (c : RowSpec) (r : Nat) : Prop :=
  ∀ e ≤ c.quota, c.lower e = r ∧ c.upper e = r

theorem uniformEntry_target {c : RowSpec} {r e u v : Nat}
    (hc : UniformEntry c r) :
    target c.quota c.lower c.upper e u v ↔ e ≤ c.quota ∧ r ≤ u ∧ r ≤ v := by
  by_cases he : e ≤ c.quota
  · simp only [target, meets_iff_min_max, Nat.le_min, hc e he |>.1, hc e he |>.2,
      he, true_and]
    omega
  · simp [target, he]

theorem uniformEntry_wins {N : Nat} {A : Arena N} {c : RowSpec} {r : Nat}
    (hc : UniformEntry c r) (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A c x v ↔ failCount A c x v ≤ c.quota ∧ full x r v := by
  rw [wins_iff_target, uniformEntry_target hc]
  simp only [full, Bool.forall_bool, and_comm]

theorem uniformGuardFacts {N : Nat} {A : Arena N} {c : RowSpec} {r : Nat}
    (hc : UniformEntry c r) (x : Fin N → Bool → Nat) (v : Fin N)
    (old : ¬ rowWins A c x v) (hv : v ∈ guardCandidates A x c) :
    failCount A c x v = c.quota+1 ∧ full x r v := by
  have hh := (Finset.mem_filter.mp hv).2
  obtain ⟨hp,h⟩ := hh
  obtain ⟨grade,fl,tr⟩ := (uniformEntry_target hc).mp h
  have hfull : full x r v := fun b => by cases b <;> assumption
  have hz : ¬ failCount A c x v ≤ c.quota := fun h => old ((uniformEntry_wins hc x v).mpr ⟨h,hfull⟩)
  exact ⟨by omega,hfull⟩

theorem uniformOwnFacts {N : Nat} {A : Arena N} {c : RowSpec} {r : Nat}
    (hc : UniformEntry c r) (x : Fin N → Bool → Nat) (v : Fin N)
    (hv : isOwn A c x v) :
    ∃ b, x v b < r ∧ r ≤ x v (!b) := by
  have hmax := hv.2.2
  rw [(hc _ hv.1).1] at hmax
  have hn : ¬ full x r v := fun h => hv.2.1 ((uniformEntry_wins hc x v).mpr ⟨hv.1,h⟩)
  have hm : ¬ (r ≤ x v false ∧ r ≤ x v true) := fun h => hn (fun b => by cases b <;> tauto)
  by_cases h : x v false < r
  · exact ⟨false,h,by simp only [Bool.not_false]; omega⟩
  · exact ⟨true,by omega,by simp only [Bool.not_true]; omega⟩

variable (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)

noncomputable def uniformHighOwn : Finset (Rows G d) :=
  highCandidates (arena g) x c \ guardCandidates (arena g) x c

noncomputable def uniformPaid (v : Rows G d) : Finset (Rows G d × Bool) :=
  (paidSlots g x c false v).filter fun w => w.1 ∈ guardCandidates (arena g) x c

theorem uniformPaid_image (reg : Regular c) (v : Rows G d) :
    (uniformPaid g x c v).image Prod.fst = arrows (arena g) v ∩ guardCandidates (arena g) x c := by
  ext w
  rw [Finset.mem_inter]
  constructor
  · intro hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    refine ⟨?_,h2⟩
    have ha : p.1 ∈ (paidSlots g x c false v).image Prod.fst := Finset.mem_image.mpr ⟨p,h1,rfl⟩
    rw [paid_image] at ha
    exact (Finset.mem_inter.mp ha).1
  · intro hw
    have hg : isGuard (arena g) c x w := (Finset.mem_filter.mp hw.2).2
    have hh : w ∈ highCandidates (arena g) x c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_high reg hg⟩
    have h' : w ∈ (paidSlots g x c false v).image Prod.fst := by
      rw [paid_image]
      exact Finset.mem_inter.mpr ⟨hw.1,hh⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h'
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hw.2⟩,rfl⟩


theorem uniformPaid_card (reg : Regular c) (v : Rows G d) :
    (uniformPaid g x c v).card = (arrows (arena g) v ∩ guardCandidates (arena g) x c).card := by
  have inj : Set.InjOn Prod.fst (uniformPaid g x c v : Set _) :=
    (paid_unique g x c).mono (Finset.filter_subset _ _)
  rw [← Finset.card_image_of_injOn inj, uniformPaid_image g x c reg]

theorem uniformPaid_failed (v : Rows G d) :
    uniformPaid g x c v ⊆ failedSlots (arena g) x c v :=
  (Finset.filter_subset _ _).trans (paid_failed g x c v)

theorem uniformPaid_head (v : Rows G d) :
    ∀ p ∈ uniformPaid g x c v, p.1 ∈ highCandidates (arena g) x c :=
  fun _ hp => paid_high g x c (Finset.mem_filter.mp hp).1

theorem directed_sum (S : Finset (Rows G d)) :
    (∑ v ∈ S, (arrows (arena g) v ∩ S).card) = S.card.choose 2 := by
  have e (v : Rows G d) :
      arrows (arena g) v ∩ S = S.filter (fun w => w ∈ arrows (arena g) v) := by
    classical
    ext w
    simp [and_comm]
  simp only [e]
  rw [sum_outdegree]
  exact card_arcs _ S (fun _ _ => arena_arrows_asymm) (fun _ _ => arena_arrows_total)

theorem uniform_candidates {r : Nat} (hc : UniformEntry c r) (reg : Regular c)
    (old : ∀ v, ¬ rowWins (arena g) c x v) :
    let M := guardCandidates (arena g) x c
    let U := uniformHighOwn g x c
    let L := lowCandidates (arena g) x c
    let O := Finset.univ.filter (isOwn (arena g) c x)
    Disjoint M U ∧ highCandidates (arena g) x c = M ∪ U ∧
      Disjoint L U ∧ O = L ∪ U ∧
      (∀ v ∈ U, isOwn (arena g) c x v) := by
  classical
  intro M U L O
  have hg (v : Rows G d) (hv : v ∈ M) : isHigh (arena g) c x v :=
    guard_high reg (Finset.mem_filter.mp hv).2
  have separate (v : Rows G d) :
      isGuard (arena g) c x v → isOwn (arena g) c x v → False := by
    intro Gv Ov
    have h := (uniformGuardFacts hc x v (old v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Gv⟩)).1
    have hh := Ov.1
    omega
  have only (v : Rows G d) (hv : v ∈ U) : isOwn (arena g) c x v := by
    obtain ⟨hv,hM⟩ := Finset.mem_sdiff.mp hv
    exact (Finset.mem_filter.mp hv).2.2.resolve_right
      (fun h => hM (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  refine ⟨Finset.disjoint_left.mpr (fun _ hv hu => (Finset.mem_sdiff.mp hu).2 hv),?_,?_,?_,only⟩
  · ext v
    constructor
    · intro h
      by_cases hv : v ∈ M
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hv⟩)
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg v h⟩
      · exact (Finset.mem_sdiff.mp h).1
  · exact Finset.disjoint_left.mpr (fun _ hl hu =>
      (Finset.mem_filter.mp hl).2.2 ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2))
  · ext v
    constructor
    · intro ho
      have own := (Finset.mem_filter.mp ho).2
      by_cases hh : isHigh (arena g) c x v
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hh⟩,?_⟩)
        exact fun h => separate v (Finset.mem_filter.mp h).2 own
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,own,hh⟩)
    · intro h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_filter.mp h).2.1
      · exact only v h

theorem uniform_counts {r : Nat} (hc : UniformEntry c r) (reg : Regular c)
    (old : ∀ v, ¬ rowWins (arena g) c x v) :
    let M := guardCandidates (arena g) x c
    let U := uniformHighOwn g x c
    M.card ≤ 2*c.quota+3 ∧ U.card ≤ 2*c.quota+1 ∧
      (M.card+U.card).choose 2 ≤ (c.quota+1)*M.card+c.quota*U.card := by
  classical
  intro M U
  let H := highCandidates (arena g) x c
  obtain ⟨dis,part,_,_,own⟩ := uniform_candidates g x c hc reg old
  change Disjoint M U at dis
  change H = M ∪ U at part
  have subM : M ⊆ H := part ▸ Finset.subset_union_left
  have subU : U ⊆ H := part ▸ Finset.subset_union_right
  have cap {S : Finset (Rows G d)} (sub : S ⊆ H) (v : Rows G d) :
      (arrows (arena g) v ∩ S).card ≤ failCount (arena g) c x v := by
    apply (Finset.card_le_card (t := (paidSlots g x c false v).image Prod.fst) ?_).trans
      (Finset.card_image_le.trans (paid_card_le_fail g x c false v))
    rw [paid_image]
    exact Finset.inter_subset_inter Finset.Subset.rfl sub
  have hdM (v : Rows G d) (hv : v ∈ M) : failCount (arena g) c x v ≤ c.quota+1 := by
    have hh := (Finset.mem_filter.mp hv).2
    have one := hh.1
    have limit := hh.2.1
    omega
  have hdU (v : Rows G d) (hv : v ∈ U) : failCount (arena g) c x v ≤ c.quota := (own v hv).1
  have sumCap {S T : Finset (Rows G d)} (sub : T ⊆ H) (k : Nat)
      (f : ∀ v ∈ S, failCount (arena g) c x v ≤ k) :
      (∑ v ∈ S, (arrows (arena g) v ∩ T).card) ≤ S.card*k := by
    exact (Finset.sum_le_sum (fun v hv => (cap sub v).trans (f v hv))).trans_eq (by simp)
  have limM := sumCap subM _ hdM
  have limU := sumCap subU _ hdU
  rw [directed_sum g] at limM limU
  have mmax := Transfer.length_bound (n := M.card) (cap := c.quota+1)
    (by simpa [Nat.choose_two_right, Numeric.tri] using limM)
  have umax := Transfer.length_bound (n := U.card) (cap := c.quota)
    (by simpa [Nat.choose_two_right, Numeric.tri] using limU)
  refine ⟨by omega,umax,?_⟩
  rw [← Finset.card_union_of_disjoint dis, ← part, ← directed_sum g]
  rw [show (∑ v ∈ H, (arrows (arena g) v ∩ H).card) =
      ∑ v ∈ M ∪ U, (arrows (arena g) v ∩ H).card by
    exact Finset.sum_congr part (fun _ _ => rfl), Finset.sum_union dis]
  simpa [Nat.mul_comm] using Nat.add_le_add (sumCap (fun _ h => h) _ hdM)
    (sumCap (fun _ h => h) _ hdU)

theorem uniform_residual_count {r : Nat} (hc : UniformEntry c r) (reg : Regular c)
    (old : ∀ v, ¬ rowWins (arena g) c x v) :
    let M := guardCandidates (arena g) x c
    ∑ v ∈ M, (residual (arena g) x (uniformPaid g x c) c v).card =
      (c.quota+1)*M.card - M.card.choose 2 := by
  classical
  intro M
  have split (v : Rows G d) (hv : v ∈ M) :
      (residual (arena g) x (uniformPaid g x c) c v).card +
        (uniformPaid g x c v).card = c.quota+1 := by
    rw [residual,Finset.card_sdiff_add_card_eq_card (uniformPaid_failed g x c v)]
    exact (uniformGuardFacts hc x v (old v) hv).1
  have h := Finset.sum_congr rfl split
  rw [Finset.sum_add_distrib] at h
  have cM : ∑ v ∈ M, (uniformPaid g x c v).card = M.card.choose 2 := by
    simp only [uniformPaid_card g x c reg]
    exact directed_sum g M
  simpa only [cM,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm M.card] using (Nat.eq_sub_of_add_eq h)

theorem uniform_hit_count :
    let M := guardCandidates (arena g) x c
    (∑ v ∈ M, (hitSockets (arena g) x (uniformPaid g x c) c v).card) ≤
      min (M.card.choose 2) (2*M.card) := by
  classical
  intro M
  have h (v : Rows G d) :
      (hitSockets (arena g) x (uniformPaid g x c) c v).card ≤
        min 2 (M.filter (fun w => v ∈ arrows (arena g) w)).card := by
    apply le_trans _ (paid_hit_card g x c v)
    apply Finset.card_le_card
    intro b hb
    obtain ⟨_,u,hu,hs⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,(Finset.mem_filter.mp hs).1⟩
  apply le_min
  · calc
      _ ≤ ∑ v ∈ M, (M.filter (fun w => v ∈ arrows (arena g) w)).card :=
        Finset.sum_le_sum (fun v _ => (h v).trans (min_le_right _ _))
      _ = ∑ w ∈ M, (arrows (arena g) w ∩ M).card := by
        have he (w : Rows G d) :
            arrows (arena g) w ∩ M = M.filter (fun v => v ∈ arrows (arena g) w) := by
          ext v; simp [and_comm]
        simp only [he, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ = M.card.choose 2 := directed_sum g M
  · exact (Finset.sum_le_sum fun v (_ : v ∈ M) => (h v).trans (min_le_left _ _)).trans_eq
      (by simp [Nat.mul_comm])

theorem uniform_own_pack {r K : Nat} (hc : UniformEntry c r) (gr : c.guard ≤ r)
    (cap : ∀ S, g.coherent S → S.card ≤ K) :
    (Finset.univ.filter (isOwn (arena g) c x)).card ≤ K*(2*c.quota+1) := by
  classical
  apply pack_bound K c.quota cap
  · intro v hv
    obtain ⟨b,_,high⟩ := uniformOwnFacts hc x v (Finset.mem_filter.mp hv).2
    exact ⟨!b,gr.trans high⟩
  · intro v hv
    exact (conflict_out_le (arena g) x c _ v).trans (Finset.mem_filter.mp hv).2.1

end Lean2144209.Paired212

-- Source module: Paired144Uniform
namespace Lean2144209.Paired212

open Graph212 Transfer Numeric
open scoped Classical BigOperators

set_option maxHeartbeats 625000

variable {G d : Nat} [NeZero G]

theorem uniformGain {I : Type} [Fintype I] (g : Signed G) (K : Nat)
    (pack : ∀ S, g.coherent S → S.card ≤ K)
    (E : Fin 12 → Entry) (j : Fin 12)
    (uniform : UniformEntry (E j).toRowSpec ((E j).lo 0+1))
    (reg : Regular (E j).toRowSpec) (nested : LevelsNested (arena (d := d) g) (fun k => (E k).toRowSpec))
    (rank : (I → Bool) → Nat) (height : ∀ w, rank w ≤ 12)
    (up down : Nat → Nat → Nat) (C : Nat)
    (child : BoundsProfile 12 rank (fun i j => C*up i j) (fun i j => C*down i j))
    (x : ((Rows G d × Bool) × I) → Bool)
    (start : composed (arena g) (fun k => (E k).toRowSpec) rank x < j.val+1) :
    let c := E j
    let r := fun v b => rank (fun w => x ((v,b),w))
    let q := c.quota
    let m := (guardCandidates (arena g) r c.toRowSpec).card
    let u := (uniformHighOwn g r c.toRowSpec).card
    (rising (composed (arena g) (fun k => (E k).toRowSpec) rank) x j.val).card ≤
      C * (u * up (c.lo 0) (c.lo 0) + (K*(2*q+1)-u)*up c.guard (c.lo 0) +
        ((q+1)*m-m.choose 2)*tailFee down c.guard c.guard +
        min (m.choose 2) (2*m)*tailFee down c.guard (c.lo 0)) := by
  classical
  let c := E j
  let R := fun k => (E k).toRowSpec
  let A := arena (d:=d) g
  let input := fun v b w => x ((v,b),w)
  let r := fun v b => rank (input v b)
  let future := postAt rank input
  let paid := uniformPaid g r c.toRowSpec
  let M := guardCandidates A r c.toRowSpec
  let U := uniformHighOwn g r c.toRowSpec
  let L := lowCandidates A r c.toRowSpec
  let H := highCandidates A r c.toRowSpec
  let D := fun s : Rows G d × Bool => downLeaf r future c.toRowSpec c.toRowSpec s.1 s.2
  let O := fun v b => ownLeaf A r future c.toRowSpec v b
  let low := up c.guard (c.lo 0)
  let high := up (c.lo 0) (c.lo 0)
  let inside := tailFee down c.guard (c.lo 0)
  let outside := tailFee down c.guard c.guard
  have ord : OrderedEntries c.toRowSpec c.toRowSpec := ⟨le_rfl,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  have gr := reg.above_guard 0 (Nat.zero_le _)
  have old (v : Rows G d) : ¬ rowWins A c.toRowSpec r v := by
    intro h
    exact start.not_ge (le_gateRank_of_wins A R r j ⟨v,h⟩)
  have one (p : Rows G d) (b : Bool) (w : I) : SingleSocket r (future (p,b) w) p b := by
    intro u e h
    have ne : (u,e) ≠ (p,b) := fun eq => h.elim (fun hn => hn (congrArg Prod.fst eq))
      (fun hn => hn (congrArg Prod.snd eq))
    simp [future,postAt,ne,r]
  have hR : rising (composed A R rank) x j.val = parentRises A R future j := by
    ext z
    simp only [rising,parentRises,Finset.mem_filter,Finset.mem_univ,true_and]
    have he : @flip _ (Classical.decEq _) x {z} = flip x {z} :=
      congrArg (fun dec => @flip _ dec x {z}) (Subsingleton.elim _ _)
    rw [he,composed_flip]
  have gain := gain_card A R r future j j paid one reg reg ord nested start
    (uniformPaid_head g r c.toRowSpec)
  rw [hR]
  obtain ⟨_,partition,disjoint,ownSet,getOwn⟩ := uniform_candidates g r c.toRowSpec uniform reg old
  change H = M ∪ U at partition
  change Disjoint L U at disjoint
  have lowCard : L.card ≤ K*(2*c.quota+1)-U.card := by
    have h := uniform_own_pack g r c.toRowSpec uniform gr pack
    rw [ownSet,Finset.card_union_of_disjoint disjoint] at h
    change L.card+U.card ≤ K*(2*c.quota+1) at h
    omega
  have lowPrice : ∑ v ∈ L, (lowLeaf A r future c.toRowSpec v).card ≤
      (K*(2*c.quota+1)-U.card)*(C*low) := by
    refine (Finset.sum_le_sum (g := fun _ => C*low) (fun v hv => ?_)).trans ?_
    · have h := lowLeaf_price input up down C child height c v reg hv
      have dq : failCount A c.toRowSpec r v ≤ c.quota := (Finset.mem_filter.mp hv).2.1.1
      have he : c.lo (failCount A c.toRowSpec r v) = c.lo 0 :=
        Nat.succ.inj (uniform _ dq).1
      change (lowLeaf A r future c.toRowSpec v).card ≤ C*lowFee up c (failCount A c.toRowSpec r v) at h
      simpa only [lowFee,if_pos dq,he] using h
    · simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (C*low) lowCard
  have ownMem {v : Rows G d} {b : Bool} {z : I} (hz : z ∈ O v b) :
      r v b < c.lo 0+1 ∧ c.lo 0+1 ≤ r v (!b) ∧
        c.lo 0+1 ≤ rank (flip (input v b) {z}) := by
    obtain ⟨P,n,need,below,above⟩ := (Finset.mem_filter.mp hz).2
    have h := uniform _ P.1
    rw [h.1,h.2] at need
    unfold needed at need
    split at need
    · have eq := (Option.some.inj need).symm
      subst n
      exact ⟨below,by assumption,by simpa [future,postAt] using above⟩
    · cases need
  have ownCard {v : Rows G d} {b : Bool} :
      (O v b).card ≤ C*high := by
    by_cases h : (O v b).Nonempty
    · obtain ⟨z,hz⟩ := h
      have ht := (ownMem hz).2.2.trans (height _)
      have sub : O v b ⊆ rising rank (input v b) (c.lo 0) := by
        intro w hw
        have hm := (ownMem hw).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        exact hm
      exact (Finset.card_le_card sub).trans (child.1 _ _ _ le_rfl (by omega) (ownMem hz).1)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have ownV (v : Rows G d) :
      (∑ b : Bool, (O v b).card) ≤ C*high := by
    rw [Fintype.sum_bool]
    by_cases h : (O v false).Nonempty
    · obtain ⟨z,hz⟩ := h
      have e : O v true = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact (ownMem hw).1.not_ge ((ownMem hz).2.1)
      simpa [e] using (ownCard (v:=v) (b:=false))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using (ownCard (v:=v) (b:=true))
  have noOwn (v : Rows G d) (hv : v ∈ M) : ∑ b : Bool, (O v b).card = 0 := by
    have full := (uniformGuardFacts uniform r v (old v) hv).2
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun w hw => (ownMem hw).1.not_ge (full b)
  have ownPrice : ∑ v ∈ H, ∑ b : Bool, (O v b).card ≤ U.card*(C*high) := by
    rw [partition,Finset.sum_union (uniform_candidates g r c.toRowSpec uniform reg old).1]
    have e : ∑ v ∈ M, ∑ b : Bool, (O v b).card = 0 := Finset.sum_eq_zero noOwn
    rw [e,Nat.zero_add]
    exact (Finset.sum_le_sum (fun v (_ : v ∈ U) => ownV v)).trans_eq (by simp)
  have sink (v : Rows G d) (b : Bool) (h : b ∈ hitSockets A r paid c.toRowSpec v) : v ∈ M := by
    obtain ⟨_,s,_,hp⟩ := Finset.mem_filter.mp h
    exact (Finset.mem_filter.mp hp).2
  have hitPrice :
      ∑ v ∈ H, ∑ b ∈ hitSockets A r paid c.toRowSpec v, (D (v,b)).card ≤
      min (M.card.choose 2) (2*M.card)*(C*inside) := by
    rw [partition,Finset.sum_union (uniform_candidates g r c.toRowSpec uniform reg old).1]
    have zero : (∑ v ∈ U, ∑ b ∈ hitSockets A r paid c.toRowSpec v, (D (v,b)).card) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      apply Finset.sum_eq_zero
      intro b hb
      exact False.elim ((Finset.mem_sdiff.mp hv).2 (sink v b hb))
    rw [zero,Nat.add_zero]
    calc
      _ ≤ ∑ v ∈ M, (hitSockets A r paid c.toRowSpec v).card*(C*inside) := by
        apply Finset.sum_le_sum
        intro v hv
        have h := (uniformGuardFacts uniform r v (old v) hv).2
        exact (Finset.sum_le_sum (g := fun _ => C*inside) (fun b _ =>
          downLeaf_tail input up down C child height c c v b ord (c.lo 0) (h b))).trans_eq (by simp)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right (C*inside) (uniform_hit_count g r c.toRowSpec)
  have extPrice :
      ∑ v ∈ M, ∑ p ∈ residual A r paid c.toRowSpec v, (D p).card ≤
      ((c.quota+1)*M.card-M.card.choose 2)*(C*outside) := by
    calc
      _ ≤ ∑ v ∈ M, (residual A r paid c.toRowSpec v).card * (C*outside) := by
        apply Finset.sum_le_sum
        intro v _
        exact (Finset.sum_le_sum (g := fun _ => C*outside) (fun p _ =>
          downLeaf_generic input up down C child height c c p.1 p.2 ord)).trans_eq (by simp)
      _ = _ := by
        rw [← Finset.sum_mul,uniform_residual_count g r c.toRowSpec uniform reg old]
        rfl
  change (parentRises A R future j).card ≤ _
  refine gain.trans ?_
  change (∑ v ∈ L, (lowLeaf A r future c.toRowSpec v).card) +
    (∑ v ∈ H, ((∑ b : Bool, (O v b).card) +
      (∑ b ∈ hitSockets A r paid c.toRowSpec v, (D (v,b)).card))) +
    (∑ v ∈ M, ∑ p ∈ residual A r paid c.toRowSpec v, (D p).card) ≤ _
  rw [Finset.sum_add_distrib]
  change _ ≤ C * (U.card*high + (K*(2*c.quota+1)-U.card)*low +
    ((c.quota+1)*M.card-M.card.choose 2)*outside + min (M.card.choose 2) (2*M.card)*inside)
  calc
    _ ≤ (K*(2*c.quota+1)-U.card)*(C*low) +
        (U.card*(C*high) + min (M.card.choose 2) (2*M.card)*(C*inside)) +
        ((c.quota+1)*M.card-M.card.choose 2)*(C*outside) :=
      Nat.add_le_add (Nat.add_le_add lowPrice (Nat.add_le_add ownPrice hitPrice)) extPrice
    _ = _ := by
      simp only [Nat.mul_add]
      ac_rfl

end Lean2144209.Paired212

-- Source module: Numeric144Uniform
namespace Lean2144209.Numeric212

open Numeric

theorem pairedUniform_bound {t : Nat} {a c : Fin 12} {m u bound : Nat}
    (chk : pairedUniformOK t a c bound = true)
    (hm : m < 2*(entries t c).quota+4) (hu : u < 2*(entries t c).quota+2)
    (hq : 0 < m → (entries t a).quota=(entries t c).quota)
    (hg : 0 < u → (entries t c).guard ≠ (entries t a).lo 0)
    (hdeg : tri (m+u) ≤ m*((entries t c).quota+1)+u*(entries t c).quota) :
    pairedUniformValue t a c m u ≤ bound := by
  unfold pairedUniformOK at chk
  have v := of_allN (of_allN chk hm) hu
  by_cases hm0 : 0 < m <;> by_cases hu0 : 0 < u <;>
    simp_all [Nat.not_lt_of_ge hdeg]

end Lean2144209.Numeric212

-- Source module: Paired144ConcreteUniform
namespace Lean2144209.Concrete212

open Graph212 Numeric212 Paired212
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 625000

theorem uniformData :
    ∀ (t : Fin 5) (c : Fin 12), t.val ≠ 0 → 5 ≤ (entries t c).quota →
      c = 0 ∧ (entries t c).quota = 4 ∧ (entries t c).guard < (entries t c).lo 0 ∧
      ∀ b : Fin 5, (entries t c).lo b = (entries t c).lo 0 ∧
        (entries t c).hi b = (entries t c).lo 0 := by
  decide +kernel

theorem pairedUniformRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (hp : t%5 ≠ 0)
    (cap : ∀ S, g.coherent S → S.card ≤ pack t)
    {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (height : ∀ w, rank w ≤ 12) (C : Nat)
    (child : BoundsProfile 12 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Rows G d × Bool) × I) → Bool) {a c : Fin 12} (ac : a ≤ c)
    (quota : 5 ≤ (entries t c).quota)
    {bound : Nat} (chk : pairedUniformOK t a c bound = true)
    (start : composed (arena g) (recipe t) rank x < a.val+1) :
    (rising (composed (arena g) (recipe t) rank) x c.val).card ≤ C*bound := by
  classical
  let phase : Fin 5 := ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have e (i : Fin 12) : entries phase i = entries t i := by
    simp [entries,phase]
  have q : 5 ≤ (entries phase c).quota := by rw [e]; exact quota
  obtain ⟨hc,qe,ge,data⟩ := uniformData phase c hp q
  rw [e] at qe ge
  have ha : a = c := le_antisymm ac (by rw [hc]; exact Fin.zero_le _)
  subst a
  let A := arena (d:=d) g
  let E := entries t c
  let r := fun v b => rank (fun w => x ((v,b),w))
  let m := (guardCandidates A r E.toRowSpec).card
  let u := (uniformHighOwn g r E.toRowSpec).card
  have un : UniformEntry E.toRowSpec (E.lo 0+1) := by
    intro b hb
    have bq : b < 5 := by
      change b ≤ (entries t c).quota at hb
      omega
    have equalities := data ⟨b,bq⟩
    rw [e] at equalities
    exact ⟨congrArg Nat.succ equalities.1,congrArg Nat.succ equalities.2⟩
  have old : ∀ v, ¬ Paired212.rowWins A E.toRowSpec r v := by
    intro v h
    exact start.not_ge (Paired212.le_gateRank_of_wins A (recipe t) r c ⟨v,h⟩)
  have regular := recipe_regular t hp c
  obtain ⟨hm,hu,deg⟩ := uniform_counts g r E.toRowSpec un regular old
  change m ≤ 2*E.quota+3 at hm
  change u ≤ 2*E.quota+1 at hu
  change (m+u).choose 2 ≤ (E.quota+1)*m+E.quota*u at deg
  have value := pairedUniform_bound chk (m:=m) (u:=u) (by change m < 2*E.quota+4; omega)
    (by change u < 2*E.quota+2; omega) (fun _ => rfl) (fun _ => Nat.ne_of_lt ge)
    (by simpa only [Nat.choose_two_right, Numeric.tri, Nat.mul_comm (E.quota+1), Nat.mul_comm E.quota] using deg)
  apply le_trans _ (Nat.mul_le_mul_left C value)
  have rise := uniformGain g (pack t) cap (entries t) c un regular (recipe_nested A t hp)
    rank height (up t) (down t) C child x start
  have triEq : Numeric.tri m = m.choose 2 := by simp only [Numeric.tri, Nat.choose_two_right]
  unfold pairedUniformValue
  dsimp only
  rw [if_pos ge, triEq]
  exact rise

end Lean2144209.Concrete212

-- Source module: Numeric144Shapes
namespace Lean2144209.Numeric212

/- Shapes of the small high tournament, grouped by fiber. -/
end Lean2144209.Numeric212

-- Source module: Numeric144Cluster
namespace Lean2144209.Numeric212
open Numeric

theorem mem_headOptions {p : PairedFees} {h : ClusterHead} (hh : h.Fits p) :
    h ∈ headOptions p h.code := by
  rcases h with ⟨code,d,e⟩
  have hq : d ≤ p.q + 1 := hh.2.1
  have hd : e ≤ d := hh.2.2.1.trans (Nat.sub_le _ _)
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
  exact ⟨e,List.mem_range.mpr (by omega),if_pos hh⟩

theorem mem_combinations {α β : Type} (f : α → β) (options : β → List α)
    (xs : List α) (hh : ∀ x ∈ xs, x ∈ options (f x)) :
    xs ∈ combinations (xs.map (options ∘ f)) := by
  induction xs with
  | nil => simp [combinations]
  | cons x xs ih =>
    simp only [List.map_cons,combinations,List.mem_flatMap]
    exact ⟨x,hh x (by simp),List.mem_map.mpr ⟨xs,ih (fun v hv => hh v (by simp [hv])),rfl⟩⟩

theorem mem_clusterOptions (p : PairedFees) (groups : List (List ClusterHead))
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p) :
    groups ∈ clusterOptions p (groups.map (List.map ClusterHead.code)) := by
  unfold clusterOptions
  rw [List.map_map]
  exact mem_combinations _ _ _ (fun group hg => by
    simpa only [List.map_map] using
      mem_combinations ClusterHead.code (headOptions p) group (fun h hh => mem_headOptions (fit group hg h hh)))

/- All ways of marking up to three groups, taking one head in each.
The pair stores the number of groups and the total of their conversion errors. -/
theorem le_foldl_min {α : Type} (xs : List α) (f : α → Nat) (b z : Nat)
    (hb : z ≤ b) (hf : ∀ x ∈ xs, z ≤ f x) :
    z ≤ xs.foldl (fun b x => min b (f x)) b := by
  induction xs generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih _ (le_min hb (hf x (by simp))) (fun y hy => hf y (by simp [hy]))

theorem clusterOK_bound (p : PairedFees) (bound : Nat) (hc : clusterOK p bound = true)
    (groups : List (List ClusterHead)) (z t : Nat)
    (shape : groups.map (List.map ClusterHead.code) ∈ ([] : List (List Nat)) :: clusterShapes p.q)
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p)
    (zero : z + zeroHeads groups ≤ p.K)
    (one : p.q = 1 → t + z + zeroHeads groups + oneHeads groups ≤ 3*p.K)
    (marked : ∀ m ∈ markCosts groups, z ≤ p.cap m.1 + m.2)
    (hq : p.q ≤ 1) :
    (groups.flatten.map (highCost p)).sum +
      (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ bound := by
  have h := List.all_eq_true.mp hc _ shape
  have checked := of_decide_eq_true (List.all_eq_true.mp h groups (mem_clusterOptions p groups fit))
  have hz : z ≤ zeroCap p groups := le_foldl_min _ _ _ _ (by omega) marked
  have low := le_maxN (lowCost p groups) (show z < zeroCap p groups+1 by omega)
  have hLow : (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ lowCost p groups z := by
    by_cases he : p.q = 0
    · simp [lowCost,he]
    · have ho := one (by omega)
      simp only [lowCost, he, if_false]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  exact (Nat.add_le_add_left (hLow.trans low) _).trans checked

end Lean2144209.Numeric212

-- Source module: Paired144ClusterMarks
namespace Lean2144209.Paired212
open Numeric212
open scoped BigOperators

/- A list-level mark certificate picks no more than one physical row from
any input group. The projection to groups is therefore injective. -/
theorem cluster_marks_lift {V W : Type*} [DecidableEq V] [DecidableEq W]
    (key : V → W) (f : V → ClusterHead) (blocks : List (List V))
    (apart : blocks.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, key x ≠ key y))
    {m : Nat × Nat} (hm : m ∈ markCosts (blocks.map (List.map f))) :
    ∃ M : Finset V, (∀ v ∈ M, v ∈ blocks.flatten) ∧
      Set.InjOn key (M : Set V) ∧ M.card = m.1 ∧ m.1 ≤ 3 ∧
        (∑ v ∈ M, (f v).converted) = m.2 := by
  classical
  induction blocks generalizing m with
  | nil =>
    have eq : m = (0,0) := by simpa [markCosts] using hm
    subst m
    exact ⟨∅,by simp⟩
  | cons block blocks ih =>
    obtain ⟨no,dis⟩ := List.pairwise_cons.mp apart
    simp only [List.map_cons,markCosts,List.mem_append] at hm
    rcases hm with h|h
    · obtain ⟨M,sub,inj,hc,hmc,hr⟩ := ih dis h
      exact ⟨M,fun v hv => by simp [sub v hv],inj,hc,hmc,hr⟩
    · obtain ⟨h,hh,hmem⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
      have hh := List.mem_filter.mp hk
      have small : k.1 < 3 := of_decide_eq_true hh.2
      obtain ⟨M,sub,inj,hc,_,hr⟩ := ih dis hh.1
      have nkey : ∀ w ∈ M, key v ≠ key w := by
        intro w hw
        obtain ⟨group,hg,hwb⟩ := List.mem_flatten.mp (sub w hw)
        exact no group hg v hv w hwb
      have notM : v ∉ M := fun hp => nkey v hp rfl
      refine ⟨insert v M, ?_,?_,by simpa [notM,hc],by omega,?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hin
        · simp [hv]
        · simp [sub w hin]
      · intro u hu w hw eq
        change u ∈ insert v M at hu
        change w ∈ insert v M at hw
        rcases Finset.mem_insert.mp hu with hu' | hu' <;>
          rcases Finset.mem_insert.mp hw with hw' | hw'
        · exact hu'.trans hw'.symm
        · exact (nkey _ hw' ((congrArg key hu').symm.trans eq)).elim
        · exact (nkey _ hu' ((congrArg key hw').symm.trans eq.symm)).elim
        · exact inj hu' hw' eq
      · rw [Finset.sum_insert notM, hr]
        exact Nat.add_comm _ _

end Lean2144209.Paired212

-- Source module: Graph144Coloring
/-! Sparse directed graphs can be colored even when fixed sinks reserve two colors. -/
namespace Lean2144209.Graph212

open scoped BigOperators

section Coloring
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def neighbors (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => R v w ∨ R w v

theorem neighbors_bound (S : Finset V) (v : V) :
    (neighbors R S v).card ≤ (S.filter (R v)).card + (S.filter (fun w => R w v)).card := by
  have e : neighbors R S v = (S.filter (R v)) ∪ (S.filter (fun w => R w v)) := by
    ext w
    simp only [neighbors, Finset.mem_filter, Finset.mem_union]
    tauto
  rw [e]
  exact Finset.card_union_le _ _

omit [DecidableEq V] in
theorem transposed (S : Finset V) :
    ∑ v ∈ S, (S.filter fun w => R w v).card = ∑ v ∈ S, (S.filter (R v)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem has_sparse_vertex (P Z : Finset V) (hP : P.Nonempty) (hD : Disjoint P Z)
    (t : Nat) (hout : ∀ v ∈ P, ((P∪Z).filter (R v)).card ≤ t) :
    ∃ v ∈ P, (neighbors R P v).card + 2*(Z.filter (R v)).card ≤ 2*t := by
  have hsum : (∑ v ∈ P, ((neighbors R P v).card + 2*(Z.filter (R v)).card)) ≤
      ∑ _ ∈ P, 2*t := by
    calc
      _ ≤ ∑ v ∈ P, ((P.filter (R v)).card + (P.filter (fun w => R w v)).card +
          2*(Z.filter (R v)).card) := by
        apply Finset.sum_le_sum
        intro v _
        exact Nat.add_le_add_right (neighbors_bound R P v) _
      _ = ∑ v ∈ P, 2 * ((P∪Z).filter (R v)).card := by
        simp only [Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hD), Nat.mul_add, Finset.sum_add_distrib,
          transposed R P]
        simp only [← Finset.mul_sum]
        omega
      _ ≤ _ := Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left 2 (hout v hv)
  by_contra! hn
  exact (not_lt_of_ge hsum) (Finset.sum_lt_sum_of_nonempty hP hn)

/- A fixed subset of sinks may reserve up to two colors each. Every source can
be colored with one of 2*t+1 colors if it has at most t outgoing arcs. -/
theorem exists_coloring_with_sinks (P Z : Finset V) (t : Nat)
    (hloop : ∀ v, ¬R v v) (hD : Disjoint P Z)
    (hout : ∀ v ∈ P, ((P∪Z).filter (R v)).card ≤ t)
    (C : V → Finset (Fin (2*t+1))) (hC : ∀ z∈Z, (C z).card ≤ 2) :
    ∃ f : V → Fin (2*t+1),
      (∀ v∈P, ∀ w∈P, R v w → f v ≠ f w) ∧
      (∀ v∈P, ∀ z∈Z, R v z → f v ∉ C z) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hP : P.Nonempty
    · obtain ⟨v,hv,hdeg⟩ := has_sparse_vertex R P Z hP hD t hout
      let P' := P.erase v
      have hs : P' ⊆ P := Finset.erase_subset _ _
      have hs' : P' ⊂ P := Finset.erase_ssubset hv
      obtain ⟨f,hproper,hsinks⟩ := ih P' hs' (hD.mono_left hs) (fun w hw =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.union_subset_union hs (Finset.Subset.refl Z)))).trans
          (hout w (hs hw)))
      let NP := neighbors R P v
      let NZ := Z.filter (R v)
      let F := (NP.image f) ∪ (NZ.biUnion C)
      have hF : F.card ≤ 2*t := by
        have hImage : (NP.image f).card ≤ NP.card := Finset.card_image_le
        have hSink : (NZ.biUnion C).card ≤ 2*NZ.card := by
          apply Finset.card_biUnion_le.trans
          calc
            _ ≤ ∑ _ ∈ NZ, 2 := Finset.sum_le_sum fun z hz => hC z (Finset.mem_filter.mp hz).1
            _ = _ := by simp [Nat.mul_comm]
        have hU := Finset.card_union_le (NP.image f) (NZ.biUnion C)
        have hDeg : NP.card + 2 * NZ.card ≤ 2*t := hdeg
        dsimp only [F]
        omega
      have hmiss : F.card < (Finset.univ : Finset (Fin (2*t+1))).card := by
        simpa using (show F.card < 2*t+1 by omega)
      obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hmiss
      have hOther (w : V) (hw : w ∈ P) (ha : R v w ∨ R w v) : c ≠ f w := by
        intro he
        apply hc
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,ha⟩,he.symm⟩)
      refine ⟨fun w => if w=v then c else f w,?_,?_⟩
      · intro a ha b hb hab
        by_cases hav : a = v
        · subst a
          have hbn : b ≠ v := fun he => hloop v (he ▸ hab)
          simpa [hbn] using hOther b hb (Or.inl hab)
        · by_cases hbv : b = v
          · subst b
            simpa [hav] using (hOther a ha (Or.inr hab)).symm
          · simpa [hav,hbv] using hproper a (Finset.mem_erase.mpr ⟨hav,ha⟩)
              b (Finset.mem_erase.mpr ⟨hbv,hb⟩) hab
      · intro a ha z hz haz
        by_cases hav : a = v
        · subst a
          intro hcz
          simp only [if_pos rfl] at hcz
          exact hc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,haz⟩,hcz⟩))
        · simpa [hav] using hsinks a (Finset.mem_erase.mpr ⟨hav,ha⟩) z hz haz
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP]
      exact ⟨fun _ => ⟨0,by omega⟩,by simp⟩

theorem exists_coloring (S : Finset V) (t : Nat)
    (hloop : ∀ v, ¬R v v) (hout : ∀ v∈S, (S.filter (R v)).card ≤ t) :
    ∃ f : V → Fin (2*t+1), ∀ v∈S, ∀ w∈S, R v w → f v ≠ f w := by
  obtain ⟨f,hf,_⟩ := exists_coloring_with_sinks R S ∅ t hloop
    (by simp) (by simpa using hout) (fun _ => ∅) (by simp)
  exact ⟨f,hf⟩

theorem exists_three_coloring (P Z : Finset V) (hloop : ∀ v, ¬R v v) (hD : Disjoint P Z)
    (hout : ∀ v∈P, ((P∪Z).filter (R v)).card ≤ 1) (C : V → Finset (Fin 3))
    (hC : ∀ z∈Z, (C z).card ≤ 2) :
    ∃ f : V → Fin 3,
      (∀ v∈P, ∀ w∈P, R v w → f v ≠ f w) ∧
      (∀ v∈P, ∀ z∈Z, R v z → f v ∉ C z) :=
  exists_coloring_with_sinks R P Z 1 hloop hD hout C hC

end Coloring
end Lean2144209.Graph212

-- Source module: Paired144SmallPacking
namespace Lean2144209.Paired212
open Graph212
open scoped Classical BigOperators

/- When all grades are at most one, the zero-grade rows can each be assigned
 two colors. Each color class is a coherent set of physical rows. -/
theorem weighted_pack {G d : Nat} [NeZero G] {g : Signed G} {x : Rows G d → Bool → Nat}
    {c : RowSpec} (K : Nat) (hK : ∀ S, g.coherent S → S.card ≤ K)
    (S : Finset (Rows G d)) (act : ∀ v ∈ S, active x c.guard v)
    (grade : ∀ v ∈ S, failCount (arena g) c x v ≤ 1) :
    S.card + (S.filter fun v => failCount (arena g) c x v = 0).card ≤ 3*K := by
  classical
  let R := Conflict (arena g) x c.guard
  let Z := S.filter fun v => failCount (arena g) c x v = 0
  let P := S \ Z
  let C : Finset (Fin 3) := {0,1}
  have hZ : Z ⊆ S := Finset.filter_subset _ _
  have hP : P ⊆ S := Finset.sdiff_subset
  have dis : Disjoint P Z := Finset.disjoint_left.mpr fun _ hp hz => (Finset.mem_sdiff.mp hp).2 hz
  have union : P ∪ Z = S := Finset.sdiff_union_of_subset hZ
  have zQuiet : ∀ v ∈ Z, ∀ w, ¬ R v w :=
    fun _ hv w => conflict_zero (Finset.mem_filter.mp hv).2 w
  obtain ⟨f,hPcol,hZcol⟩ := exists_three_coloring R P Z (conflict_irrefl _ _ _) dis
    (fun v hv => by rw [union]; exact (conflict_out_le _ _ _ _ _).trans (grade v (hP hv)))
    (fun _ => C) (fun _ _ => by decide)
  let use (v : Rows G d) : Finset (Fin 3) := if v ∈ Z then C else {f v}
  let Scol (i : Fin 3) := S.filter fun v => i ∈ use v
  have hcol (i : Fin 3) : (Scol i).card ≤ K := by
    have mem : ∀ ⦃v⦄, v ∈ Scol i → v ∈ S ∧ i ∈ use v := fun {_} hv => Finset.mem_filter.mp hv
    have hind : ∀ v ∈ Scol i, ∀ w ∈ Scol i, v ≠ w → ¬ R v w := by
      intro v hv w hw _ hr
      obtain ⟨hvs,hvc⟩ := mem hv
      obtain ⟨hws,hwc⟩ := mem hw
      by_cases hzv : v ∈ Z
      · exact zQuiet v hzv w hr
      have hpv : v ∈ P := Finset.mem_sdiff.mpr ⟨hvs,hzv⟩
      have eqv : i = f v := by simpa [use,hzv] using hvc
      by_cases hzw : w ∈ Z
      · exact hZcol v hpv w hzw hr (by simpa [use,hzw,eqv] using hwc)
      have hpw : w ∈ P := Finset.mem_sdiff.mpr ⟨hws,hzw⟩
      have eqw : i = f w := by simpa [use,hzw] using hwc
      exact hPcol v hpv w hpw hr (eqv.symm.trans eqw)
    obtain ⟨he,hcoh⟩ := coherent_rows (g:=g) (fun _ hv => act _ (mem hv).1) hind
    exact he ▸ hK _ hcoh
  have usedSize : ∀ v ∈ S, (use v).card = if v ∈ Z then 2 else 1 := by
    intro v _
    by_cases h : v ∈ Z <;> simp [use,h,C]
  have pairCount : ∑ i : Fin 3, (Scol i).card = ∑ v ∈ S, (use v).card := by
    simp only [Scol, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.sum_filter]
    simp
  have uses : ∑ v ∈ S, (use v).card = S.card + Z.card := by
    rw [Finset.sum_congr rfl usedSize, ← union]
    rw [Finset.sum_union dis]
    have eqP : ∀ v ∈ P, (if v ∈ Z then 2 else 1 : Nat) = 1 := by
      intro v hv
      simp [(Finset.mem_sdiff.mp hv).2]
    have eqZ : ∀ v ∈ Z, (if v ∈ Z then 2 else 1 : Nat) = 2 := by
      intro v hv
      simp [hv]
    rw [Finset.sum_congr rfl eqP, Finset.sum_congr rfl eqZ, Finset.card_union_of_disjoint dis]
    simp only [Finset.sum_const, smul_eq_mul]
    omega
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ => hcol i
  rw [pairCount,uses] at bound
  simpa using bound

end Lean2144209.Paired212

-- Source module: Paired144TierPacking
/-! At a fixed failure tier, each full high row replaces one ordinary
color-class bound by a one-source bound. Only its surplus conflicts must
first be removed from the low population. -/
namespace Lean2144209.Paired212

open Graph212
open scoped Classical BigOperators

section Tier
variable {G d : Nat} [NeZero G] {g : Signed G} {x : Rows G d → Bool → Nat}
variable {c : RowSpec}

def tierSaving (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)
    (H : Finset (Rows G d)) (K J t : Nat) (v : Rows G d) : Nat :=
  if (arrows (arena g) v ∩ H).card ≤ t then K-J-(failCount (arena g) c x v-t) else 0

theorem tier_pack_bound (K J t : Nat) (hJK : J ≤ K)
    (hK : ∀ U, g.coherent U → U.card ≤ K)
    (hJ : ∀ m U, g.coherent U → g.sourced {m} U → U.card ≤ J)
    (S H : Finset (Rows G d)) (dis : Disjoint S H)
    (low : ∀ v∈S, active x c.guard v) (high : ∀ v∈H, full x c.guard v)
    (lowDeg : ∀ v∈S, failCount (arena g) c x v ≤ t) :
    S.card + ∑ v ∈ H, tierSaving g x c H K J t v ≤ (2*t+1)*K := by
  let R := Conflict (arena g) x c.guard
  let mark (v : Rows G d) := tierSaving g x c H K J t v
  let M := H.filter (fun v => 0 < mark v)
  have minH : M ⊆ H := Finset.filter_subset _ _
  have dm : Disjoint S M := dis.mono_right minH
  let delta (v : Rows G d) := (((S∪M).filter (R v)).card-t)
  have filterTotal (v : Rows G d) :
      ((S∪M).filter (R v)).card = (S.filter (R v)).card + (M.filter (R v)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter dm)]
  have localMark (v : Rows G d) (hv : v∈M) :
      (arrows (arena g) v ∩ H).card ≤ t ∧
      mark v + (failCount (arena g) c x v-t) = K-J := by
    have hp := (Finset.mem_filter.mp hv).2
    by_cases h : (arrows (arena g) v ∩ H).card ≤ t
    · refine ⟨h,?_⟩
      dsimp [mark, tierSaving] at hp ⊢
      rw [if_pos h] at hp ⊢
      omega
    · exact (show False by simpa [mark,tierSaving,h] using hp).elim
  have trimExists (v : Rows G d) (hv : v∈M) :
      ∃ U ⊆ S.filter (R v), U.card = delta v := by
    apply Finset.exists_subset_card_eq
    have hb : (M.filter (R v)).card ≤ (arrows (arena g) v ∩ H).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_inter.mpr ⟨conflict_arrows ha,minH hw⟩
    have hvb := (localMark v hv).1
    dsimp [delta]
    rw [filterTotal]
    omega
  let trim (v : Rows G d) : Finset (Rows G d) :=
    if hv : v∈M then (trimExists v hv).choose else ∅
  have trimSub {v : Rows G d} (hv : v∈M) : trim v ⊆ S.filter (R v) := by
    simpa only [trim,dif_pos hv] using (trimExists v hv).choose_spec.1
  have trimCard {v : Rows G d} (hv : v∈M) : (trim v).card = delta v := by
    simpa only [trim,dif_pos hv] using (trimExists v hv).choose_spec.2
  let D := M.biUnion trim
  have DHS : D ⊆ S := by
    intro w hw
    obtain ⟨v,hv,hw⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp (trimSub hv hw)).1
  let S' := S \ D
  let U := S' ∪ M
  have hDegree : ∀ v∈U, (U.filter (R v)).card ≤ t := by
    intro v hv
    rcases Finset.mem_union.mp hv with hS | hM
    · exact (conflict_out_le (arena g) x c U v).trans (lowDeg v (Finset.mem_sdiff.mp hS).1)
    · have hTrim : trim v ⊆ ((S∪M).filter (R v)) :=
        (trimSub hM).trans (Finset.filter_subset_filter _ Finset.subset_union_left)
      have hSub : U.filter (R v) ⊆ ((S∪M).filter (R v)) \ trim v := by
        intro w hw
        obtain ⟨hw,hr⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_,hr⟩,?_⟩
        · exact Finset.mem_union.mpr ((Finset.mem_union.mp hw).imp (fun hw => (Finset.mem_sdiff.mp hw).1) id)
        · intro htrim
          rcases Finset.mem_union.mp hw with hL|hR
          · exact (Finset.mem_sdiff.mp hL).2 (Finset.mem_biUnion.mpr ⟨v,hM,htrim⟩)
          · exact Finset.disjoint_left.mp dm (DHS (Finset.mem_biUnion.mpr ⟨v,hM,htrim⟩)) hR
      apply (Finset.card_le_card hSub).trans
      rw [Finset.card_sdiff_of_subset hTrim,trimCard hM]
      dsimp [delta]
      omega
  obtain ⟨color,hcol⟩ := exists_coloring R U t (conflict_irrefl _ _ _) hDegree
  let I (b : Fin (2*t+1)) := S'.filter (fun w => color w = b)
  let used := M.image color
  have indColor (b : Fin (2*t+1)) {v w : Rows G d}
      (hv : v∈U) (hw : w∈U) (cv : color v=b) (cw : color w=b) : ¬R v w :=
    fun arc => hcol v hv w hw arc (cv.trans cw.symm)
  have markerUnique : Set.InjOn color (M : Set (Rows G d)) := by
    intro v hv w hw hEq
    by_contra! ne
    have hvU : v∈U := Finset.mem_union_right _ hv
    have hwU : w∈U := Finset.mem_union_right _ hw
    rcases arena_arrows_total (g:=g) ne with h|h
    · exact indColor (color w) hvU hwU hEq rfl (conflict_of_full h (high w (minH hw)))
    · exact indColor (color w) hwU hvU rfl hEq (conflict_of_full h (high v (minH hv)))
  have oneColor (b : Fin (2*t+1)) :
      (I b).card + (if b∈used then K-J else 0) ≤ K := by
    have acts : ∀ w∈I b, active x c.guard w := by
      intro w hw
      exact low w (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
    have ind : ∀ v∈I b, ∀ w∈I b, v ≠ w → ¬R v w := by
      intro v hv w hw _
      obtain ⟨hv,cv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hw,cw⟩ := Finset.mem_filter.mp hw
      exact indColor b (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hw) cv cw
    obtain ⟨ce,coh⟩ := coherent_rows (g:=g) acts ind
    by_cases hb : b∈used
    · obtain ⟨m,hm,cm⟩ := Finset.mem_image.mp hb
      have dmI : Disjoint ({m} : Finset (Rows G d)) (I b) := by
        apply Finset.disjoint_left.mpr
        intro v hv hw
        have hvs := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
        obtain rfl := Finset.mem_singleton.mp hv
        exact Finset.disjoint_left.mp dm hvs hm
      have src := sourced_rows (g:=g) (I:=I b) (M:={m}) acts
        (by simpa using high m (minH hm)) dmI (by
          intro v hv w hw
          obtain rfl := Finset.mem_singleton.mp hv
          have vm : v∈U := Finset.mem_union_right _ hm
          have wm : w∈U := Finset.mem_union_left _ (Finset.mem_filter.mp hw).1
          have cw := (Finset.mem_filter.mp hw).2
          exact ⟨indColor b vm wm cm cw,indColor b wm vm cw cm⟩)
      rw [Finset.image_singleton] at src
      have hcap := (ce ▸ hJ _ _ coh src : (I b).card ≤ J)
      rw [if_pos hb]
      omega
    · rw [if_neg hb,Nat.add_zero]
      exact ce ▸ hK _ coh
  have Mused : used.card = M.card := Finset.card_image_of_injOn markerUnique
  have colorCount : (∑ b : Fin (2*t+1), (I b).card) = S'.card := by
    exact Finset.sum_card_fiberwise_eq_card_filter S' Finset.univ color |>.trans (by simp)
  have markCount : (∑ b : Fin (2*t+1), if b∈used then K-J else 0) = M.card*(K-J) := by
    rw [← Finset.sum_filter]
    simp [Mused]
  have afterTrim : S'.card + M.card*(K-J) ≤ (2*t+1)*K := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*t+1)))) (fun b _ => oneColor b)
    simpa [Finset.sum_add_distrib, colorCount, markCount] using hsum
  have room : D.card ≤ ∑ v∈M, (failCount (arena g) c x v-t) := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v hv
    rw [trimCard hv]
    exact Nat.sub_le_sub_right (conflict_out_le (arena g) x c (S∪M) v) _
  have markSum :
      (∑ v∈H, mark v) + (∑ v∈M, (failCount (arena g) c x v-t)) = M.card*(K-J) := by
    rw [← Finset.sum_subset minH (fun v hv hn => show mark v = 0 by
      by_contra! h; exact hn (Finset.mem_filter.mpr ⟨hv,Nat.pos_of_ne_zero h⟩)), ← Finset.sum_add_distrib]
    exact Finset.sum_const_nat (fun v hv => (localMark v hv).2)
  have hS' : S'.card = S.card-D.card := Finset.card_sdiff_of_subset DHS
  have hD : D.card ≤ S.card := Finset.card_le_card DHS
  change S.card + (∑ v∈H, mark v) ≤ (2*t+1)*K
  omega

end Tier
end Lean2144209.Paired212

-- Source module: Paired144Ordinary
namespace Lean2144209.Paired212
open Transfer Numeric Graph212
open scoped Classical BigOperators

/- Computable membership flag used by arithmetic certificates. -/
def guardBit {N : Nat} (B : Finset (Fin N)) (v : Fin N) : Bool := decide (v ∈ B)

section Counts

variable {G d : Nat} [NeZero G] (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)

local notation "A" => arena (d:=d) g
local notation "H" => highCandidates A x c
local notation "L" => lowCandidates A x c
local notation "B" => guardCandidates A x c
local notation "f" => failCount A c x

theorem low_high_disjoint : Disjoint L H := by
  apply Finset.disjoint_left.mpr
  intro v hl hh
  exact (Finset.mem_filter.mp hl).2.2 (Finset.mem_filter.mp hh).2

theorem low_prefix_disjoint (t : Nat) : Disjoint (lowPrefix g x c t) H :=
  (low_high_disjoint g x c).mono_left (Finset.filter_subset _ _)

theorem guard_subset_high (rc : Regular c) : B ⊆ H := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_high rc (Finset.mem_filter.mp hv).2⟩

theorem high_grade {v : Rows G d} (hv : v ∈ H) :
    f v ≤ c.quota + if v ∈ B then 1 else 0 := by
  by_cases hb : v ∈ B
  · have h := (Finset.mem_filter.mp hb).2
    have h1 := h.1
    have h2 := h.2.1
    simp only [if_pos hb]
    omega
  · have h := (Finset.mem_filter.mp hv).2.2.resolve_right (fun hg => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
    simpa [hb] using h.1

theorem converted_le_residual (all : Bool) (v : Rows G d) :
    (convertedSlots g x c all v).card ≤ f v - (paidSlots g x c all v).card := by
  rw [← residual_count]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem low_zero_pack (K : Nat) (rc : Regular c) (hK : ∀ S, g.coherent S → S.card ≤ K) :
    (lowPrefix g x c 0).card + ((H).filter fun v => f v = 0).card ≤ K := by
  let T := (H).filter fun v => f v = 0
  let S := lowPrefix g x c 0 ∪ T
  have hd : Disjoint (lowPrefix g x c 0) T := (low_prefix_disjoint g x c 0).mono_right (Finset.filter_subset _ _)
  have h := pack_bound (g:=g) (x:=x) (a:=c.guard) K 0 hK (S:=S)
    (by
      intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · exact prefix_active g x c rc h
      · exact ⟨false,high_full g x c (Finset.mem_filter.mp h).1 false⟩)
    (by
      intro v hv
      have hb : f v ≤ 0 := (Finset.mem_union.mp hv).elim (fun h => (Finset.mem_filter.mp h).2)
        (fun h => (Finset.mem_filter.mp h).2.le)
      exact (conflict_out_le _ _ _ _ _).trans hb)
  simpa [S,T,Finset.card_union_of_disjoint hd] using h

theorem low_one_pack (K : Nat) (rc : Regular c) (hK : ∀ S, g.coherent S → S.card ≤ K) :
    (lowPrefix g x c 1).card + (lowPrefix g x c 0).card +
      ((H).filter fun v => f v ≤ 1).card + ((H).filter fun v => f v = 0).card ≤ 3*K := by
  let U := (H).filter fun v => f v ≤ 1
  let T := (H).filter fun v => f v = 0
  let S := lowPrefix g x c 1 ∪ U
  have hd1 : Disjoint (lowPrefix g x c 1) U := (low_prefix_disjoint g x c 1).mono_right (Finset.filter_subset _ _)
  have hd0 : Disjoint (lowPrefix g x c 0) T := (low_prefix_disjoint g x c 0).mono_right (Finset.filter_subset _ _)
  have h := weighted_pack (g:=g) (x:=x) (c:=c) K hK S
    (by
      intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · exact prefix_active g x c rc h
      · exact ⟨false,high_full g x c (Finset.mem_filter.mp h).1 false⟩)
    (by
      intro v hv
      exact (Finset.mem_union.mp hv).elim (fun h => (Finset.mem_filter.mp h).2)
        (fun h => (Finset.mem_filter.mp h).2))
  have eq : (S.filter fun v => f v = 0) = lowPrefix g x c 0 ∪ T := by
    ext v
    simp only [S,U,T,lowPrefix, Finset.mem_filter, Finset.mem_union, Nat.le_zero]
    constructor
    · rintro ⟨(⟨h,_⟩|⟨h,_⟩),hf⟩
      · exact Or.inl ⟨h,hf⟩
      · exact Or.inr ⟨h,hf⟩
    · rintro (⟨h,hf⟩|⟨h,hf⟩)
      · exact ⟨Or.inl ⟨h,by omega⟩,hf⟩
      · exact ⟨Or.inr ⟨h,by omega⟩,hf⟩
  rw [eq,Finset.card_union_of_disjoint hd0] at h
  change (lowPrefix g x c 1 ∪ U).card + _ ≤ _ at h
  rw [Finset.card_union_of_disjoint hd1] at h
  dsimp [U,T] at h
  omega

theorem low_marked_pack (all : Bool) {M : Finset (Rows G d)} (hM : M ⊆ H)
    (rc : Regular c) (J : Nat) (hJ : ∀ S, g.coherent S → g.sourced (M.image rowGroup) S → S.card ≤ J) :
    (lowPrefix g x c 0).card ≤ J + ∑ v ∈ M, (convertedSlots g x c all v).card := by
  apply marked_zero_bound J hJ (fun v h => prefix_active g x c rc h)
    (fun v h => high_full g x c (hM h)) ((low_prefix_disjoint g x c 0).symm.mono_left hM)
  · intro v hv
    have hh := (Finset.mem_filter.mp hv).2
    omega
  · intro v _
    exact converted_conflict_le g x c all v

end Counts

section Raw
variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (E : Fin 12 → Entry) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)
  (up down : Nat → Nat → Nat) (C : Nat)
  (child : BoundsProfile 12 rank (fun i j => C*up i j) (fun i j => C*down i j))
  (height : ∀ z, rank z ≤ 12)

local notation "A" => arena (d:=d) g
local notation "R" => (fun i => Entry.toRowSpec (E i))
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include child height

/- The high and low costs are shared by every accounting rule for residual tests. -/
theorem raw_gain_cost_of_residual (i j : Fin 12) (all : Bool) (hit : Rows G d → Nat)
    (charge : Bool → Nat → Nat → Nat)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (nested : LevelsNested A R) (start : gateRank A R X < i.val+1)
    (chk : ChargeBound up down (E i) (E j) charge)
    (hi : ∀ v ∈ highCandidates A X (R j),
      (hitSockets A X (paidSlots g X (R j) all) (R j) v).card ≤ hit v ∧ hit v < 3)
    (residualPrice : Rows G d → Nat)
    (residualBound : ∀ v ∈ guardCandidates A X (R j),
      (∑ w ∈ residual A X (paidSlots g X (R j) all) (R j) v,
        (downLeaf X Y (R i) (R j) w.1 w.2).card) ≤ C*residualPrice v) :
    let a := E i; let c := E j
    let H := highCandidates A X c.toRowSpec
    let B := guardCandidates A X c.toRowSpec
    let f := failCount A c.toRowSpec X
    (∀ v ∈ H, LocalFeasible up down a c (guardBit B v) (f v)) ∧
      (parentRises A R Y j).card ≤ C * (
        (∑ v ∈ lowCandidates A X c.toRowSpec, lowFee up c (f v)) +
        (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
        (∑ v ∈ B, residualPrice v)) := by
  classical
  let a := E i
  let c := E j
  let H := highCandidates A X c.toRowSpec
  let B := guardCandidates A X c.toRowSpec
  let f := failCount A c.toRowSpec X
  let P := paidSlots g X c.toRowSpec all
  have highCost {v : Rows G d} (hv : v ∈ H) :
      LocalFeasible up down a c (guardBit B v) (f v) ∧
        (∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) +
        (∑ b ∈ hitSockets A X P c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card) ≤
        C * charge (guardBit B v) (f v) (hit v) := by
    have old : ¬ rowWins A a.toRowSpec X v :=
      fun hw => start.not_ge (le_gateRank_of_wins A R X i ⟨v,hw⟩)
    have amt := high_row_price input up down C child height a c charge P v (hit v) ra ord chk old
      (Finset.mem_filter.mp hv).2 (hi v hv).1 (hi v hv).2
    have eq : decide (isGuard A c.toRowSpec X v) = guardBit B v := by
      simp [B,guardCandidates,guardBit]
    simpa only [eq] using amt
  refine ⟨fun v hv => (highCost hv).1,?_⟩
  have raw := gain_card A R X Y i j P (post_one rank input) ra rc ord nested start
    (fun _ _ hp => paid_high g X c.toRowSpec hp)
  apply raw.trans
  have hL : ∑ v ∈ lowCandidates A X c.toRowSpec, (lowLeaf A X Y c.toRowSpec v).card ≤
      ∑ v ∈ lowCandidates A X c.toRowSpec, C * lowFee up c (f v) :=
    Finset.sum_le_sum fun v hv => lowLeaf_price input up down C child height c v rc hv
  have hH := Finset.sum_le_sum (fun v hv => (highCost (v:=v) hv).2)
  have hB := Finset.sum_le_sum (s:=B) residualBound
  have ht := Nat.add_le_add (Nat.add_le_add hL hH) hB
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.mul_add, ← Nat.mul_add] at ht
  exact ht

/- Price every set in the single-flip cover. High fees depend on the chosen
representatives, and residual fees distinguish visits to grade-zero low rows. -/
theorem raw_ordinary_cost (i j : Fin 12) (all : Bool) (hit : Rows G d → Nat)
    (charge : Bool → Nat → Nat → Nat)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (nested : LevelsNested A R) (start : gateRank A R X < i.val+1)
    (chk : ChargeBound up down (E i) (E j) charge)
    (hi : ∀ v ∈ highCandidates A X (R j),
      (hitSockets A X (paidSlots g X (R j) all) (R j) v).card ≤ hit v ∧ hit v < 3) :
    let a := E i; let c := E j
    let H := highCandidates A X c.toRowSpec
    let B := guardCandidates A X c.toRowSpec
    let f := failCount A c.toRowSpec X
    let p := fun v => (paidSlots g X c.toRowSpec all v).card
    let cv := fun v => (convertedSlots g X c.toRowSpec all v).card
    let generic := tailFee down c.guard a.guard
    let converted := tailFee down c.guard (c.lo 0)
    (∀ v ∈ H, LocalFeasible up down a c (guardBit B v) (f v)) ∧
      (parentRises A R Y j).card ≤ C * (
        (∑ v ∈ lowCandidates A X c.toRowSpec, lowFee up c (f v)) +
        (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
        (∑ v ∈ B, ((f v - p v - cv v) * generic + cv v * converted))) := by
  classical
  let a := E i
  let c := E j
  let H := highCandidates A X c.toRowSpec
  let B := guardCandidates A X c.toRowSpec
  let f := failCount A c.toRowSpec X
  let P := paidSlots g X c.toRowSpec all
  let T := convertedSlots g X c.toRowSpec all
  let V := residual A X P c.toRowSpec
  let generic := tailFee down c.guard a.guard
  let converted := tailFee down c.guard (c.lo 0)
  have hExt (v : Rows G d) :
      (∑ p ∈ V v, (downLeaf X Y a.toRowSpec c.toRowSpec p.1 p.2).card) ≤
        C * ((f v - (P v).card - (T v).card) * generic + (T v).card * converted) := by
    let F := V v \ T v
    let val (p : Rows G d × Bool) := (downLeaf X Y a.toRowSpec c.toRowSpec p.1 p.2).card
    have sub : T v ⊆ V v := Finset.filter_subset _ _
    have split : (∑ p ∈ F, val p) + ∑ p ∈ T v, val p = ∑ p ∈ V v, val p := Finset.sum_sdiff sub
    have B1 : (∑ p ∈ F, val p) ≤ F.card * (C*generic) := by
      simpa using (Finset.sum_le_sum (s:=F) fun p _ =>
        downLeaf_generic input up down C child height a c p.1 p.2 ord)
    have B2 : (∑ p ∈ T v, val p) ≤ (T v).card * (C*converted) := by
      simpa using (Finset.sum_le_sum (s:=T v) fun p hp =>
        downLeaf_tail input up down C child height a c p.1 p.2 ord (c.lo 0) (converted_floor g X c.toRowSpec all v hp))
    have hF : F.card = f v - (P v).card - (T v).card := by
      rw [Finset.card_sdiff_of_subset sub, residual_count]
    rw [hF] at B1
    change (∑ p ∈ V v, val p) ≤ _
    rw [← split]
    apply (Nat.add_le_add B1 B2).trans
    rw [show C * ((f v - (P v).card - (T v).card) * generic + (T v).card * converted) =
      (f v - (P v).card - (T v).card) * (C * generic) + (T v).card * (C * converted) by
        rw [Nat.mul_add, Nat.mul_left_comm C, Nat.mul_left_comm C]]
  exact raw_gain_cost_of_residual g E rank input up down C child height i j all hit charge
    ra rc ord nested start chk hi _ (fun v _ => hExt v)

end Raw

end Lean2144209.Paired212

-- Source module: Paired144ClusterCost
namespace Lean2144209.Paired212

open Graph212 Transfer Numeric
open scoped Classical BigOperators

section Counts
variable {G d : Nat} [NeZero G] (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)

local notation "A" => arena (d:=d) g

/- Failed slots for a low head at or below a given grade. -/
noncomputable def convertedTier (all : Bool) (k : Nat) (v : Rows G d) :
    Finset (Rows G d × Bool) :=
  (residual A x (paidSlots g x c all) c v).filter fun p => p.1 ∈ lowPrefix g x c k

theorem convertedTier_zero (all : Bool) (v : Rows G d) :
    convertedTier g x c all 0 v = convertedSlots g x c all v := rfl

theorem convertedTier_mono_residual (all : Bool) (k : Nat) (v : Rows G d) :
    convertedTier g x c all k v ⊆ residual A x (paidSlots g x c all) c v :=
  Finset.filter_subset _ _

theorem convertedTier_mono (all : Bool) {k l : Nat} (kl : k ≤ l) (v : Rows G d) :
    convertedTier g x c all k v ⊆ convertedTier g x c all l v := by
  intro p hp
  obtain ⟨res,lp⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,bound⟩ := Finset.mem_filter.mp lp
  exact Finset.mem_filter.mpr ⟨res,Finset.mem_filter.mpr ⟨lo,bound.trans kl⟩⟩

theorem convertedTier_one_eq_zero (all : Bool) (qz : c.quota = 0) (v : Rows G d) :
    convertedTier g x c all 1 v = convertedTier g x c all 0 v := by
  apply Finset.Subset.antisymm _ (convertedTier_mono g x c all (Nat.zero_le _) v)
  intro p hp
  obtain ⟨res,l⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,_⟩ := Finset.mem_filter.mp l
  have q := (Finset.mem_filter.mp lo).2.1.1
  rw [qz] at q
  exact Finset.mem_filter.mpr ⟨res,Finset.mem_filter.mpr ⟨lo,q⟩⟩

theorem convertedTier_conflict_le (all : Bool) (k : Nat) (v : Rows G d) :
    ((lowPrefix g x c k).filter (Conflict A x c.guard v)).card ≤
      (convertedTier g x c all k v).card := by
  have sub : ((lowPrefix g x c k).filter (Conflict A x c.guard v)) ⊆
      (convertedTier g x c all k v).image Prod.fst := by
    intro w hw
    obtain ⟨hL,b,hb,act⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨(w,b),Finset.mem_filter.mpr ⟨?_,hL⟩,rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb,act⟩,?_⟩
    intro paid
    have hl := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.2
    exact hl (Finset.mem_filter.mp (paid_high g x c paid)).2
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem convertedTier_bound (all : Bool) (k : Nat) (v : Rows G d) :
    (convertedTier g x c all k v).card ≤ failCount A c x v - (paidSlots g x c all v).card := by
  rw [← residual_count]
  exact Finset.card_le_card (convertedTier_mono_residual g x c all k v)

theorem converted_positive_floor (all : Bool) (v : Rows G d) {p : Rows G d × Bool}
    (hp : p ∈ convertedTier g x c all 1 v \ convertedTier g x c all 0 v) :
    c.lower 1 ≤ x p.1 p.2 := by
  obtain ⟨tierOne,notZero⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨res,hL⟩ := Finset.mem_filter.mp tierOne
  obtain ⟨lo,grade⟩ := Finset.mem_filter.mp hL
  have positive : ¬ failCount A c x p.1 ≤ 0 := fun hz => notZero (Finset.mem_filter.mpr
    ⟨res,Finset.mem_filter.mpr ⟨lo,hz⟩⟩)
  have exactGrade : failCount A c x p.1 = 1 := by omega
  rw [← exactGrade]
  exact low_at_least_target g x c lo (Finset.mem_filter.mp (Finset.mem_sdiff.mp res).1).2

end Counts

section Raw
variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (E : Fin 12 → Entry) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)
  (up down : Nat → Nat → Nat) (C : Nat)
  (child : BoundsProfile 12 rank (fun i j => C*up i j) (fun i j => C*down i j))
  (height : ∀ z, rank z ≤ 12)

local notation "A" => arena (d:=d) g
local notation "R" => (fun i => Entry.toRowSpec (E i))
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include child height

/- Grade-zero and grade-one residual heads use their own downward prices. -/
theorem raw_cluster_cost (i j : Fin 12) (hit : Rows G d → Nat)
    (charge : Bool → Nat → Nat → Nat)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (nested : LevelsNested A R) (start : gateRank A R X < i.val+1)
    (chk : ChargeBound up down (E i) (E j) charge)
    (hi : ∀ v ∈ highCandidates A X (R j),
      (hitSockets A X (paidSlots g X (R j) true) (R j) v).card ≤ hit v ∧ hit v < 3) :
    let a := E i; let c := E j
    let H := highCandidates A X c.toRowSpec
    let B := guardCandidates A X c.toRowSpec
    let f := failCount A c.toRowSpec X
    let p := fun v => (paidSlots g X c.toRowSpec true v).card
    let e := fun k v => (convertedTier g X c.toRowSpec true k v).card
    let ext := tailFee down c.guard a.guard
    let conv := fun k => tailFee down c.guard (c.lo k)
    (∀ v ∈ H, LocalFeasible up down a c (guardBit B v) (f v)) ∧
      (parentRises A R Y j).card ≤ C * (
        (∑ v ∈ lowCandidates A X c.toRowSpec, lowFee up c (f v)) +
        (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
        (∑ v ∈ B, ((f v - p v - e 1 v)*ext + (e 1 v-e 0 v)*conv 1 + e 0 v*conv 0))) := by
  classical
  let a := E i
  let c := E j
  let p := paidSlots g X c.toRowSpec true
  let T := convertedTier g X c.toRowSpec true
  let V := residual A X p c.toRowSpec
  let val (s : Rows G d × Bool) := (downLeaf X Y a.toRowSpec c.toRowSpec s.1 s.2).card
  let ext := tailFee down c.guard a.guard
  let fee := fun k => tailFee down c.guard (c.lo k)
  have bill (v : Rows G d) : (∑ s ∈ V v, val s) ≤ C * (
      (failCount A c.toRowSpec X v - (p v).card - (T 1 v).card)*ext +
        ((T 1 v).card - (T 0 v).card)*fee 1 + (T 0 v).card*fee 0) := by
    let F := V v \ T 1 v
    let M := T 1 v \ T 0 v
    have inc₁ : T 1 v ⊆ V v := convertedTier_mono_residual g X c.toRowSpec true 1 v
    have inc₀ : T 0 v ⊆ T 1 v := convertedTier_mono g X c.toRowSpec true (by decide) v
    have outer : (∑ s ∈ F, val s) + (∑ s ∈ T 1 v, val s) = ∑ s ∈ V v, val s :=
      Finset.sum_sdiff inc₁
    have inner : (∑ s ∈ M, val s) + (∑ s ∈ T 0 v, val s) = ∑ s ∈ T 1 v, val s :=
      Finset.sum_sdiff inc₀
    have e₁ : F.card = failCount A c.toRowSpec X v - (p v).card - (T 1 v).card := by
      rw [Finset.card_sdiff_of_subset inc₁, residual_count]
    have e₂ : M.card = (T 1 v).card - (T 0 v).card := Finset.card_sdiff_of_subset inc₀
    have outerBound : (∑ s ∈ F, val s) ≤ F.card * (C*ext) := by
      simpa using (Finset.sum_le_sum (s:=F) fun s _ =>
        downLeaf_generic input up down C child height a c s.1 s.2 ord)
    have innerBound : (∑ s ∈ M, val s) ≤ M.card * (C*fee 1) := by
      simpa using (Finset.sum_le_sum (s:=M) fun s hs =>
        downLeaf_tail input up down C child height a c s.1 s.2 ord (c.lo 1)
          (converted_positive_floor g X c.toRowSpec true v hs))
    have zeroBound : (∑ s ∈ T 0 v, val s) ≤ (T 0 v).card * (C*fee 0) := by
      simpa using (Finset.sum_le_sum (s:=T 0 v) fun s hs =>
        downLeaf_tail input up down C child height a c s.1 s.2 ord (c.lo 0)
          (converted_floor g X c.toRowSpec true v hs))
    rw [← outer, ← inner]
    rw [e₁] at outerBound
    rw [e₂] at innerBound
    apply (Nat.add_le_add outerBound (Nat.add_le_add innerBound zeroBound)).trans
    let a := failCount A c.toRowSpec X v - (p v).card - (T 1 v).card
    let b := (T 1 v).card - (T 0 v).card
    let z := (T 0 v).card
    change a*(C*ext) + (b*(C*fee 1) + z*(C*fee 0)) ≤
      C * (a*ext + b*fee 1 + z*fee 0)
    rw [Nat.mul_add C (a*ext + b*fee 1) (z*fee 0),
      Nat.mul_add C (a*ext) (b*fee 1)]
    apply le_of_eq
    ac_rfl
  exact raw_gain_cost_of_residual g E rank input up down C child height i j true hit charge
    ra rc ord nested start chk hi _ (fun v _ => bill v)

end Raw
end Lean2144209.Paired212

-- Source module: Paired144JointMarked
namespace Lean2144209.Paired212
open Graph212
open scoped Classical BigOperators

/- Markers reserve the same two colors. A positive-grade vertex can spend its
only outgoing failure on a marker, in which case it is a sink among low rows
and can take the spare color. A forward failure into a positive-grade row
costs one removed row, and a forward failure into a zero-grade row costs one
copy. -/
theorem marked_joint_pack {G d : Nat} [NeZero G] {g : Signed G}
    {x : Rows G d → Bool → Nat} {c : RowSpec} {S M : Finset (Rows G d)} (K J : Nat)
    (hK : ∀ U, g.coherent U → U.card ≤ K)
    (hJ : ∀ U, g.coherent U → g.sourced (M.image rowGroup) U → U.card ≤ J)
    (dis : Disjoint M S)
    (low : ∀ v ∈ S, active x c.guard v)
    (markers : ∀ v ∈ M, full x c.guard v)
    (grade : ∀ v ∈ S, failCount (arena g) c x v ≤ 1)
    (price : Rows G d → Nat)
    (priceBound : ∀ v ∈ M, (S.filter (Conflict (arena g) x c.guard v)).card ≤ price v) :
    S.card + (S.filter (fun v => failCount (arena g) c x v = 0)).card ≤
      K + 2*J + ∑ v ∈ M, price v := by
  classical
  let A := arena (d:=d) g
  let R := Conflict A x c.guard
  let Bad := M.biUnion (fun v => S.filter (R v))
  let Z := S.filter (fun v => failCount A c x v = 0)
  let Removed := Bad \ Z
  let S' := S \ Removed
  let P := S' \ Z
  let Q := P.filter (fun v => ∃ m ∈ M, R v m)
  let Free := P \ Q
  let Fixed := Z ∪ Q
  let Double := Z \ Bad
  let sinkColors (v : Rows G d) : Finset (Fin 3) := if v ∈ Double then {0,1} else {2}
  have hBad : Bad ⊆ S := fun v hv => by
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp h).1
  have hZ : Z ⊆ S := Finset.filter_subset _ _
  have noRemoveZ : Disjoint Removed Z := Finset.disjoint_left.mpr fun _ hr hz => (Finset.mem_sdiff.mp hr).2 hz
  have removeSub : Removed ⊆ S := Finset.sdiff_subset.trans hBad
  have hZS' : Z ⊆ S' := fun v hv => Finset.mem_sdiff.mpr ⟨hZ hv, fun hr => Finset.disjoint_left.mp noRemoveZ hr hv⟩
  have hS' : S' ⊆ S := Finset.sdiff_subset
  have hP : P ⊆ S' := Finset.sdiff_subset
  have hQ : Q ⊆ P := Finset.filter_subset _ _
  have hFree : Free ⊆ P := Finset.sdiff_subset
  have disjoint : Disjoint Free Fixed := by
    rw [Finset.disjoint_left]
    intro v hv hh
    have h := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp hh with hz|hq
    · exact (Finset.mem_sdiff.mp h.1).2 hz
    · exact h.2 hq
  have allRows : Free ∪ Fixed = S' := by
    ext v
    simp only [Free,Fixed,P,Q,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro (h|h|h)
      · exact h.1.1
      · exact hZS' h
      · exact h.1.1
    · intro h
      by_cases hz : v ∈ Z
      · exact Or.inr (Or.inl hz)
      · by_cases hq : ∃ m ∈ M, R v m
        · exact Or.inr (Or.inr ⟨⟨h,hz⟩,hq⟩)
        · exact Or.inl ⟨⟨h,hz⟩,fun hx => hq hx.2⟩
  obtain ⟨color,hColFree,hColFixed⟩ := exists_three_coloring R Free Fixed (conflict_irrefl A x c.guard)
    disjoint (fun v hv => by
      rw [allRows]
      exact (conflict_out_le A x c S' v).trans (grade v (hS' (hP (hFree hv)))))
    sinkColors (fun v _ => by by_cases h : v ∈ Double <;> simp [sinkColors,h])
  have sink (v : Rows G d) (hv : v ∈ Fixed) (w : Rows G d) (hw : w ∈ S') : ¬R v w := by
    rcases Finset.mem_union.mp hv with hz|hq
    · exact conflict_zero (Finset.mem_filter.mp hz).2 w
    · obtain ⟨_,m,hm,har⟩ := Finset.mem_filter.mp hq
      intro hvw
      have hmw : m ≠ w := by rintro rfl; exact Finset.disjoint_left.mp dis hm (hS' hw)
      have bd := conflict_out_le A x c ({m,w} : Finset (Rows G d)) v
      rw [show ({m,w} : Finset (Rows G d)).filter (R v) = {m,w} by
        ext s
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
        exact ⟨And.left,fun h => ⟨h,h.elim (fun he => he.symm ▸ har) (fun he => he.symm ▸ hvw)⟩⟩] at bd
      have hp : ({m,w} : Finset (Rows G d)).card = 2 := Finset.card_pair hmw
      have hd := grade v (hS' (hP (hQ hq)))
      change failCount A c x v ≤ 1 at hd
      omega
  let use (v : Rows G d) : Finset (Fin 3) := if v ∈ Free then {color v} else sinkColors v
  let One (i : Fin 3) := S'.filter (fun v => i ∈ use v)
  have memClass {i : Fin 3} {v : Rows G d} (hv : v ∈ One i) : v ∈ S' ∧ i ∈ use v := Finset.mem_filter.mp hv
  have indColor (i : Fin 3) : ∀ v ∈ One i, ∀ w ∈ One i, v ≠ w → ¬ R v w := by
    intro v hv w hw _ har
    obtain ⟨hs,hu⟩ := memClass hv
    obtain ⟨ht,hv'⟩ := memClass hw
    have vcover : v ∈ Free ∨ v ∈ Fixed := Finset.mem_union.mp (allRows.symm ▸ hs)
    have wcover : w ∈ Free ∨ w ∈ Fixed := Finset.mem_union.mp (allRows.symm ▸ ht)
    rcases vcover with vf|vb
    · have vi : i = color v := by simpa [use,vf] using hu
      rcases wcover with wf|wb
      · have wi : i = color w := by simpa [use,wf] using hv'
        exact hColFree v vf w wf har (vi.symm.trans wi)
      · have nw : w ∉ Free := fun hf => Finset.disjoint_left.mp disjoint hf wb
        have hi : color v ∈ sinkColors w := by simpa [use,nw,vi] using hv'
        exact hColFixed v vf w wb har hi
    · exact sink v vb w ht har
  have cohere (i : Fin 3) := coherent_rows (g:=g)
    (fun _ hv => low _ (hS' (memClass hv).1)) (indColor i)
  have boundK (i : Fin 3) : (One i).card ≤ K := (cohere i).1 ▸ hK _ (cohere i).2
  have boundJ {i : Fin 3} (hi : i ≠ 2) : (One i).card ≤ J := by
    have sep : ∀ m ∈ M, ∀ v ∈ One i, ¬ R m v ∧ ¬ R v m := by
      intro m hm v hv
      obtain ⟨hs,hu⟩ := memClass hv
      by_cases vf : v ∈ Free
      · have hp := hFree vf
        have hnz := (Finset.mem_sdiff.mp hp).2
        have nhq := (Finset.mem_sdiff.mp vf).2
        refine ⟨fun hr => (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mpr ⟨?_,hnz⟩), ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_filter.mpr ⟨hS' hs,hr⟩⟩
        · exact fun hr => nhq (Finset.mem_filter.mpr ⟨hp,m,hm,hr⟩)
      · have doub : v ∈ Double := by
          by_contra hd
          have he : i = 2 := by simpa [use,vf,sinkColors,hd] using hu
          exact hi he
        obtain ⟨hvz,hnb⟩ := Finset.mem_sdiff.mp doub
        exact ⟨fun hr => hnb (Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_filter.mpr ⟨hS' hs,hr⟩⟩),
          conflict_zero (Finset.mem_filter.mp hvz).2 m⟩
    have src := sourced_rows (g:=g) (fun _ hv => low _ (hS' (memClass hv).1)) markers
      (dis.mono_right (fun _ hv => hS' (memClass hv).1)) sep
    exact (cohere i).1 ▸ hJ _ (cohere i).2 src
  have usedSize (v : Rows G d) (hv : v ∈ S') : (use v).card = 1 + (if v ∈ Double then 1 else 0) := by
    by_cases hd : v ∈ Double
    · have hvf : v ∉ Free := fun hf => (Finset.mem_sdiff.mp (hFree hf)).2 (Finset.mem_sdiff.mp hd).1
      simp [use,hvf,sinkColors,hd]
    · by_cases hvf : v ∈ Free <;> simp [use,hvf,sinkColors,hd]
  have doubleSub : Double ⊆ S' := Finset.sdiff_subset.trans hZS'
  have pairCount : ∑ i : Fin 3, (One i).card = S'.card + Double.card := by
    calc
      _ = ∑ v ∈ S', (use v).card := by
        simp only [One, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        rw [Finset.sum_congr rfl usedSize,Finset.sum_add_distrib,←Finset.sum_filter]
        have eq : (S'.filter (fun v => v ∈ Double)) = Double := by
          ext v
          exact Finset.mem_filter.trans ⟨And.right,fun hv => ⟨doubleSub hv,hv⟩⟩
        simp [eq]
  have whole : S'.card + Double.card ≤ K+2*J := by
    have eu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    rw [←pairCount,eu]
    simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),Finset.sum_singleton]
    have b0 := boundJ (i:=0) (by decide)
    have b1 := boundJ (i:=1) (by decide)
    have b2 := boundK 2
    omega
  have cover : Bad.card ≤ ∑ v ∈ M, price v := Finset.card_biUnion_le.trans (Finset.sum_le_sum priceBound)
  have retained : S'.card = S.card-Removed.card := Finset.card_sdiff_of_subset removeSub
  have dup : Double.card = Z.card-(Bad ∩ Z).card := by rw [Finset.card_sdiff, Finset.inter_comm]
  have splitBad : Removed.card + (Bad ∩ Z).card = Bad.card := Finset.card_sdiff_add_card_inter _ _
  have hRm := Finset.card_le_card removeSub
  have hZB : (Bad ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
  change S.card + Z.card ≤ _
  omega

end Lean2144209.Paired212

-- Source module: Numeric144ClusterRefined
namespace Lean2144209.Numeric212.Refined
open Numeric

theorem mem_headOptions {p : PairedFees} {h : ClusterHead} (hh : h.Fits p) :
    h ∈ headOptions p h.code := by
  rcases h with ⟨code,d,e0,e1⟩
  have hq : d ≤ p.q + 1 := hh.2.1
  have h0 : e0 ≤ e1 := hh.2.2.1
  have h1 : e1 ≤ d := hh.2.2.2.1.trans (Nat.sub_le _ _)
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨e0,List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
  exact ⟨e1,List.mem_range.mpr (by omega),if_pos hh⟩

theorem mem_combinations {α β : Type} (f : α → β) (options : β → List α)
    (xs : List α) (hh : ∀ x ∈ xs, x ∈ options (f x)) :
    xs ∈ combinations (xs.map (options ∘ f)) := by
  induction xs with
  | nil => simp [combinations]
  | cons x xs ih =>
    simp only [List.map_cons,combinations,List.mem_flatMap]
    exact ⟨x,hh x (by simp),List.mem_map.mpr ⟨xs,ih (fun v hv => hh v (by simp [hv])),rfl⟩⟩

theorem mem_clusterOptions (p : PairedFees) (groups : List (List ClusterHead))
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p) :
    groups ∈ clusterOptions p (groups.map (List.map ClusterHead.code)) := by
  unfold clusterOptions
  rw [List.map_map]
  exact mem_combinations _ _ _ (fun group hg => by
    simpa only [List.map_map] using
      mem_combinations ClusterHead.code (headOptions p) group (fun h hh => mem_headOptions (fit group hg h hh)))

theorem le_foldl_min {α : Type} (xs : List α) (f : α → Nat) (b z : Nat)
    (hb : z ≤ b) (hf : ∀ x ∈ xs, z ≤ f x) :
    z ≤ xs.foldl (fun b x => min b (f x)) b := by
  induction xs generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih _ (le_min hb (hf x (by simp))) (fun y hy => hf y (by simp [hy]))

theorem clusterOK_bound (p : PairedFees) (convOne bound : Nat) (hc : clusterOK p convOne bound = true)
    (groups : List (List ClusterHead)) (z t : Nat)
    (shape : groups.map (List.map ClusterHead.code) ∈ ([] : List (List Nat)) :: clusterShapes p.q)
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p)
    (zero : z + zeroHeads groups ≤ p.K)
    (one : p.q = 1 → t + z + zeroHeads groups + oneHeads groups ≤ 3*p.K)
    (marked : ∀ m ∈ markCosts groups, z ≤ p.cap m.1 + m.2)
    (markedOne : p.q = 1 → ∀ m ∈ markOneCosts groups, t+z ≤ p.K + 2*p.cap m.1 + m.2)
    (hq : p.q ≤ 1) :
    (groups.flatten.map (highCost p convOne)).sum +
      (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ bound := by
  have h := List.all_eq_true.mp hc _ shape
  have checked := of_decide_eq_true (List.all_eq_true.mp h groups (mem_clusterOptions p groups fit))
  have hz : z ≤ zeroCap p groups := le_foldl_min _ _ _ _ (by omega) marked
  have low := le_maxN (lowCost p groups) (show z < zeroCap p groups+1 by omega)
  have hLow : (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ lowCost p groups z := by
    by_cases he : p.q = 0
    · simp [lowCost,he]
    · have ho : p.q = 1 := by omega
      have hBudget : t+z ≤ jointCap p groups :=
        le_foldl_min _ _ _ _ (by have := one ho; omega) (markedOne ho)
      simp only [lowCost, he, if_false]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  exact (Nat.add_le_add_left (hLow.trans low) _).trans checked

end Lean2144209.Numeric212.Refined

-- Source module: Paired144TierAggregate
/-! Summation by parts turns cumulative population bounds into fee bounds. -/
namespace Lean2144209.Paired212
open scoped BigOperators

section Aggregation
variable {V : Type*}

def tierWeight (lo : Nat → Nat) (r : Nat) : Nat := lo r-lo (r+1)

def tierPopulation (S : Finset V) (grade : V → Nat) (r : Nat) : Nat :=
  (S.filter (fun v => grade v ≤ r)).card

theorem telescope_weights (lo : Nat → Nat) (q d : Nat) (hd : d ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hzero : lo (q+1) = 0) :
    (∑ r ∈ Finset.range (q+1), if d ≤ r then tierWeight lo r else 0) = lo d := by
  rw [←Finset.sum_filter]
  have hf : ((Finset.range (q+1)).filter (fun r => d ≤ r)) = Finset.Ico d (q+1) := by
    ext r
    simp [and_comm]
  rw [hf]
  have he : (∑ i ∈ Finset.Ico d (q+1), (tierWeight lo i : Int)) =
      ∑ i ∈ Finset.Ico d (q+1), ((-((lo (i+1) : Nat) : Int)) - (-(lo i : Int))) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold tierWeight
    rw [Int.ofNat_sub (hmono i (by have := (Finset.mem_Ico.mp hi).2; omega))]
    omega
  have htel := Finset.sum_Ico_sub (fun i => -(lo i : Int)) (show d ≤ q+1 by omega)
  rw [htel, hzero] at he
  have he' : (∑ i ∈ Finset.Ico d (q+1), (tierWeight lo i : Int)) = (lo d : Int) := by
    simpa using he
  exact_mod_cast he'

theorem tier_cost (S : Finset V) (grade : V → Nat) (q : Nat) (lo : Nat → Nat)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hzero : lo (q+1) = 0) :
    (∑ v ∈ S, lo (grade v)) =
      ∑ r ∈ Finset.range (q+1), tierPopulation S grade r * tierWeight lo r := by
  calc
    _ = ∑ v ∈ S, ∑ r ∈ Finset.range (q+1), if grade v ≤ r then tierWeight lo r else 0 :=
      Finset.sum_congr rfl fun v hv => (telescope_weights lo q (grade v) (hgrade v hv) hmono hzero).symm
    _ = ∑ r ∈ Finset.range (q+1), ∑ v ∈ S, if grade v ≤ r then tierWeight lo r else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [←Finset.sum_filter]
      simp [tierPopulation]

theorem split_first (q : Nat) (f : Nat → Nat) :
    (∑ r ∈ Finset.range (q+1), f r) = f 0 + ∑ r ∈ Finset.Ico 1 (q+1), f r := by
  have h : Finset.range (q+1) = insert 0 (Finset.Ico 1 (q+1)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_insert (by simp)]

theorem split_second (q : Nat) (hq : 1 ≤ q) (f : Nat → Nat) :
    (∑ r ∈ Finset.range (q+1), f r) =
      f 0 + f 1 + ∑ r ∈ Finset.Ico 2 (q+1), f r := by
  have h : Finset.Ico 1 (q+1) = insert 1 (Finset.Ico 2 (q+1)) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [split_first, h, Finset.sum_insert (by simp), Nat.add_assoc]

theorem guarded_fee_split (r e ext conv : Nat) (he : e ≤ r) (hc : conv ≤ ext) :
    (r-e)*ext + e*conv + e*(ext-conv) = r*ext := by
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hc, ← Nat.add_mul,
    Nat.sub_add_cancel he]

theorem marked_positive (S H G : Finset V) (grade : V → Nat) (q K J ext conv : Nat)
    (lo : Nat → Nat) (res rep high : V → Nat) (save : Nat → V → Nat)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hz : lo (q+1) = 0)
    (hcap : ∀ t, 1 ≤ t → t ≤ q →
      tierPopulation S grade t + ∑ v∈H, save t v ≤ (2*t+1)*K)
    (he : ∀ v∈G, rep v ≤ res v)
    (hjoint : ∀ v∈G, tierPopulation S grade 0 ≤ J+rep v)
    (hc : conv ≤ ext) :
    (((∑ v∈S, lo (grade v)) + ∑ v∈H, high v) +
      ∑ v∈G, ((res v-rep v)*ext+rep v*conv) : Nat) +
      ((∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, save r v)*tierWeight lo r) +
        G.card*(tierPopulation S grade 0-J)*(ext-conv)) ≤
      (((∑ v∈H, high v) + ∑ v∈G, res v*ext) +
        tierPopulation S grade 0 * tierWeight lo 0) +
        ∑ r ∈ Finset.Ico 1 (q+1), ((2*r+1)*K)*tierWeight lo r := by
  have hl : (∑ v∈S, lo (grade v)) +
      (∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, save r v)*tierWeight lo r) ≤
      tierPopulation S grade 0 * tierWeight lo 0 +
        ∑ r ∈ Finset.Ico 1 (q+1), ((2*r+1)*K)*tierWeight lo r := by
    rw [tier_cost S grade q lo hgrade hmono hz, split_first]
    rw [Nat.add_assoc, ←Finset.sum_add_distrib]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hr1, hrq⟩ := Finset.mem_Ico.mp hr
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (hcap r hr1 (by omega))
  have hg : (∑ v∈G, ((res v-rep v)*ext+rep v*conv)) +
      G.card*(tierPopulation S grade 0-J)*(ext-conv) ≤ ∑ v∈G, res v*ext := by
    have hLower : G.card*(tierPopulation S grade 0-J)*(ext-conv) ≤
        ∑ v∈G, rep v*(ext-conv) := by
      have hconst : (∑ _ ∈ G, (tierPopulation S grade 0-J)*(ext-conv)) =
          G.card*(tierPopulation S grade 0-J)*(ext-conv) := by
        simp [Nat.mul_assoc]
      rw [←hconst]
      apply Finset.sum_le_sum
      intro v hv
      apply Nat.mul_le_mul_right
      have := hjoint v hv
      omega
    apply (Nat.add_le_add_left hLower _).trans
    rw [←Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl (fun v hv => guarded_fee_split _ _ _ _ (he v hv) hc))
  omega

/- The marked estimate when at least one high row is present. The expression is
signed because each marked row saves low population from the capacity budget. -/
theorem marked_tier_bill (S H G : Finset V) (grade : V → Nat) (q K J ext conv : Nat)
    (lo : Nat → Nat) (res rep high : V → Nat) (save : Nat → V → Nat)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hz : lo (q+1) = 0)
    (hcap : ∀ t, 1 ≤ t → t ≤ q →
      tierPopulation S grade t + ∑ v∈H, save t v ≤ (2*t+1)*K)
    (he : ∀ v∈G, rep v ≤ res v)
    (hjoint : ∀ v∈G, tierPopulation S grade 0 ≤ J+rep v)
    (hc : conv ≤ ext) :
    (((∑ v∈S, lo (grade v)) + ∑ v∈H, high v) +
      ∑ v∈G, ((res v-rep v)*ext+rep v*conv) : Nat) ≤
      (↑(∑ v∈H, high v) : Int) + ↑(∑ v∈G, res v*ext) +
      (tierPopulation S grade 0 * tierWeight lo 0 : Nat) +
      (∑ r ∈ Finset.Ico 1 (q+1), (((2*r+1)*K : Nat) : Int) * (tierWeight lo r : Int)) -
      (∑ v∈H, ∑ r ∈ Finset.Ico 1 (q+1), (save r v : Int) * (tierWeight lo r : Int)) -
      (G.card*(tierPopulation S grade 0-J)*(ext-conv) : Nat) := by
  have hp := marked_positive S H G grade q K J ext conv lo res rep high save
    hgrade hmono hz hcap he hjoint hc
  have hp' :
      (↑((((∑ v∈S, lo (grade v)) + ∑ v∈H, high v) +
        ∑ v∈G, ((res v-rep v)*ext+rep v*conv)) +
        ((∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, save r v)*tierWeight lo r) +
          G.card*(tierPopulation S grade 0-J)*(ext-conv))) : Int) ≤
      ↑((((∑ v∈H, high v) + ∑ v∈G, res v*ext) +
        tierPopulation S grade 0 * tierWeight lo 0) +
        ∑ r ∈ Finset.Ico 1 (q+1), ((2*r+1)*K)*tierWeight lo r) := Int.ofNat_le.mpr hp
  push_cast at hp' ⊢
  have hsum :
      (∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, (save r v : Int))*(tierWeight lo r : Int)) =
      (∑ v∈H, ∑ r ∈ Finset.Ico 1 (q+1), (save r v : Int) * (tierWeight lo r : Int)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum] at hp'
  omega

/- The two lowest cumulative tiers share the three-color budget when there
are no marked rows. -/
theorem empty_tier_bill (S : Finset V) (grade : V → Nat) (q K : Nat) (lo : Nat → Nat)
    (hq : 1 ≤ q)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hz : lo (q+1) = 0)
    (hcap : ∀ r ≤ q, tierPopulation S grade r ≤ (2*r+1)*K)
    (hjoint : tierPopulation S grade 0 + tierPopulation S grade 1 ≤ 3*K) :
    (∑ v∈S, lo (grade v)) ≤
      (∑ r ∈ Finset.range (q+1), ((2*r+1)*K)*tierWeight lo r) -
        K*min (tierWeight lo 0) (tierWeight lo 1) := by
  let A := tierPopulation S grade 0
  let B := tierPopulation S grade 1
  let w := tierWeight lo 0
  let u := tierWeight lo 1
  have hA : A ≤ K := by simpa [A] using hcap 0 (Nat.zero_le _)
  have hB : B ≤ 3*K := by simpa [B] using hcap 1 hq
  have hAB : K ≤ (K-A)+(3*K-B) := by
    change A+B ≤ 3*K at hjoint
    omega
  have hweights : A*w+B*u + K*min w u ≤ K*w+(3*K)*u := by
    calc
      _ ≤ A*w+B*u + (((K-A)+(3*K-B))*min w u) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hAB) _
      _ = A*w+B*u + ((K-A)*min w u+(3*K-B)*min w u) := by rw [Nat.add_mul]
      _ ≤ A*w+B*u + ((K-A)*w+(3*K-B)*u) :=
        Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left w u))
          (Nat.mul_le_mul_left _ (min_le_right w u))) _
      _ = (A+(K-A))*w + (B+(3*K-B))*u := by simp [Nat.add_mul]; ac_rfl
      _ = _ := by rw [Nat.add_sub_of_le hA, Nat.add_sub_of_le hB]
  rw [tier_cost S grade q lo hgrade hmono hz]
  rw [split_second q hq,split_second q hq]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.mul_one]
  change A*w+B*u + _ ≤ K*w+(3*K)*u + _ - K*min w u
  have ht : (∑ r ∈ Finset.Ico 2 (q+1), tierPopulation S grade r * tierWeight lo r) ≤
      ∑ r ∈ Finset.Ico 2 (q+1), ((2*r+1)*K)*tierWeight lo r := by
    apply Finset.sum_le_sum
    intro r hr
    exact Nat.mul_le_mul_right _ (hcap r (by have := (Finset.mem_Ico.mp hr).2; omega))
  omega

end Aggregation
end Lean2144209.Paired212

-- Source module: Numeric144PairedData
namespace Lean2144209.Numeric212

end Lean2144209.Numeric212

-- Source module: Paired144ClusterGainRefined
namespace Lean2144209.Paired212
open Numeric Numeric212 Graph212 Transfer
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

section Lift

variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (t : Nat) (i j : Fin 12) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)

local notation "A" => arena (d:=d) g
local notation "E" => entries t
local notation "R" => (fun i => Entry.toRowSpec (entries t i))
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
local notation "U" => up t
local notation "D" => down t

noncomputable def refinedClusterHead (code : Rows G d → Nat) (v : Rows G d) : Refined.ClusterHead :=
  let d := failCount A (R j) X v
  ⟨code v, d,
    if headGuard (code v) then (convertedTier g X (R j) true 0 v).card else d - headDegree (code v),
    if headGuard (code v) then (convertedTier g X (R j) true 1 v).card else d - headDegree (code v)⟩

/- The cluster certificate is used via a physical row presentation of its
bounded table of high-row configurations. -/
theorem refined_cluster_gain_count (C : Nat) (child : BoundsProfile 12 rank (fun i j => C*U i j) (fun i j => C*D i j))
    (height : ∀ z, rank z ≤ 12) (ordered : OrderedEntries (R i) (R j))
    (weak : Regular (R i)) (strong : Regular (R j)) (nested : LevelsNested A R)
    (start : gateRank A R X < i.val+1) (hq : (E j).quota ≤ 1)
    (hK : ∀ S, g.coherent S → S.card ≤ pack t)
    {fee : Bool → Nat → Nat → Option Nat} (chk_fee : highChargeOK t i j fee = true)
    (lowMono : lowFee U (E j) 1 ≤ lowFee U (E j) 0)
    (hSrc : ∀ (M : Finset (ZMod G)) S, M.card ≤ 3 → g.coherent S → g.sourced M S →
      S.card ≤ (pairedFees t i j fee).cap M.card)
    {amount : Nat} (chk : Refined.clusterOK (pairedFees t i j fee) (Refined.convertedOneFee t j) amount = true)
    (blocks : List (List (Rows G d))) (code : Rows G d → Nat)
    (apart : blocks.Pairwise (fun a b => ∀ v ∈ a, ∀ w ∈ b, rowGroup v ≠ rowGroup w))
    (listed : blocks.flatten.Perm (highCandidates A X (R j)).toList)
    (shape : blocks.map (List.map code) ∈ ([] : List (List Nat)) :: clusterShapes (E j).quota)
    (code_correct : ∀ v ∈ highCandidates A X (R j),
      headGuard (code v) = guardBit (guardCandidates A X (R j)) v ∧
      headDegree (code v) = (paidSlots g X (R j) true v).card ∧
      (hitSockets A X (paidSlots g X (R j) true) (R j) v).card ≤ headHits (code v)) :
    (parentRises A R Y j).card ≤ C*amount := by
  classical
  let q := (E j).quota
  let H := highCandidates A X (R j)
  let B := guardCandidates A X (R j)
  let L := lowCandidates A X (R j)
  let P := fun r => lowPrefix g X (R j) r
  let f := failCount A (R j) X
  let T := fun v => (convertedTier g X (R j) true 0 v).card
  let T1 := fun v => (convertedTier g X (R j) true 1 v).card
  let conv1 := Refined.convertedOneFee t j
  let o := fun v => (paidSlots g X (R j) true v).card
  let fees := pairedFees t i j fee
  let mk := refinedClusterHead g t j rank input code
  let groups := blocks.map (List.map mk)
  let charge := fun b d h => (fee b d h).getD 0
  let hit := fun v => headHits (code v)
  have hB : B ⊆ H := guard_subset_high g X (R j) strong
  have raw := raw_cluster_cost g E rank input U D C child height i j hit charge weak strong ordered
    nested start (highChargeOK_plain chk_fee) (fun v hv => ⟨(code_correct v hv).2.2, Nat.mod_lt _ (by decide)⟩)
  have lower01 (v : Rows G d) : T v ≤ T1 v :=
    Finset.card_le_card (convertedTier_mono g X (R j) true (by decide : (0 : Nat) ≤ 1) v)
  have res1 (v : Rows G d) : T1 v ≤ f v-o v := convertedTier_bound g X (R j) true 1 v
  have he (v : Rows G d) (hv : v ∈ H) : T v ≤ (mk v).converted := by
    unfold mk refinedClusterHead
    simp only
    split
    · exact le_rfl
    · rw [(code_correct v hv).2.1]
      exact (lower01 v).trans (res1 v)
  have he1 (v : Rows G d) (hv : v ∈ H) : T1 v ≤ (mk v).convertedOne := by
    unfold mk refinedClusterHead
    simp only
    split
    · exact le_rfl
    · rw [(code_correct v hv).2.1]
      exact res1 v
  have flat : groups.flatten = blocks.flatten.map mk := by simp [groups, ← List.map_flatten]
  have perm : groups.flatten.Perm (H.toList.map mk) := by rw [flat]; exact listed.map mk
  have fit : ∀ g0 ∈ groups, ∀ h ∈ g0, h.Fits fees := by
    intro grp hgrp h hh
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hgrp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
    have hH : v ∈ H := by
      apply Finset.mem_toList.mp
      exact listed.subset (List.mem_flatten.mpr ⟨b,hb,hv⟩)
    obtain ⟨gb,deg,_⟩ := code_correct v hH
    have count := high_grade g X (R j) hH
    change f v ≤ q + (if v ∈ B then 1 else 0) at count
    have dBound : f v ≤ q+1 := by split at count <;> omega
    have supported := raw.1 v hH
    have some := highChargeOK_present chk_fee (b:=headGuard (code v)) dBound
      (show hit v < 3 from Nat.mod_lt _ (by decide)) (by simpa only [gb] using supported)
    refine ⟨(by simpa [mk,refinedClusterHead,deg] using paid_card_le_fail g X (R j) true v),
      dBound,?_,?_,?_,?_,some⟩
    · change (if headGuard (code v) then T v else f v - headDegree (code v)) ≤
        (if headGuard (code v) then T1 v else f v - headDegree (code v))
      split
      · exact lower01 v
      · exact le_rfl
    · unfold Refined.ClusterHead.residual mk refinedClusterHead
      simp only
      rw [deg]
      split
      · exact res1 v
      · exact le_rfl
    · intro hfalse
      change headGuard (code v) = false at hfalse
      simp [mk,refinedClusterHead,Refined.ClusterHead.residual,hfalse]
    · intro hzero
      change q = 0 at hzero
      have eq : T1 v = T v := congrArg Finset.card (convertedTier_one_eq_zero g X (R j) true hzero v)
      change (if headGuard (code v) then T1 v else f v - headDegree (code v)) =
        (if headGuard (code v) then T v else f v - headDegree (code v))
      rw [eq]
  have smap : groups.map (List.map Refined.ClusterHead.code) = blocks.map (List.map code) := by
    simp [groups,List.map_map,Function.comp_def,mk,refinedClusterHead]
  have pop (can : Nat → Bool) :
      (groups.flatten.filter (fun h => can h.failures)).length = (H.filter fun v => can (f v)).card := by
    have p1 := (perm.filter (fun h => can h.failures)).length_eq
    rw [p1, List.filter_map, List.length_map]
    have hp : (H.toList.filter (fun v => can (f v))).Perm (H.filter fun v => can (f v)).toList := by
      apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
      intro v
      simp
    simpa [mk,refinedClusterHead,f,Function.comp_def] using hp.length_eq
  have zEq : Refined.zeroHeads groups = (H.filter fun v => f v = 0).card := by
    simpa [Refined.zeroHeads] using pop (fun x => decide (x = 0))
  have oEq : Refined.oneHeads groups = (H.filter fun v => f v ≤ 1).card := by
    simpa [Refined.oneHeads] using pop (fun x => decide (x ≤ 1))
  have mark : ∀ m ∈ Refined.markCosts groups, (P 0).card ≤ fees.cap m.1 + m.2 := by
    intro m hm
    have hm' : m ∈ Numeric212.markCosts
        (blocks.map (List.map (Refined.project Refined.ClusterHead.converted ∘ mk))) := by
      simpa only [Refined.markCosts,groups,List.map_map,Function.comp_def] using hm
    obtain ⟨M,hMH,inj,hc,small,hcost⟩ := cluster_marks_lift rowGroup
      (Refined.project Refined.ClusterHead.converted ∘ mk) blocks apart hm'
    have hsub : M ⊆ H := fun v hv => Finset.mem_toList.mp (listed.subset (hMH v hv))
    have sz : (M.image rowGroup).card = m.1 := (Finset.card_image_of_injOn inj).trans hc
    have bound := low_marked_pack g X (R j) true hsub strong (fees.cap m.1) (fun S coh src => by
      have h := hSrc (M.image rowGroup) S (by omega) coh src
      rwa [sz] at h)
    apply bound.trans
    rw [← hcost]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun v hv => he v (hsub hv)) _
  have mark1 : ∀ m ∈ Refined.markOneCosts groups, (P 1).card+(P 0).card ≤ fees.K + 2*fees.cap m.1 + m.2 := by
    intro m hm
    have hm' : m ∈ Numeric212.markCosts
        (blocks.map (List.map (Refined.project Refined.ClusterHead.convertedOne ∘ mk))) := by
      simpa only [Refined.markOneCosts,groups,List.map_map,Function.comp_def] using hm
    obtain ⟨M,hMH,inj,hc,small,hcost⟩ := cluster_marks_lift rowGroup
      (Refined.project Refined.ClusterHead.convertedOne ∘ mk) blocks apart hm'
    have hsub : M ⊆ H := fun v hv => Finset.mem_toList.mp (listed.subset (hMH v hv))
    have sz : (M.image rowGroup).card = m.1 := (Finset.card_image_of_injOn inj).trans hc
    have bound := marked_joint_pack (g:=g) (x:=X) (c:=R j) (S:=P 1) (M:=M)
      fees.K (fees.cap m.1) hK (fun S coh src => by
        have h := hSrc (M.image rowGroup) S (by omega) coh src
        rwa [sz] at h) ((low_prefix_disjoint g X (R j) 1).symm.mono_left hsub)
      (fun v hv => prefix_active g X (R j) strong hv) (fun v hv => high_full g X (R j) (hsub hv))
      (fun v hv => (Finset.mem_filter.mp hv).2) T1
      (fun v _ => convertedTier_conflict_le g X (R j) true 1 v)
    have eq : ((P 1).filter fun v => f v = 0) = P 0 := by
      ext v
      simp only [P,lowPrefix,Finset.mem_filter, Nat.le_zero]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,by have := h.2; omega⟩,h.2⟩
    change (P 1).card + ((P 1).filter fun v => f v = 0).card ≤ _ at bound
    rw [eq] at bound
    apply bound.trans
    rw [←hcost]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun v hv => he1 v (hsub hv)) _
  have rg : ∀ v ∈ L, f v ≤ q := fun v hv => (Finset.mem_filter.mp hv).2.1.1
  have mono : ∀ n ≤ q, fees.low (n+1) ≤ fees.low n := by
    intro n hn
    by_cases he : n = 0
    · subst n
      exact lowMono
    · have hn1 : n = q := by omega
      have hz : q < n+1 := by omega
      change lowFee U (E j) (n+1) ≤ _
      simp [lowFee,show ¬ n+1 ≤ (E j).quota from by change ¬ n+1 ≤ q; omega]
  have hz : fees.low (q+1) = 0 := by
    change lowFee U (E j) ((E j).quota+1) = 0
    simp [lowFee]
  have lowbill : (∑ v ∈ L, fees.low (f v)) =
      if q = 0 then (P 0).card * fees.low 0 else
        (P 0).card * fees.weight 0 + (P 1).card * fees.weight 1 := by
    have h := tier_cost L f q fees.low rg mono hz
    have eq (n : Nat) : tierPopulation L f n = (P n).card := rfl
    rw [h]
    by_cases q0 : q = 0
    · have h1 : fees.low 1 = 0 := by rwa [q0] at hz
      simp [q0, tierWeight,eq,h1]
    · have q1 : q = 1 := by omega
      have ee : Finset.range 2 = {0,1} := by decide
      rw [q1,if_neg (by decide : (1:Nat) ≠ 0)]
      change (∑ r ∈ Finset.range 2, tierPopulation L f r * tierWeight fees.low r) = _
      simp [ee,eq,PairedFees.weight,tierWeight]
  let resFee (v : Rows G d) := ((f v - o v - T1 v) * fees.external +
    (T1 v - T v) * conv1 + T v * fees.converted)
  have hiBill : (groups.flatten.map (Refined.highCost fees conv1)).sum =
      (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
      (∑ v ∈ B, resFee v) := by
    rw [((perm.map (Refined.highCost fees conv1)).sum_eq),List.map_map]
    change (List.map (Refined.highCost fees conv1 ∘ mk) H.toList).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.sum_eq_multiset_sum]
    have aux : (∑ v ∈ H, Refined.highCost fees conv1 (mk v)) = ∑ v ∈ H, (charge (guardBit B v) (f v) (hit v) +
        (if v ∈ B then resFee v else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨gb,de,_⟩ := code_correct v hv
      change headGuard (code v) = guardBit B v at gb
      by_cases hg : v ∈ B
      · have ht : headGuard (code v) = true := gb.trans (by simp [guardBit,hg])
        have eq : Refined.highCost fees conv1 (mk v) = charge (headGuard (code v)) (f v) (hit v) + resFee v := by
          simp only [Refined.highCost,mk,refinedClusterHead,Refined.ClusterHead.residual,ht,if_true,de,fees,pairedFees,charge,hit,f,o,T,T1,resFee]
        rw [eq, gb, if_pos hg]
      · have ht : headGuard (code v) = false := gb.trans (by simp [guardBit,hg])
        have eq : Refined.highCost fees conv1 (mk v) = charge (headGuard (code v)) (f v) (hit v) := by
          simp only [Refined.highCost,mk,refinedClusterHead,Refined.ClusterHead.residual,ht,Bool.false_eq_true,if_false,fees,pairedFees,charge,hit,Nat.add_zero,f]
        rw [eq, gb, if_neg hg]
        simp only [Nat.add_zero]
    change (∑ v ∈ H, Refined.highCost fees conv1 (mk v)) = _
    rw [aux,Finset.sum_add_distrib, ←Finset.sum_filter]
    have ff : (H.filter fun v => v ∈ B) = B := by
      ext v
      exact Finset.mem_filter.trans ⟨And.right,fun hb => ⟨hB hb,hb⟩⟩
    rw [ff]
  have cost := Refined.clusterOK_bound fees conv1 amount chk groups (P 0).card (P 1).card
    (by rw [smap]; exact shape) fit (by rw [zEq]; exact low_zero_pack g X (R j) _ strong hK)
    (fun _ => by
      rw [zEq,oEq]
      have h := low_one_pack g X (R j) _ strong hK
      change (P 1).card + (P 0).card + (H.filter fun v => f v ≤ 1).card +
        (H.filter fun v => f v = 0).card ≤ 3*fees.K at h
      omega) mark (fun _ => mark1) hq
  rw [show fees.q = q from rfl, hiBill, ←lowbill] at cost
  apply raw.2.trans
  apply Nat.mul_le_mul_left
  change (∑ v ∈ L, fees.low (f v)) + (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
    (∑ v ∈ B, resFee v) ≤ amount
  omega

end Lift

end Lean2144209.Paired212

-- Source module: Paired144ClusterShape
namespace Lean2144209.Paired212

open scoped BigOperators

namespace ClusterShape

abbrev Pair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

def arc {n : Nat} (a : Pair n → Bool) (u v : Fin n) : Bool :=
  if h : u < v then a ⟨(u,v),h⟩ else
  if h : v < u then !(a ⟨(v,u),h⟩) else false

def validGroups {n : Nat} (g : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, g i ≤ i ∧ g (g i) = g i

instance {n : Nat} (g : Fin n → Fin n) : Decidable (validGroups g) :=
  inferInstanceAs (Decidable (∀ i : Fin n, g i ≤ i ∧ g (g i) = g i))

def validArcs {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) : Prop :=
  ∀ i j : Fin n, g i ≠ g j → arc a i j = arc a (g i) (g j)

instance {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) : Decidable (validArcs g a) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, g i ≠ g j → arc a i j = arc a (g i) (g j)))

def degree {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) (i : Fin n) : Nat :=
  ∑ j : Fin n, if arc a i j then (if g i = g j then 2 else 1) else 0

def incoming {n : Nat} (a : Pair n → Bool) (guard : Fin n → Bool) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => guard j = true ∧ arc a j i = true

def hits {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) (i : Fin n) : Nat :=
  if g i ∈ (incoming a guard i).image g then 2
  else min 2 ((incoming a guard i).image g).card

def validDegrees {n : Nat} (q : Nat) (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) : Prop :=
  ∀ i : Fin n, degree g a i ≤ q + if guard i then 1 else 0

instance {n : Nat} (q : Nat) (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) : Decidable (validDegrees q g a guard) :=
  inferInstanceAs (Decidable (∀ i : Fin n, degree g a i ≤ q + if guard i then 1 else 0))

def token {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) (i : Fin n) : Nat :=
  3 * degree g a i + hits g a guard i + if guard i then 0 else 15

def orderedInsert {α : Type} (le : α → α → Bool) (v : α) : List α → List α
  | [] => [v]
  | w :: more => if le v w then v :: w :: more else w :: orderedInsert le v more

def sort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | v :: rest => orderedInsert le v (sort le rest)

theorem orderedInsert_perm {α : Type} (le : α → α → Bool) (v : α) (l : List α) :
    (orderedInsert le v l).Perm (v :: l) := by
  induction l with
  | nil => simp [orderedInsert]
  | cons w rest ih =>
    unfold orderedInsert
    split
    · rfl
    · exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)

theorem sort_perm {α : Type} (le : α → α → Bool) (l : List α) :
    (sort le l).Perm l := by
  induction l with
  | nil => simp [sort]
  | cons v rest ih => exact (orderedInsert_perm le v _).trans (List.Perm.cons _ ih)

theorem map_orderedInsert {α β : Type} (f : α → β) (cmp : β → β → Bool)
    (v : α) (l : List α) :
    (orderedInsert (fun x y => cmp (f x) (f y)) v l).map f =
      orderedInsert cmp (f v) (l.map f) := by
  induction l with
  | nil => rfl
  | cons w rest ih =>
    by_cases h : cmp (f v) (f w) = true <;> simp [orderedInsert, h, ih]

theorem map_sort {α β : Type} (f : α → β) (cmp : β → β → Bool) (l : List α) :
    (sort (fun x y => cmp (f x) (f y)) l).map f = sort cmp (l.map f) := by
  induction l with
  | nil => rfl
  | cons v rest ih => simp only [sort, List.map_cons, map_orderedInsert, ih]

def block {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) (c : Fin n) : List Nat :=
  sort (fun x y => x ≤ y) (((List.finRange n).filter fun i => g i == c).map (token g a guard))

def shape {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) : List (List Nat) :=
  sort (fun xs ys => !(ys.lex xs))
    (((List.finRange n).map (block g a guard)).filter (!·.isEmpty))

section Encode

variable {V : Type} [DecidableEq V] {n : Nat}

noncomputable def label (f : Fin n → V) (i : Fin n) : Fin n :=
  (Finset.univ.filter fun j => f j = f i).min' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem label_property (f : Fin n → V) (i : Fin n) :
    f (label f i) = f i := by
  have h : label f i ∈ Finset.univ.filter (fun j => f j = f i) := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2

theorem label_eq_iff (f : Fin n → V) (i j : Fin n) :
    label f i = label f j ↔ f i = f j := by
  constructor
  · intro h
    rw [← label_property f i, ← label_property f j, h]
  · intro h
    unfold label
    simp only [h]

theorem label_valid (f : Fin n → V) : validGroups (label f) := by
  intro i
  have hi : i ∈ Finset.univ.filter (fun j => f j = f i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  exact ⟨Finset.min'_le _ i hi, (label_eq_iff f _ _).mpr (label_property f i)⟩

theorem label_eq_id (f : Fin n → V) (hf : Function.Injective f) : label f = id :=
  funext fun i => hf (label_property f i)

def orientation (out : V → Finset V) (f : Fin n → V) (p : Pair n) : Bool :=
  decide (f p.val.2 ∈ out (f p.val.1))

theorem arc_orientation (out : V → Finset V) (f : Fin n → V)
    (T : Unary212.Tournament out) (hf : Function.Injective f) (i j : Fin n) :
    arc (orientation out f) i j = true ↔ f j ∈ out (f i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [arc,h,orientation]
  · simp [arc,T.1]
  · simp only [arc, dif_neg h.not_gt, dif_pos h, orientation, Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact (T.2 (f i) (f j) (fun eq => h.ne (hf eq).symm)).symm

end Encode

end ClusterShape

end Lean2144209.Paired212

-- Source module: Paired144ClusterGeom
namespace Lean2144209.Paired212

open Graph212
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace ClusterShape

section Physical

variable {G d : Nat} [NeZero G] (g : Signed G)

def highSlots (H : Finset (Rows G d)) (v : Rows G d) : Finset (Rows G d × Bool) :=
  ((arena g).slots v).filter fun p => p.1 ∈ H

theorem arena_tournament : Unary212.Tournament (arrows (arena (d := d) g)) := by
  constructor
  · intro v hv
    obtain ⟨b,hb⟩ := mem_arrows.mp hv
    exact (arena g).loopless v b hb
  · intro u v h
    exact ⟨arena_arrows_asymm, fun hn => (arena_arrows_total h).resolve_right hn⟩

noncomputable def rows (H : Finset (Rows G d)) (i : Fin H.card) : Rows G d :=
  (H.equivFin.symm i).val

theorem rows_mem (H : Finset (Rows G d)) (i : Fin H.card) : rows H i ∈ H :=
  (H.equivFin.symm i).property

theorem rows_injective (H : Finset (Rows G d)) : Function.Injective (rows H) :=
  fun _ _ h => H.equivFin.symm.injective (Subtype.ext h)

theorem rows_surj (H : Finset (Rows G d)) {v : Rows G d} (hv : v ∈ H) :
    ∃ i, rows H i = v := ⟨H.equivFin ⟨v,hv⟩, congrArg Subtype.val (H.equivFin.symm_apply_apply _)⟩

noncomputable def labels (H : Finset (Rows G d)) : Fin H.card → Fin H.card :=
  label (rowGroup ∘ rows H)

noncomputable def arcs (H : Finset (Rows G d)) : Pair H.card → Bool :=
  orientation (arrows (arena g)) (rows H)

noncomputable def flags (H S : Finset (Rows G d)) (i : Fin H.card) : Bool :=
  decide (rows H i ∈ S)

noncomputable def physical (H S : Finset (Rows G d)) : List (List Nat) :=
  shape (labels H) (arcs g H) (flags H S)

theorem physical_arcs (H : Finset (Rows G d)) (i j : Fin H.card) :
    arc (arcs g H) i j = true ↔ rows H j ∈ arrows (arena g) (rows H i) :=
  arc_orientation _ _ (arena_tournament g) (rows_injective H) _ _

theorem labels_eq_iff (H : Finset (Rows G d)) (i j : Fin H.card) :
    labels H i = labels H j ↔ rowGroup (rows H i) = rowGroup (rows H j) :=
  label_eq_iff _ _ _

theorem labels_property (H : Finset (Rows G d)) (i : Fin H.card) :
    rowGroup (rows H (labels H i)) = rowGroup (rows H i) :=
  label_property (rowGroup ∘ rows H) i

theorem physical_validArcs (H : Finset (Rows G d)) : validArcs (labels H) (arcs g H) := by
  intro i j h
  apply Bool.eq_iff_iff.mpr
  rw [physical_arcs, physical_arcs, mem_arena_arrows, mem_arena_arrows,
    labels_property, labels_property]
  have hn := (labels_eq_iff H i j).not.mp h
  simp [Ne.symm hn]

/- Each same-group arc contributes both sockets, and an external arc contributes one. -/
theorem stripe_card (v w : Rows G d) :
    (((arena g).slots v).filter fun p => p.1 = w).card =
      if w ∈ arrows (arena g) v then if rowGroup v = rowGroup w then 2 else 1 else 0 := by
  classical
  let labelVW := g.label (rowGroup w - rowGroup v)
  by_cases same : rowGroup v = rowGroup w
  · have no : labelVW = none := by simp [labelVW, same, g.label_zero]
    by_cases dir : halfArc d (fiber v) (fiber w)
    · have hset : (((arena g).slots v).filter fun p => p.1 = w) = {(w,false),(w,true)} := by
        ext p
        obtain ⟨p,b⟩ := p
        by_cases hp : p = w
        · subst p
          cases b <;> simp [mem_slots, same, dir, g.label_zero]
        · simp [hp]
      have ha : w ∈ arrows (arena g) v := mem_arena_arrows.mpr (Or.inr ⟨same.symm,dir⟩)
      simp [hset,ha,same]
    · have hset : (((arena g).slots v).filter fun p => p.1 = w) = ∅ := by
        ext p
        obtain ⟨p,b⟩ := p
        by_cases hp : p = w
        · subst p
          simp [mem_slots, same, dir, g.label_zero]
        · simp [hp]
      have ha : w ∉ arrows (arena g) v := by
        simp [mem_arena_arrows, same, g.label_zero, dir]
      simp [hset,ha]
  · cases he : labelVW with
    | none =>
      simp only [labelVW] at he
      have hset : (((arena g).slots v).filter fun p => p.1 = w) = ∅ := by
        ext p
        obtain ⟨p,b⟩ := p
        by_cases hp : p = w
        · subst p
          simp [mem_slots, he, Ne.symm same]
        · simp [hp]
      have ha : w ∉ arrows (arena g) v := by
        simp [mem_arena_arrows, he, Ne.symm same]
      simp [hset,ha]
    | some b =>
      simp only [labelVW] at he
      have hset : (((arena g).slots v).filter fun p => p.1 = w) = {(w,b)} := by
        ext p
        obtain ⟨p,b'⟩ := p
        by_cases hp : p = w
        · subst p
          simp [mem_slots, he, Ne.symm same, eq_comm]
        · simp [hp]
      have ha : w ∈ arrows (arena g) v :=
        mem_arena_arrows.mpr (Or.inl (g.mem_arrows.mpr (by simpa using congrArg Option.isSome he)))
      simp [hset,ha,same]

theorem highSlots_card (H : Finset (Rows G d)) (i : Fin H.card) :
    (highSlots g H (rows H i)).card = degree (labels H) (arcs g H) i := by
  classical
  let v := rows H i
  have hf : Set.MapsTo (fun p : Rows G d × Bool => p.1) (highSlots g H v : Set _) (H : Set _) := by
    intro p hp
    exact (Finset.mem_filter.mp (show p ∈ highSlots g H v from hp)).2
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_subtype (F := FinsetCoe.fintype H) H (fun _ => Iff.rfl)]
  refine Finset.sum_equiv H.equivFin (by simp) (fun w _ => ?_)
  have hw : rows H (H.equivFin w) = w.val := congrArg Subtype.val (H.equivFin.symm_apply_apply w)
  change (((highSlots g H v).filter fun p => p.1 = w.val).card) =
    if arc (arcs g H) i (H.equivFin w) then
      (if labels H i = labels H (H.equivFin w) then 2 else 1) else 0
  have hset : (highSlots g H v).filter (fun p => p.1 = w.val) =
      ((arena g).slots v).filter (fun p => p.1 = w.val) := by
    ext p
    simp only [highSlots, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.symm ▸ w.property⟩,h.2⟩
  rw [hset,stripe_card]
  simp only [physical_arcs, labels_eq_iff, hw, v]

theorem inside_le_highSlots (H : Finset (Rows G d)) (v : Rows G d) :
    Unary212.inside (arrows (arena g)) H v ≤ (highSlots g H v).card := by
  have he : ((arrows (arena g) v).filter (· ∈ H)) = (highSlots g H v).image Prod.fst := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, highSlots, mem_arrows]
    constructor
    · rintro ⟨⟨b,hb⟩,hh⟩
      exact ⟨(w,b),⟨hb,hh⟩,rfl⟩
    · rintro ⟨⟨u,b⟩,⟨hb,hh⟩,rfl⟩
      exact ⟨⟨b,hb⟩,hh⟩
  rw [Unary212.inside, he]
  exact Finset.card_image_le

theorem inside_eq_card_image (H : Finset (Rows G d)) (v : Rows G d) :
    Unary212.inside (arrows (arena g)) H v = ((highSlots g H v).image Prod.fst).card := by
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, Finset.mem_image, highSlots, mem_arrows]
  constructor
  · rintro ⟨⟨b,hb⟩,hh⟩
    exact ⟨(w,b),⟨hb,hh⟩,rfl⟩
  · rintro ⟨⟨u,b⟩,⟨hb,hh⟩,rfl⟩
    exact ⟨⟨b,hb⟩,hh⟩

/- Weighted high-head outdegrees are bounded by their actual failure grade. -/
theorem highSlots_card_le_failCount (H : Finset (Rows G d)) (v : Rows G d)
    (c : RowSpec) (x : Rows G d → Bool → Nat) (high : ∀ w ∈ H, ∀ b, c.guard ≤ x w b) :
    (highSlots g H v).card ≤ failCount (arena g) c x v := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hslot,hH⟩ := (Finset.mem_filter.mp hp)
  exact Finset.mem_filter.mpr ⟨hslot,high _ hH _⟩

theorem high_card_bound (H S : Finset (Rows G d)) (q : Nat)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    H.card ≤ 2*q+3 := by
  have h := Unary212.tournament_order_le (arrows (arena g)) (arena_tournament g) H (q+1)
    (fun v hv => (inside_le_highSlots g H v).trans ((grade v hv).trans (by split <;> omega)))
  omega

theorem physical_validDegrees (H S : Finset (Rows G d)) (q : Nat)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    validDegrees q (labels H) (arcs g H) (flags H S) := by
  intro i
  rw [←highSlots_card]
  simpa [flags] using grade (rows H i) (rows_mem H i)

theorem maximal_shape (H S : Finset (Rows G d)) (q : Nat)
    (hq : q ≤ 1) (hc : H.card = 5)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    labels H = id ∧ flags H S = fun _ => true := by
  classical
  let out := arrows (arena (d := d) g)
  have slot2 : ∀ v ∈ H, (highSlots g H v).card ≤ 2 := fun v hv =>
    (grade v hv).trans (by split <;> omega)
  have deg2 : ∀ v ∈ H, Unary212.inside out H v ≤ 2 := fun v hv =>
    (inside_le_highSlots g H v).trans (slot2 v hv)
  have twice : 2 * (∑ v ∈ H, Unary212.inside out H v) + H.card = H.card * H.card :=
    Unary212.twice_sum_inside out (arena_tournament g) H
  have fullDegree : ∀ v ∈ H, Unary212.inside out H v = 2 := by
    apply (Finset.sum_eq_sum_iff_of_le deg2).mp
    have he : (∑ _v ∈ H, (2 : Nat)) = 10 := by simp [hc]
    rw [he]
    have ht : 2 * (∑ v ∈ H, Unary212.inside out H v) + 5 = 25 := by simpa only [hc] using twice
    omega
  have fullSlot (v : Rows G d) (hv : v ∈ H) : (highSlots g H v).card = 2 :=
    Nat.le_antisymm (slot2 v hv) (by
      have h : Unary212.inside out H v ≤ (highSlots g H v).card := inside_le_highSlots g H v
      rw [fullDegree v hv] at h
      exact h)
  have injGroup : Set.InjOn rowGroup (H : Set (Rows G d)) := by
    intro v hv w hw same
    have argument {v w : Rows G d} (hv : v ∈ H) (hw : w ∈ H)
        (same : rowGroup v = rowGroup w) (harc : w ∈ out v) : False := by
      have image := inside_eq_card_image g H v
      have einj : Set.InjOn Prod.fst (highSlots g H v : Set (Rows G d × Bool)) := by
        apply Finset.injOn_of_card_image_eq
        rw [←image,fullDegree v hv,fullSlot v hv]
      have hh : rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
        rcases mem_arena_arrows.mp harc with h | h
        · rw [same] at h
          exact (g.arrows_irrefl _ h).elim
        · exact h
      have hs (b : Bool) : (w,b) ∈ highSlots g H v :=
        Finset.mem_filter.mpr ⟨mem_slots.mpr (Or.inr hh),hw⟩
      have eq : (w,false) = (w,true) := einj (hs false) (hs true) (by rfl)
      exact Bool.false_ne_true (congrArg Prod.snd eq)
    by_contra ne
    rcases arena_arrows_total (g := g) ne with h | h
    · exact argument hv hw same h
    · exact argument hw hv same.symm h
  refine ⟨label_eq_id _ (fun i j h => rows_injective H
    (injGroup (rows_mem H i) (rows_mem H j) h)),?_⟩
  funext i
  have hg := grade (rows H i) (rows_mem H i)
  rw [fullSlot (rows H i) (rows_mem H i)] at hg
  unfold flags
  by_cases hmem : rows H i ∈ S
  · simp [hmem]
  · simp [hmem] at hg
    omega

noncomputable def socketsHit (H S : Finset (Rows G d)) (v : Rows G d) : Finset Bool := by
  classical
  exact Finset.univ.filter fun b => ∃ w ∈ S, (v,b) ∈ highSlots g H w

theorem hit_bound (H S : Finset (Rows G d)) (subset : S ⊆ H) (i : Fin H.card) :
    (socketsHit g H S (rows H i)).card ≤ hits (labels H) (arcs g H) (flags H S) i := by
  classical
  let M := socketsHit g H S (rows H i)
  let P := (incoming (arcs g H) (flags H S) i).image (labels H)
  have two : M.card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  change M.card ≤ if labels H i ∈ P then 2 else min 2 P.card
  by_cases same : labels H i ∈ P
  · rwa [if_pos same]
  ·
    rw [if_neg same]
    refine le_min two ?_
    have exists_source (b : {b : Bool // b ∈ M}) :
        ∃ j, rows H j ∈ S ∧ (rows H i,b.val) ∈ highSlots g H (rows H j) := by
      have hb : b.val ∈ socketsHit g H S (rows H i) := b.property
      obtain ⟨w, hw, hp⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨j,rfl⟩ := rows_surj H (subset hw)
      exact ⟨j,hw,hp⟩
    choose source src using exists_source
    let f : {b : Bool // b ∈ M} → Fin H.card := fun b => labels H (source b)
    have image (b : {b : Bool // b ∈ M}) : f b ∈ P := by
      apply Finset.mem_image.mpr
      refine ⟨source b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      exact ⟨by simp [flags,(src b).1], (physical_arcs g H _ _).2
        (mem_arrows.mpr ⟨b.val,(Finset.mem_filter.mp (src b).2).1⟩)⟩
    have edge (b : {b : Bool // b ∈ M}) :
        g.label (rowGroup (rows H i) - rowGroup (rows H (source b))) = some b.val := by
      have ng : rowGroup (rows H i) ≠ rowGroup (rows H (source b)) := by
        intro hg
        apply same
        have eq : labels H i = f b := (labels_eq_iff H _ _).mpr hg
        rw [eq]
        exact image b
      exact (mem_slots.mp (Finset.mem_filter.mp (src b).2).1).resolve_right (fun h => ng h.1)
    have inj : Function.Injective f := by
      intro b c h
      have grouped := (labels_eq_iff H _ _).mp h
      have e := edge b
      rw [grouped, edge c] at e
      exact Subtype.ext (Option.some.inj e.symm)
    calc
      M.card = (M.attach.image f).card := by simp [Finset.card_image_of_injective _ inj]
      _ ≤ P.card := Finset.card_le_card (fun p hp => by
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hp
        exact image b)

theorem hitSockets_eq (H : Finset (Rows G d)) (c : RowSpec) (x : Rows G d → Bool → Nat)
    (i : Fin H.card) :
    hitSockets (arena g) x (highSlots g H) c (rows H i) =
      socketsHit g H (guardCandidates (arena g) x c) (rows H i) := rfl

end Physical
end ClusterShape
end Lean2144209.Paired212

-- Source module: Paired144ClusterRows
namespace Lean2144209.Paired212.ClusterShape

section ShapeRows

variable {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) (flags : Fin n → Bool)

def blockRows (c : Fin n) : List (Fin n) :=
  sort (fun i j => token g a flags i ≤ token g a flags j)
    ((List.finRange n).filter fun i => g i == c)

theorem blockRows_codes (c : Fin n) :
    (blockRows g a flags c).map (token g a flags) = block g a flags c := by
  unfold blockRows block
  exact map_sort (token g a flags) (fun x y : Nat => decide (x ≤ y)) _

theorem mem_blockRows {c i : Fin n} : i ∈ blockRows g a flags c ↔ g i = c := by
  rw [blockRows, (sort_perm _ _).mem_iff, List.mem_filter]
  simp [List.mem_finRange]

theorem blockRows_nodup (c : Fin n) : (blockRows g a flags c).Nodup := by
  apply (sort_perm _ _).nodup_iff.mpr
  exact (List.nodup_finRange n).filter _

def shapeRows : List (List (Fin n)) :=
  sort (fun xs ys => !((ys.map (token g a flags)).lex (xs.map (token g a flags))))
    (((List.finRange n).map (blockRows g a flags)).filter (!·.isEmpty))

theorem shapeRows_codes :
    (shapeRows g a flags).map (List.map (token g a flags)) = shape g a flags := by
  let withCodes := List.map (token g a flags)
  let cmp (xs ys : List Nat) := !(ys.lex xs)
  let unsorted := ((List.finRange n).map (blockRows g a flags)).filter (!·.isEmpty)
  have hsort := map_sort withCodes cmp unsorted
  change (sort (fun xs ys => cmp (withCodes xs) (withCodes ys)) unsorted).map withCodes =
    shape g a flags
  have same : unsorted.map withCodes =
      (((List.finRange n).map (block g a flags)).filter (!·.isEmpty)) := by
    simp only [unsorted, withCodes, List.filter_map, List.map_map, Function.comp_def,
      blockRows_codes]
    have hp : (fun c => !(blockRows g a flags c).isEmpty) =
        (fun c => !(block g a flags c).isEmpty) := by
      funext c
      rw [← blockRows_codes, List.isEmpty_map]
    rw [hp]
  rw [hsort,same]
  rfl

theorem shapeRows_same_group {L : List (Fin n)} (hL : L ∈ shapeRows g a flags)
    {i j : Fin n} (hi : i ∈ L) (hj : j ∈ L) : g i = g j := by
  have hL' := (sort_perm _ _).mem_iff.mp hL
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hL').1
  exact ((mem_blockRows g a flags).1 hi).trans ((mem_blockRows g a flags).1 hj).symm

theorem shapeRows_perm : (shapeRows g a flags).flatten.Perm (List.finRange n) := by
  let L := (List.finRange n).map (blockRows g a flags)
  let L' := L.filter (!·.isEmpty)
  have pair : List.Pairwise List.Disjoint L := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange n).imp
    intro i j hij v hi hj
    exact hij (((mem_blockRows g a flags).1 hi).symm.trans ((mem_blockRows g a flags).1 hj))
  have pair' : List.Pairwise List.Disjoint L' :=
    List.pairwise_filter.mpr (pair.imp fun h _ _ => h)
  have nd : L'.flatten.Nodup := List.nodup_flatten.mpr ⟨by
    intro B hB
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hB).1
    exact blockRows_nodup g a flags c, pair'⟩
  apply ((sort_perm _ L').flatten).trans
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange i, fun _ => List.mem_flatten.mpr ?_⟩
  let B := blockRows g a flags (g i)
  have hi : i ∈ B := (mem_blockRows g a flags).2 rfl
  have nonempty : B.isEmpty = false := by
    cases hb : B with
    | nil => simp [hb] at hi
    | cons i rest => rfl
  exact ⟨B, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g i,List.mem_finRange _,rfl⟩,
    by simp [nonempty]⟩, hi⟩

theorem shapeRows_apart : (shapeRows g a flags).Pairwise
    (fun L R => ∀ i ∈ L, ∀ j ∈ R, g i ≠ g j) := by
  have hs : (List.finRange n).Pairwise (fun i j : Fin n => i ≠ j) := List.nodup_finRange n
  have original : ((List.finRange n).map (blockRows g a flags)).Pairwise
      (fun L R => ∀ i ∈ L, ∀ j ∈ R, g i ≠ g j) := by
    apply List.pairwise_map.mpr
    apply hs.imp
    intro l r hne i hi j hj h
    exact hne (((mem_blockRows g a flags).1 hi).symm.trans (h.trans ((mem_blockRows g a flags).1 hj)))
  have filtered : (((List.finRange n).map (blockRows g a flags)).filter (!·.isEmpty)).Pairwise
      (fun L R => ∀ i ∈ L, ∀ j ∈ R, g i ≠ g j) :=
    List.pairwise_filter.mpr (original.imp fun h _ _ => h)
  exact (sort_perm _ _).pairwise_iff (fun h i hi j hj => Ne.symm (h j hj i hi)) |>.mpr filtered

end ShapeRows

end Lean2144209.Paired212.ClusterShape

-- Source module: Paired144ClusterVerify
namespace Lean2144209.Paired212.ClusterShape

/- Enumerate assignments on explicit finite variable lists. -/
def assignments {V α : Type} [DecidableEq V] (base : V → α) (vals : List α)
    (xs : List V) : List (V → α) :=
  match xs with
  | [] => [base]
  | v :: rest => vals.flatMap fun x => (assignments base vals rest).map
      fun f z => if z = v then x else f z

theorem assignments_complete {V α : Type} [DecidableEq V] (base : V → α)
    (vals : List α) (full : ∀ a : α, a ∈ vals) (xs : List V) (f : V → α) :
    ∃ F ∈ assignments base vals xs, ∀ x ∈ xs, F x = f x := by
  induction xs with
  | nil => exact ⟨base, by simp [assignments], by simp⟩
  | cons v rest ih =>
    obtain ⟨F,hF,hagree⟩ := ih
    refine ⟨(fun z => if z = v then f v else F z), List.mem_flatMap.mpr
      ⟨f v,full _,List.mem_map.mpr ⟨F,hF,rfl⟩⟩, ?_⟩
    intro w hw
    by_cases hwv : w = v
    · simp [hwv]
    · have hr := (List.mem_cons.mp hw).resolve_left hwv
      simp [hwv, hagree w hr]

def pairList (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j => if h : i < j then some ⟨(i,j),h⟩ else none

theorem mem_pairList {n : Nat} (p : Pair n) : p ∈ pairList n := by
  rcases p with ⟨⟨i,j⟩,h⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_filterMap.mpr ⟨j,List.mem_finRange j,by simp [h]⟩⟩

def groupData (n : Nat) : List (Fin n → Fin n) :=
  assignments id (List.finRange n) (List.finRange n)

def arcData (n : Nat) : List (Pair n → Bool) :=
  assignments (fun _ => false) [false,true] (pairList n)

def guardData (n : Nat) : List (Fin n → Bool) :=
  assignments (fun _ => false) [false,true] (List.finRange n)

theorem mem_groupData {n : Nat} (g : Fin n → Fin n) : g ∈ groupData n := by
  obtain ⟨f,h,e⟩ := assignments_complete id _ List.mem_finRange _ g
  have he : f = g := funext fun i => e i (List.mem_finRange i)
  exact he ▸ h

theorem mem_arcData {n : Nat} (a : Pair n → Bool) : a ∈ arcData n := by
  obtain ⟨f,h,e⟩ := assignments_complete (fun _ => false) [false,true]
    (by intro b; cases b <;> simp) (pairList n) a
  have he : f = a := funext fun i => e i (mem_pairList i)
  exact he ▸ h

theorem mem_guardData {n : Nat} (b : Fin n → Bool) : b ∈ guardData n := by
  obtain ⟨f,h,e⟩ := assignments_complete (fun _ => false) [false,true]
    (by intro b; cases b <;> simp) (List.finRange n) b
  have he : f = b := funext fun i => e i (List.mem_finRange i)
  exact he ▸ h

def checkSmall (q n : Nat) : Bool :=
  (groupData n).all fun g =>
    if validGroups g then
      (arcData n).all fun a =>
        if validArcs g a then (guardData n).all fun b =>
          if validDegrees q g a b then (Numeric212.clusterShapes q).contains (shape g a b) else true
        else true
    else true

theorem checkSmall_sound {q n : Nat} (h : checkSmall q n = true)
    {g : Fin n → Fin n} {a : Pair n → Bool} {b : Fin n → Bool}
    (hg : validGroups g) (ha : validArcs g a) (hb : validDegrees q g a b) :
    shape g a b ∈ Numeric212.clusterShapes q := by
  have h := (List.all_eq_true.mp h) g (mem_groupData g)
  simp only [if_pos hg] at h
  have h := (List.all_eq_true.mp h) a (mem_arcData a)
  simp only [if_pos ha] at h
  have h := (List.all_eq_true.mp h) b (mem_guardData b)
  simpa [hb] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_small :
    checkSmall 0 1 = true ∧ checkSmall 0 2 = true ∧ checkSmall 0 3 = true ∧
    checkSmall 1 1 = true ∧ checkSmall 1 2 = true ∧ checkSmall 1 3 = true ∧ checkSmall 1 4 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def checkLarge : Bool :=
  (arcData 5).all fun a =>
    if validDegrees 1 id a (fun _ => true) then
      (Numeric212.clusterShapes 1).contains (shape id a (fun _ => true)) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_large : checkLarge = true := by decide +kernel

theorem checkLarge_sound {a : Pair 5 → Bool} (h : validDegrees 1 id a (fun _ => true)) :
    shape id a (fun _ => true) ∈ Numeric212.clusterShapes 1 := by
  have hcheck := (List.all_eq_true.mp check_large) a (mem_arcData a)
  simpa [h] using hcheck

/- Computed list of clustered high-head shapes for quota zero or one. -/
theorem checked {n q : Nat} {g : Fin n → Fin n} {a : Pair n → Bool} {b : Fin n → Bool}
    (hn : 0 < n) (hq : q ≤ 1) (hbnd : n ≤ 2*q+3)
    (hg : validGroups g) (ha : validArcs g a) (hb : validDegrees q g a b)
    (largest : n = 5 → g = id ∧ b = fun _ => true) :
    shape g a b ∈ Numeric212.clusterShapes q := by
  obtain h | h : q=0 ∨ q=1 := by omega
  · subst q
    obtain h | h | h : n=1 ∨ n=2 ∨ n=3 := by omega
    · subst n; exact checkSmall_sound check_small.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.1 hg ha hb
  · subst q
    obtain h | h | h | h | h : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    · subst n; exact checkSmall_sound check_small.2.2.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.2.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.2.2.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.2.2.2.2 hg ha hb
    · subst n
      obtain ⟨rfl,rfl⟩ := largest rfl
      exact checkLarge_sound hb

end Lean2144209.Paired212.ClusterShape

-- Source module: Paired144ClusterPresentation
namespace Lean2144209.Paired212.ClusterShape

open Graph212

variable {G d : Nat} [NeZero G] (g : Signed G)

/- A presentation of the physical high rows grouped by their fiber and sorted
by group and token, retaining the original row at every position. -/
noncomputable def physicalRows (H S : Finset (Rows G d)) : List (List (Rows G d)) :=
  (shapeRows (labels H) (arcs g H) (flags H S)).map (List.map (rows H))

noncomputable def physicalHits (H S : Finset (Rows G d)) (v : Rows G d) : Nat :=
  if hv : v ∈ H then hits (labels H) (arcs g H) (flags H S) (H.equivFin ⟨v,hv⟩) else 0

noncomputable def physicalCode (H S : Finset (Rows G d)) (v : Rows G d) : Nat :=
  3*(highSlots g H v).card + physicalHits g H S v + if v ∈ S then 0 else 15

theorem physicalHits_of_rows (H S : Finset (Rows G d)) (i : Fin H.card) :
    physicalHits g H S (rows H i) = hits (labels H) (arcs g H) (flags H S) i := by
  have h : H.equivFin ⟨rows H i,rows_mem H i⟩ = i := H.equivFin.apply_symm_apply i
  rw [physicalHits, dif_pos (rows_mem H i), h]

theorem physicalHits_lt (H S : Finset (Rows G d)) (v : Rows G d) :
    physicalHits g H S v < 3 := by
  unfold physicalHits
  split
  · unfold hits
    split
    · decide
    · exact (Nat.min_le_left _ _).trans_lt (by decide)
  · decide

theorem physicalCode_eq (H S : Finset (Rows G d)) (i : Fin H.card) :
    physicalCode g H S (rows H i) = token (labels H) (arcs g H) (flags H S) i := by
  unfold physicalCode token
  rw [highSlots_card,physicalHits_of_rows]
  simp [flags]

theorem physicalRows_codes (H S : Finset (Rows G d)) :
    (physicalRows g H S).map (List.map (physicalCode g H S)) = physical g H S := by
  have eq : physicalCode g H S ∘ rows H = token (labels H) (arcs g H) (flags H S) :=
    funext (physicalCode_eq g H S)
  unfold physicalRows physical
  rw [List.map_map]
  have hmap : (List.map (physicalCode g H S) ∘ List.map (rows H)) =
      List.map (token (labels H) (arcs g H) (flags H S)) := by
    funext L
    simp only [Function.comp_apply, List.map_map, eq]
  rw [hmap]
  exact shapeRows_codes _ _ _

theorem physicalRows_listed (H S : Finset (Rows G d)) :
    (physicalRows g H S).flatten.Perm H.toList := by
  classical
  rw [physicalRows, ← List.map_flatten]
  apply ((shapeRows_perm _ _ _).map (rows H)).trans
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange _).map (rows_injective H)) (Finset.nodup_toList _)).mpr
  intro v
  rw [Finset.mem_toList]
  exact ⟨fun hv => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; exact rows_mem H _,
    fun hv => by obtain ⟨i,rfl⟩ := rows_surj H hv; exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

theorem physicalRows_apart (H S : Finset (Rows G d)) :
    (physicalRows g H S).Pairwise
      (fun L R => ∀ v ∈ L, ∀ w ∈ R, rowGroup v ≠ rowGroup w) := by
  unfold physicalRows
  apply List.pairwise_map.mpr
  apply (shapeRows_apart (labels H) _ _).imp
  intro L R rel v hv w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  exact fun h => rel _ hi _ hj ((labels_eq_iff H _ _).2 h)

theorem physical_hit_bound (H S : Finset (Rows G d)) (subset : S ⊆ H)
    {v : Rows G d} (hv : v ∈ H) :
    (socketsHit g H S v).card ≤ physicalHits g H S v := by
  obtain ⟨i,rfl⟩ := rows_surj H hv
  simpa only [physicalHits_of_rows] using hit_bound g H S subset i

theorem shape_eq_empty {n : Nat} (hn : n = 0) (g : Fin n → Fin n)
    (a : Pair n → Bool) (b : Fin n → Bool) : shape g a b = [] := by
  subst n
  rfl

theorem physical_mem (H S : Finset (Rows G d)) {q : Nat} (hq : q ≤ 1)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    physical g H S ∈ ([] : List (List Nat)) :: Numeric212.clusterShapes q := by
  by_cases empty : H.card = 0
  · have he := shape_eq_empty empty (labels H) (arcs g H) (flags H S)
    exact List.mem_cons.mpr (Or.inl he)
  · apply List.mem_cons.mpr
    right
    exact checked (Nat.pos_of_ne_zero empty) hq (high_card_bound g H S q grade)
      (label_valid _) (physical_validArcs g H) (physical_validDegrees g H S q grade)
      (fun eq => maximal_shape g H S q hq eq grade)

theorem physicalRows_mem (H S : Finset (Rows G d)) {q : Nat} (hq : q ≤ 1)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    (physicalRows g H S).map (List.map (physicalCode g H S)) ∈
      ([] : List (List Nat)) :: Numeric212.clusterShapes q := by
  rw [physicalRows_codes]
  exact physical_mem g H S hq grade

end Lean2144209.Paired212.ClusterShape

-- Source module: Paired144ClusterTransferRefined
namespace Lean2144209.Paired212
open Graph212 Numeric Numeric212 Transfer ClusterShape
open scoped Classical BigOperators

theorem decode_refined_token {o h : Nat} {g : Bool} (ho : o ≤ 2) (hh : h ≤ 2) :
    let code := 3*o+h+(if g then 0 else 15)
    headGuard code = g ∧ headDegree code = o ∧ headHits code = h := by
  cases g <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero, headGuard, headDegree, headHits]
  all_goals constructor
  · simp only [decide_eq_false_iff_not]; omega
  · constructor <;> omega
  · simp only [decide_eq_true_eq]; omega
  · constructor <;> omega

/- Complete small-quota sensitivity transfer from the physical clustered tournament. -/
theorem refined_cluster_gain {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
    (t : Nat) (i j : Fin 12) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)
    (C : Nat) (child : BoundsProfile 12 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (height : ∀ z, rank z ≤ 12)
    (ordered : OrderedEntries (entries t i).toRowSpec (entries t j).toRowSpec)
    (weak : Regular (entries t i).toRowSpec) (strong : Regular (entries t j).toRowSpec)
    (nested : LevelsNested (arena (d:=d) g) (recipe t))
    (start : gateRank (arena (d:=d) g) (recipe t) (fun v b => rank (input v b)) < i.val+1)
    (hq : (entries t j).quota ≤ 1) (hK : ∀ S, g.coherent S → S.card ≤ pack t)
    {fee : Bool → Nat → Nat → Option Nat} (chk_fee : highChargeOK t i j fee = true)
    (lowMono : lowFee (up t) (entries t j) 1 ≤ lowFee (up t) (entries t j) 0)
    (hSrc : ∀ (M : Finset (ZMod G)) S, M.card ≤ 3 → g.coherent S → g.sourced M S →
      S.card ≤ (pairedFees t i j fee).cap M.card)
    {amount : Nat} (chk : Refined.clusterOK (pairedFees t i j fee) (Refined.convertedOneFee t j) amount = true) :
    (parentRises (arena (d:=d) g) (recipe t) (postAt rank input) j).card ≤ C*amount := by
  classical
  let A := arena (d:=d) g
  let x := fun v b => rank (input v b)
  let c := (entries t j).toRowSpec
  let H := highCandidates A x c
  let B := guardCandidates A x c
  let q := (entries t j).quota
  let code := physicalCode g H B
  let blocks := physicalRows g H B
  have hB : B ⊆ H := guard_subset_high g x c strong
  have heq : paidSlots g x c true = highSlots g H := by
    funext v
    ext p
    simp [paidSlots,highSlots,H,A]
  have grad : ∀ v ∈ H, (highSlots g H v).card ≤ q + (if v ∈ B then 1 else 0) := by
    intro v hv
    rw [← heq]
    exact (paid_card_le_fail g x c true v).trans (high_grade g x c hv)
  have decode (v : Rows G d) (hv : v ∈ H) :
      headGuard (code v) = guardBit B v ∧
      headDegree (code v) = (highSlots g H v).card ∧
      headHits (code v) = physicalHits g H B v := by
    have ho : (highSlots g H v).card ≤ 2 := by
      have hz := grad v hv
      change q ≤ 1 at hq
      split at hz <;> omega
    have hh : physicalHits g H B v ≤ 2 := by
      have ht := physicalHits_lt g H B v
      omega
    have ht := decode_refined_token (g:=guardBit B v) ho hh
    by_cases hvB : v ∈ B
    · simpa [code,physicalCode,guardBit,hvB] using ht
    · simpa [code,physicalCode,guardBit,hvB] using ht
  have code_correct : ∀ v ∈ H,
      headGuard (code v) = guardBit B v ∧
      headDegree (code v) = (paidSlots g x c true v).card ∧
      (hitSockets A x (paidSlots g x c true) c v).card ≤ headHits (code v) := by
    intro v hv
    rw [heq]
    obtain ⟨hg,ho,hh⟩ := decode v hv
    refine ⟨hg,ho,?_⟩
    rw [hh]
    obtain ⟨i,rfl⟩ := rows_surj H hv
    rw [hitSockets_eq]
    exact physical_hit_bound g H B hB (rows_mem H i)
  exact refined_cluster_gain_count g t i j rank input C child height ordered weak strong nested start
    hq hK chk_fee lowMono hSrc chk blocks code (physicalRows_apart g H B)
    (physicalRows_listed g H B) (physicalRows_mem g H B hq grad) code_correct

end Lean2144209.Paired212

-- Source module: Paired144GainLift
namespace Lean2144209.Paired212
open Transfer
open scoped Classical

theorem rising_eq_parentRises {N k : Nat} {I : Type} [Fintype I] [DecidableEq I] (A : Arena N)
    (R : Fin k → RowSpec) (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool) (j : Fin k) :
    rising (composed A R rank) x j.val =
      parentRises A R (postAt rank (fun v b w => x ((v,b),w))) j := by
  classical
  ext z
  simp only [rising, parentRises, Finset.mem_filter, Finset.mem_univ, true_and]
  have he : @flip _ (Classical.decEq _) x {z} = flip x {z} :=
    congrArg (fun dec => @flip _ dec x {z}) (Subsingleton.elim _ _)
  rw [he, composed_flip]

/- A crossing witness inside an interval bounds the entire rising coordinate count. -/
theorem rising_of_witness {N k : Nat} {I : Type} [Fintype I] [DecidableEq I] (A : Arena N)
    (R : Fin k → RowSpec) (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool)
    {i a c j : Fin k} (hia : i ≤ a) (hcj : c ≤ j)
    (start : composed A R rank x < i.val+1) (amount : Nat)
    (check : gateRank A R (fun v b => rank (fun w => x ((v,b),w))) < a.val+1 →
        (parentRises A R (postAt rank (fun v b w => x ((v,b),w))) c).card ≤ amount) :
    (rising (composed A R rank) x j.val).card ≤ amount := by
  have hs : gateRank A R (fun v b => rank (fun w => x ((v,b),w))) < a.val+1 :=
    start.trans_le (Nat.succ_le_succ hia)
  apply (Finset.card_le_card (rising_antitone (composed A R rank) x hcj)).trans
  rw [rising_eq_parentRises]
  exact check hs

end Lean2144209.Paired212

-- Source module: Numeric144Marked
namespace Lean2144209.Numeric212
open Numeric

theorem max_some_le {xs : List Int} {x : Int} (hx : x ∈ xs) :
    ∃ y ∈ xs.max?, x ≤ y := by
  cases H : xs.max? with
  | none =>
    have h := List.max?_eq_none_iff.mp H
    simp [h] at hx
  | some y => exact ⟨y, by simp, (List.max?_eq_some_iff.mp H).2 x hx⟩

theorem markedFit_degreePrice {p : PairedFees} {m u n0 : Nat} {b : Bool} {v : HeadToken}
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
  obtain ⟨z,hz,hv⟩ := max_some_le mem
  have he : sc.max? = some z := hz
  refine ⟨z, List.mem_filterMap.mpr ⟨o,ho,?_⟩, hv⟩
  change sc.max?.map (o, ·) = some (v.degree,z)
  rw [he]
  rfl

/- Max-plus convolution at one fixed total degree. -/
/- Share each list suffix's maximum separately for every attainable degree. -/
theorem getD_ofFn {α : Type} {n i : Nat} (f : Fin n → α) (z : α) (hi : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,hi⟩ := by
  simp [Array.getD,hi]

theorem degreeConvolution_le (cap : Nat) (opts : Bool → List (Nat × Int))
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
    rw [getD_ofFn _ _ (by simpa using hcap)]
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
    obtain ⟨y,hy,hy'⟩ := max_some_le cand
    refine ⟨y,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,degreeConvolution,Option.mem_def]
      rw [getD_ofFn _ _ hpk]
      exact hy
    · simp only [List.map_cons,List.sum_cons]
      omega

/- A cheap bound that ignores the required total degree. -/
theorem independentMaximum_le (opts : List (Nat × Int)) (ws : List WeightedHead)
    (h : ∀ v ∈ ws, ∃ z : Int, (v.degree,z) ∈ opts ∧ v.surplus ≤ z) :
    ∃ z ∈ independentMaximum opts ws.length, totalSurplus ws ≤ z := by
  cases ws with
  | nil => exact ⟨0,rfl,by simp [totalSurplus]⟩
  | cons w ws =>
    obtain ⟨z,hz,_⟩ := h w (by simp)
    have hm : z ∈ opts.map Prod.snd := List.mem_map.mpr ⟨(w.degree,z),hz,rfl⟩
    obtain ⟨hi,hhi,_⟩ := max_some_le hm
    have E : (opts.map Prod.snd).max? = some hi := hhi
    refine ⟨((w::ws).length : Int)*hi,?_,?_⟩
    · simp [Option.mem_def,independentMaximum,E]
    · have H (v : WeightedHead) (hv : v ∈ w::ws) :
          (1 : Int)*v.surplus ≤ hi + 0*(v.degree : Int) := by
        obtain ⟨y,hy,hv⟩ := h v hv
        have hb := (List.max?_eq_some_iff.mp E).2 y
          (List.mem_map.mpr ⟨(v.degree,y),hy,rfl⟩)
        simpa using hv.trans hb
      simpa using sum_affine (w::ws) 1 0 hi H

theorem markedOK_empty {p : PairedFees} {bound : Nat} (h : markedOK p bound = true) :
    markedEmpty p ≤ bound := by
  unfold markedOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem markedFit_degreePriceJoint {p : PairedFees} {m u n0 : Nat} {b : Bool} {v : HeadToken}
    (hv : markedFit p m u n0 b v) :
    ∃ z : Int, (v.degree,z) ∈ degreePricesJoint p m u n0 b ∧ markedJointTokenScore p m u b v ≤ z := by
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
    if markedFit p m u n0 b w then some (markedJointTokenScore p m u b w) else none
  have mem : markedJointTokenScore p m u b v ∈ sc :=
    List.mem_filterMap.mpr ⟨k,hk,by
      change (if markedFit p m u n0 b ⟨o,o+k⟩ then
        some (markedJointTokenScore p m u b ⟨o,o+k⟩) else none) = _
      rw [eq, if_pos hv]⟩
  obtain ⟨z,hz,hv⟩ := max_some_le mem
  have he : sc.max? = some z := hz
  refine ⟨z, List.mem_filterMap.mpr ⟨o,ho,?_⟩, hv⟩
  change sc.max?.map (o, ·) = some (v.degree,z)
  rw [he]
  rfl

theorem markedOK_bound {p : PairedFees} {bound : Nat} (H : markedOK p bound = true)
    (gs ps : List HeadToken) (n0 : Nat)
    (hm : gs.length < 2*p.q+4) (hu : ps.length < 2*p.q+2)
    (hshape : feasibleShape p.q gs.length ps.length = true) (hpos : gs.length+ps.length ≠ 0)
    (hn0 : n0 ≤ p.K)
    (hdeg : (gs.map HeadToken.degree).sum + (ps.map HeadToken.degree).sum =
      tri (gs.length+ps.length))
    (hg : ∀ v ∈ gs, markedFit p gs.length ps.length n0 true v)
    (hp : ∀ v ∈ ps, markedFit p gs.length ps.length n0 false v) :
    (markedBase p gs.length n0 +
      (gs.map (markedTokenScore p gs.length ps.length true)).sum +
      (ps.map (markedTokenScore p gs.length ps.length false)).sum ≤ (bound : Int)) ∨
    (∃ jc : Nat, markedJointCap p gs.length ps.length = some jc ∧
      markedJointBase p jc gs.length n0 +
      (gs.map (markedJointTokenScore p gs.length ps.length true)).sum +
      (ps.map (markedJointTokenScore p gs.length ps.length false)).sum ≤ (bound : Int)) := by
  let G := gs.map fun v => (true, (⟨v.degree, markedTokenScore p gs.length ps.length true v⟩ : WeightedHead))
  let P := ps.map fun v => (false, (⟨v.degree, markedTokenScore p gs.length ps.length false v⟩ : WeightedHead))
  let cap := tri (gs.length+ps.length)+1
  let opts (b : Bool) := degreePrices p gs.length ps.length n0 b
  have ho (b : Bool) (v : WeightedHead) (hmem : (b,v) ∈ G ++ P) :
      ∃ z : Int, (v.degree,z) ∈ opts b ∧ v.surplus ≤ z := by
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact markedFit_degreePrice (hg w hw)
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact markedFit_degreePrice (hp w hw)
  by_cases quick : markedQuickOK p bound gs.length ps.length n0 = true
  · left
    let gW := gs.map fun v => (⟨v.degree, markedTokenScore p gs.length ps.length true v⟩ : WeightedHead)
    let pW := ps.map fun v => (⟨v.degree, markedTokenScore p gs.length ps.length false v⟩ : WeightedHead)
    have ng (v : WeightedHead) (hv : v ∈ gW) : ∃ z : Int,
        (v.degree,z) ∈ opts true ∧ v.surplus ≤ z := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact markedFit_degreePrice (hg w hw)
    have np (v : WeightedHead) (hv : v ∈ pW) : ∃ z : Int,
        (v.degree,z) ∈ opts false ∧ v.surplus ≤ z := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact markedFit_degreePrice (hp w hw)
    obtain ⟨g,hg',hl⟩ := independentMaximum_le (opts true) gW ng
    obtain ⟨u,hu',hr⟩ := independentMaximum_le (opts false) pW np
    have eg : independentMaximum (opts true) gs.length = some g := by
      simpa [gW,Option.mem_def] using hg'
    have ep : independentMaximum (opts false) ps.length = some u := by
      simpa [pW,Option.mem_def] using hu'
    have lim : markedBase p gs.length n0 + g + u ≤ (bound : Int) := by
      unfold markedQuickOK at quick
      change (match independentMaximum (opts true) gs.length,
        independentMaximum (opts false) ps.length with
        | some g, some u => decide (markedBase p gs.length n0 + g + u ≤ (bound : Int))
        | _, _ => true) = true at quick
      rw [eg,ep] at quick
      exact of_decide_eq_true quick
    simpa [gW,pW,totalSurplus,List.map_map,Function.comp_def] using
      (show markedBase p gs.length n0 + totalSurplus gW + totalSurplus pW ≤ (bound : Int) by omega)
  have hd : ((G++P).map fun k => k.2.degree).sum = tri (gs.length+ps.length) := by
    simpa [G,P,List.map_append,List.sum_append,Function.comp_def] using hdeg
  have hc : ((G++P).map fun k => k.2.degree).sum < cap := by
    rw [hd]; exact Nat.lt_succ_self _
  obtain ⟨z,hz,hs⟩ := degreeConvolution_le cap opts (G++P) ho hc
  have hmap : (G++P).map Prod.fst = List.replicate gs.length true ++ List.replicate ps.length false := by
    simp [G,P,List.map_append,Function.comp_def]
  have hopt : (fun b => if b then opts true else opts false) = opts := by
    funext b; cases b <;> rfl
  have hz' : markedMaximum p gs.length ps.length n0 = some z := by
    unfold markedMaximum
    change (degreeConvolution cap (fun b => if b then opts true else opts false)
      (List.replicate gs.length true ++ List.replicate ps.length false)).getD (cap-1) none = some z
    rw [hopt,← hmap, show cap-1 = tri (gs.length+ps.length) by simp [cap], ← hd]
    exact hz
  unfold markedOK at H
  simp only [Bool.and_eq_true] at H
  have C := of_allN (of_allN (of_allN H.2 hm) hu) (by omega : n0 < p.K+1)
  have hne0 : gs.length + ps.length ≠ 0 := hpos
  have qq : markedQuickOK p bound gs.length ps.length n0 = false := Bool.eq_false_iff.mpr quick
  unfold markedCase at C
  simp only [hne0, decide_false, hshape, qq, hz', Bool.or_false, Bool.not_true, ↓reduceIte] at C
  by_cases hStd : markedBase p gs.length n0 + z ≤ (bound : Int)
  · left
    have hs' : (gs.map (markedTokenScore p gs.length ps.length true)).sum +
        (ps.map (markedTokenScore p gs.length ps.length false)).sum ≤ z := by
      simpa [G,P,List.map_append,List.sum_append,Function.comp_def] using hs
    omega
  · right
    have hJnt : markedJointCase p bound gs.length ps.length n0 = true := by
      rw [decide_eq_false hStd] at C
      simpa using C
    unfold markedJointCase at hJnt
    cases hcap : markedJointCap p gs.length ps.length with
    | none => simp [hcap] at hJnt
    | some jc =>
      refine ⟨jc, rfl, ?_⟩
      let Gj := gs.map fun v => (true, (⟨v.degree, markedJointTokenScore p gs.length ps.length true v⟩ : WeightedHead))
      let Pj := ps.map fun v => (false, (⟨v.degree, markedJointTokenScore p gs.length ps.length false v⟩ : WeightedHead))
      let optsJ (b : Bool) := degreePricesJoint p gs.length ps.length n0 b
      have hoJ (b : Bool) (v : WeightedHead) (hmem : (b,v) ∈ Gj ++ Pj) :
          ∃ z : Int, (v.degree,z) ∈ optsJ b ∧ v.surplus ≤ z := by
        rcases List.mem_append.mp hmem with hmem | hmem
        · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          exact markedFit_degreePriceJoint (hg w hw)
        · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          exact markedFit_degreePriceJoint (hp w hw)
      have hdJ : ((Gj++Pj).map fun k => k.2.degree).sum = tri (gs.length+ps.length) := by
        simpa [Gj,Pj,List.map_append,List.sum_append,Function.comp_def] using hdeg
      have hcJ : ((Gj++Pj).map fun k => k.2.degree).sum < cap := by
        rw [hdJ]; exact Nat.lt_succ_self _
      obtain ⟨zj,hzj,hsj⟩ := degreeConvolution_le cap optsJ (Gj++Pj) hoJ hcJ
      have hmapJ : (Gj++Pj).map Prod.fst = List.replicate gs.length true ++ List.replicate ps.length false := by
        simp [Gj,Pj,List.map_append,Function.comp_def]
      have hoptJ : (fun b => if b then optsJ true else optsJ false) = optsJ := by
        funext b; cases b <;> rfl
      have hzj' : markedJointMaximum p gs.length ps.length n0 = some zj := by
        unfold markedJointMaximum
        change (degreeConvolution cap (fun b => if b then optsJ true else optsJ false)
          (List.replicate gs.length true ++ List.replicate ps.length false)).getD (cap-1) none = some zj
        rw [hoptJ, ← hmapJ, show cap-1 = tri (gs.length+ps.length) by simp [cap], ← hdJ]
        exact hzj
      simp only [hcap, hzj', decide_eq_true_eq] at hJnt
      have hsj' : (gs.map (markedJointTokenScore p gs.length ps.length true)).sum +
          (ps.map (markedJointTokenScore p gs.length ps.length false)).sum ≤ zj := by
        simpa [Gj,Pj,List.map_append,List.sum_append,Function.comp_def] using hsj
      omega

end Lean2144209.Numeric212

-- Source module: Numeric144PairedGain
namespace Lean2144209.Numeric212
open Numeric

theorem nonuniformGain_fields {t : Nat} {a c : Fin 12} (h : nonuniformGainOK t a c = true) :
    let p := witnessFees t a c
    let amount := pairedGainBound t a c
    highChargeOK t a c (pairedCharge t a c) = true ∧ p.converted ≤ p.external ∧
      (∀ d ≤ p.q, p.low (d+1) ≤ p.low d) ∧
      (if p.q ≤ 1 then Refined.clusterOK p (Refined.convertedOneFee t c) amount else markedOK p amount) = true := by
  unfold nonuniformGainOK at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,fun _ hd => of_decide_eq_true (of_allN h.1.2 (by omega)),h.2⟩

end Lean2144209.Numeric212

-- Source module: Numeric144MarkedFast
namespace Lean2144209.Numeric212
open Numeric

end Lean2144209.Numeric212

-- Source module: Numeric144PairedCheck1
namespace Lean2144209.Numeric212

theorem pairedChecked1 (code : Nat) (h : code ∈ pairedCodes1) :
    pairedGainOK 1 (gainA code) (gainC code) = true :=
  SensitivityCampaign.pairedNumeric2144209_1.1 code h

theorem pairedChecked2 (code : Nat) (h : code ∈ pairedCodes2) :
    pairedGainOK 2 (gainA code) (gainC code) = true :=
  SensitivityCampaign.pairedNumeric2144209_2.1 code h

theorem pairedChecked3 (code : Nat) (h : code ∈ pairedCodes3) :
    pairedGainOK 3 (gainA code) (gainC code) = true :=
  SensitivityCampaign.pairedNumeric2144209_3.1 code h

theorem pairedChecked4 (code : Nat) (h : code ∈ pairedCodes4) :
    pairedGainOK 4 (gainA code) (gainC code) = true :=
  SensitivityCampaign.pairedNumeric2144209_4.1 code h

-- Elab.async enabled for parallel elaboration
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pairedCodes : Nat → List Nat
  | 1 => pairedCodes1
  | 2 => pairedCodes2
  | 3 => pairedCodes3
  | 4 => pairedCodes4
  | _ => []

def witnessOK (t : Nat) (i j : Fin 12) : Prop :=
  let g := gainWitness t i j
  let a := gainA g
  let c := gainC g
  i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ g ∈ pairedCodes t ∧ pairedGainBound t a c ≤ up (t+1) i j

instance (t : Nat) (i j : Fin 12) : Decidable (witnessOK t i j) := by
  unfold witnessOK
  infer_instance

theorem wit1 : ∀ i j : Fin 12, i ≤ j → witnessOK 1 i j := by decide +kernel
theorem wit2 : ∀ i j : Fin 12, i ≤ j → witnessOK 2 i j := by decide +kernel
theorem wit3 : ∀ i j : Fin 12, i ≤ j → witnessOK 3 i j := by decide +kernel
theorem wit4 : ∀ i j : Fin 12, i ≤ j → witnessOK 4 i j := by decide +kernel

theorem paired_gain_witness {t : Nat} (ht : t < 5) (hp : t%5 ≠ 0)
    {i j : Fin 12} (hij : i ≤ j) :
    ∃ a c : Fin 12, i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ pairedGainOK t a c = true ∧
      pairedGainBound t a c ≤ up (t+1) i j := by
  let g := gainWitness t i j
  let a := gainA g
  let c := gainC g
  have hs : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  have W : witnessOK t i j := by
    rcases hs with rfl | rfl | rfl | rfl
    · exact wit1 i j hij
    · exact wit2 i j hij
    · exact wit3 i j hij
    · exact wit4 i j hij
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ g ∈ pairedCodes t ∧ _ at W
  obtain ⟨hia,hac,hcj,hm,hbd⟩ := W
  refine ⟨a,c,hia,hac,hcj,?_,hbd⟩
  rcases hs with rfl | rfl | rfl | rfl
  · exact pairedChecked1 g hm
  · exact pairedChecked2 g hm
  · exact pairedChecked3 g hm
  · exact pairedChecked4 g hm

end Lean2144209.Numeric212

-- Source module: Concrete144PairedRise
namespace Lean2144209.Concrete212

open Graph212 Numeric212 Paired212
open scoped Classical

set_option maxHeartbeats 625000

theorem sourceCap_le_pack (t : Nat) : source1 t ≤ pack t := by
  let p : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  have h : ∀ i : Fin 5, source1 i ≤ pack i := by decide +kernel
  simpa [source1, pack, p] using h p

/- A marked upward crossing, after fixing the two nested recipe levels. -/
def MarkedRise212 {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) : Prop :=
  ∀ {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (C : Nat)
    (_height : ∀ w, rank w ≤ 12)
    (_child : BoundsProfile 12 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Rows G d × Bool) × I) → Bool) (a c : Fin 12), a ≤ c →
    1 < (entries t c).quota → nonuniformGainOK t a c = true →
    let A := arena (d:=d) g
    composed A (recipe t) rank x < a.val+1 →
    (rising (composed A (recipe t) rank) x c.val).card ≤ C*pairedGainBound t a c

/- Lift the verified raw bounds to arbitrary rank intervals. -/
theorem pairedRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (ht : t < 5) (hp : t%5 ≠ 0)
    (caps : PairedCaps212 g t) (marked : MarkedRise212 (d:=d) g t) : PairedRise212 (d := d) g t := by
  classical
  intro I _ rank C height child x i j ij start
  obtain ⟨a,c,ia,ac,cj,checked,amount⟩ := paired_gain_witness ht hp ij
  let A := arena (d:=d) g
  let R := recipe t
  let input := fun v b w => x ((v,b),w)
  have old : composed A R rank x < a.val+1 :=
    start.trans_le (Nat.succ_le_succ ia)
  have bill : (rising (composed A R rank) x c.val).card ≤ C*pairedGainBound t a c := by
    unfold pairedGainOK at checked
    by_cases uniform : 5 ≤ (entries t c).quota
    · rw [if_pos uniform] at checked
      exact pairedUniformRise g t hp caps.ordinary rank height C child x ac uniform checked old
    · rw [if_neg uniform] at checked
      by_cases cluster : (entries t c).quota ≤ 1
      · rw [rising_eq_parentRises]
        obtain ⟨charge,_,mono,hcheck⟩ := nonuniformGain_fields checked
        rw [if_pos (show (witnessFees t a c).q ≤ 1 from cluster)] at hcheck
        exact refined_cluster_gain g t a c rank input C child height
          (recipe_entries t hp a c ac) (recipe_regular t hp a) (recipe_regular t hp c)
          (recipe_nested A t hp) old cluster caps.ordinary charge (mono 0 (Nat.zero_le _))
          (caps.bySourceCount a c (pairedCharge t a c)) hcheck
      · exact marked rank C height child x a c ac (by omega) checked old
  exact (Finset.card_le_card (rising_antitone (composed A R rank) x cj)).trans
    (bill.trans (Nat.mul_le_mul_left _ amount))

end Lean2144209.Concrete212

-- Source module: Paired144MarkedEnvelope
/-! The marked upper envelope for high-row charges and low-tier capacities. -/
namespace Lean2144209.Paired212

open scoped BigOperators
open Numeric212 (PairedFees)

def markedLowBase (p : PairedFees) : Nat :=
  ∑ t ∈ Finset.range (p.q+1), ((2*t+1)*p.K)*p.weight t

def markedRow (p : PairedFees) (m u : Nat) (b : Bool) (tk : Numeric.HeadToken) : Int :=
  ((p.charge b tk.failures (Numeric.hitCap m u tk.degree b)).getD 0 : Nat) +
    (if b then (tk.failures-tk.degree)*p.external else 0 : Nat) -
    (∑ r ∈ Finset.Ico 1 (p.q+1), ((if tk.degree ≤ r then
      p.K-p.J-(tk.failures-r) else 0)*p.weight r) : Nat)

def markedBase (p : PairedFees) (m n0 : Nat) : Int :=
  (n0 * p.weight 0 : Nat) +
    (∑ t ∈ Finset.Ico 1 (p.q+1), ((2*t+1)*p.K)*p.weight t : Nat) -
    (m*(n0-p.J)*(p.external-p.converted) : Nat)

def markedFits (p : PairedFees) (m u n0 : Nat) (b : Bool) (tk : Numeric.HeadToken) : Prop :=
  tk.degree ≤ m+u-1 ∧ tk.degree ≤ p.q+(if b then 1 else 0) ∧
  tk.degree ≤ tk.failures ∧ tk.failures ≤ p.q+1 ∧
  n0 ≤ p.J + (tk.failures-tk.degree) ∧
  (p.charge b tk.failures (Numeric.hitCap m u tk.degree b)).isSome

def markedJointRow (p : PairedFees) (m u : Nat) (b : Bool) (tk : Numeric.HeadToken) : Int :=
  ((p.charge b tk.failures (Numeric.hitCap m u tk.degree b)).getD 0 : Nat) +
    (if b then (tk.failures-tk.degree)*p.external else 0 : Nat) -
    (∑ r ∈ Finset.Ico 2 (p.q+1), ((if tk.degree ≤ r then
      p.K-p.J-(tk.failures-r) else 0)*p.weight r) : Nat)

def markedJointBase' (p : PairedFees) (jc m n0 : Nat) : Int :=
  ((n0 * p.weight 0 + (jc - n0) * p.weight 1 +
    ∑ t ∈ Finset.Ico 2 (p.q+1), ((2*t+1)*p.K)*p.weight t : Nat) : Int) -
    (m*(n0-p.J)*(p.external-p.converted) : Nat)

structure MarkedEnvelope (p : PairedFees) (amount : Nat) : Prop where
  empty : markedLowBase p - p.K * min (p.weight 0) (p.weight 1) ≤ amount
  marked : ∀ (gs ps : List Numeric.HeadToken) (n0 : Nat),
    gs.length < 2*p.q+4 → ps.length < 2*p.q+2 →
    Numeric.feasibleShape p.q gs.length ps.length = true →
    n0 ≤ p.K → 0 < gs.length + ps.length →
    (gs.map Numeric.HeadToken.degree).sum + (ps.map Numeric.HeadToken.degree).sum =
      Numeric.tri (gs.length+ps.length) →
    (∀ v∈gs, markedFits p gs.length ps.length n0 true v) →
    (∀ v∈ps, markedFits p gs.length ps.length n0 false v) →
    (markedBase p gs.length n0 +
      (gs.map (markedRow p gs.length ps.length true)).sum +
      (ps.map (markedRow p gs.length ps.length false)).sum ≤ (amount : Int)) ∨
    (∃ jc : Nat, Numeric212.markedJointCap p gs.length ps.length = some jc ∧
      markedJointBase' p jc gs.length n0 +
      (gs.map (markedJointRow p gs.length ps.length true)).sum +
      (ps.map (markedJointRow p gs.length ps.length false)).sum ≤ (amount : Int))

end Lean2144209.Paired212

-- Source module: Paired144MarkedVerify
/-! The computed marked envelope checks the same finite sums used in the row proof. -/
namespace Lean2144209.Paired212

open scoped BigOperators
open Numeric212 (PairedFees)

theorem sum_range_list (q : Nat) (f : Nat → Nat) :
    (∑ t ∈ Finset.range q, f t) = ((List.range q).map f).sum := by
  rw [← List.toFinset_range, List.sum_toFinset f List.nodup_range]

theorem sum_Ico_list (q : Nat) (f : Nat → Nat) :
    (∑ t ∈ Finset.Ico 1 (q+1), f t) = ((List.range q).map (fun r => f (r+1))).sum := by
  rw [Finset.sum_Ico_eq_sum_range, show q+1-1=q by omega, sum_range_list]
  simp only [Nat.add_comm 1]

theorem markedRow_eq (p : PairedFees) (m u : Nat) (b : Bool) (tok : Numeric.HeadToken) :
    markedRow p m u b tok = Numeric212.markedTokenScore p m u b tok := by
  unfold markedRow Numeric212.markedTokenScore Numeric212.markedDiscount
  rw [sum_Ico_list]


theorem markedBase_eq (p : PairedFees) (m n0 : Nat) :
    markedBase p m n0 = Numeric212.markedBase p m n0 := by
  unfold markedBase Numeric212.markedBase
  rw [sum_Ico_list]
  push_cast
  rfl

theorem sum_Ico2_list (q : Nat) (f : Nat → Nat) :
    (∑ t ∈ Finset.Ico 2 (q+1), f t) = ((List.range (q-1)).map (fun r => f (r+2))).sum := by
  by_cases hq : 1 ≤ q
  · rw [Finset.sum_Ico_eq_sum_range, show q+1-2 = q-1 by omega, sum_range_list]
    simp only [Nat.add_comm 2]
  · have hq0 : q = 0 := by omega
    subst hq0
    simp

theorem markedJointRow_eq (p : PairedFees) (m u : Nat) (b : Bool) (tok : Numeric.HeadToken) :
    markedJointRow p m u b tok = Numeric212.markedJointTokenScore p m u b tok := by
  unfold markedJointRow Numeric212.markedJointTokenScore Numeric212.markedDiscount
  rw [sum_Ico2_list]

theorem markedJointBase'_eq (p : PairedFees) (jc m n0 : Nat) :
    markedJointBase' p jc m n0 = Numeric212.markedJointBase p jc m n0 := by
  unfold markedJointBase' Numeric212.markedJointBase
  rw [sum_Ico2_list]

theorem marked_envelope_of_check {p : PairedFees} {bound : Nat} (chk : Numeric212.markedOK p bound = true) :
    MarkedEnvelope p bound where
  empty := by
    have h := Numeric212.markedOK_empty chk
    simpa [markedLowBase, sum_range_list, Numeric212.markedEmpty] using h
  marked gs ps n0 hm hp hShape hn0 hPos hDeg hg hPure := by
    have eq (b : Bool) : markedRow p gs.length ps.length b =
        Numeric212.markedTokenScore p gs.length ps.length b :=
      funext (markedRow_eq p gs.length ps.length b)
    have eqJ (b : Bool) : markedJointRow p gs.length ps.length b =
        Numeric212.markedJointTokenScore p gs.length ps.length b :=
      funext (markedJointRow_eq p gs.length ps.length b)
    rw [markedBase_eq, eq true, eq false]
    rcases Numeric212.markedOK_bound chk gs ps n0 hm hp hShape (by omega) hn0 hDeg hg hPure with hStd | ⟨jc, hjc, hJnt⟩
    · exact Or.inl hStd
    · refine Or.inr ⟨jc, hjc, ?_⟩
      rw [markedJointBase'_eq, eqJ true, eqJ false]
      exact hJnt

end Lean2144209.Paired212

-- Source module: Paired144HighGeom
namespace Lean2144209.Paired212
open Graph212
open scoped Classical BigOperators

/- The underlying tournament forgets which sockets a physical arc tests. -/
def skeleton {N : Nat} (A : Arena N) : Lean2144209.Arena N where
  arrows := arrows A
  selector := fun _ _ => none
  loopless v := by
    intro h
    obtain ⟨b,hb⟩ := mem_arrows.mp h
    exact A.loopless v b hb

theorem arena_tournament {G d : Nat} [NeZero G] (g : Signed G) :
    Transfer.Tournament (skeleton (arena (d:=d) g)) :=
  ⟨fun _ _ => arena_arrows_asymm,fun _ _ => arena_arrows_total⟩

section
variable {G d : Nat} [NeZero G] (g : Signed G)
  (x : Rows G d → Bool → Nat) (c : RowSpec)

local notation "A" => arena (d:=d) g
local notation "H" => highCandidates A x c
local notation "B" => guardCandidates A x c

noncomputable def ordinaryDegree (v : Rows G d) : Nat :=
  (arrows A v ∩ H).card

noncomputable def ordinaryHits (v : Rows G d) : Nat :=
  min 2 (min ((B).card - (if v ∈ B then 1 else 0)) ((H).card-1-ordinaryDegree g x c v))

theorem ordinary_degree_card (v : Rows G d) : ordinaryDegree g x c v = (paidSlots g x c false v).card :=
  (paid_card_rep g x c v).symm

theorem ordinary_degrees_sum :
    ∑ v ∈ H, ordinaryDegree g x c v = Numeric.tri (H).card :=
  Transfer.high_degrees_sum (arena_tournament (d:=d) g) H

theorem ordinary_hit_cap (hB : B ⊆ H) {v : Rows G d} (hv : v ∈ H) :
    (hitSockets A x (paidSlots g x c false) c v).card ≤ ordinaryHits g x c v ∧
      ordinaryHits g x c v < 3 := by
  obtain ⟨b1,b2⟩ := Transfer.incoming_card_limit (arena_tournament (d:=d) g) hB hv
  have h := paid_hit_card g x c v
  refine ⟨le_min ((le_min_iff.mp h).1) (le_min ((le_min_iff.mp h).2.trans b1)
    ((le_min_iff.mp h).2.trans b2)), ?_⟩
  exact (Nat.min_le_left _ _).trans_lt (by decide)

theorem ordinary_degree_size {v : Rows G d} (hv : v ∈ H) :
    ordinaryDegree g x c v ≤ (H).card-1 := by
  have hs : arrows A v ∩ H ⊆ (H).erase v := by
    intro w hw
    obtain ⟨ha,hh⟩ := Finset.mem_inter.mp hw
    have hn : w ≠ v := fun he => (skeleton A).loopless v (he ▸ ha)
    exact Finset.mem_erase.mpr ⟨hn,hh⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hv] at h
  exact h

theorem ordinary_parts (hB : B ⊆ H) :
    (B).card + (H \ B).card = (H).card := by
  rw [Finset.card_sdiff_of_subset hB]
  have h := Finset.card_le_card hB
  omega

theorem ordinary_hits_eq (hB : B ⊆ H) (v : Rows G d) :
    ordinaryHits g x c v =
      Numeric.hitCap (B).card (H \ B).card (ordinaryDegree g x c v) (decide (v ∈ B)) := by
  simp only [ordinaryHits, Numeric.hitCap, ordinary_parts g x c hB, decide_eq_true_eq]

theorem ordinary_degree_le_fail (v : Rows G d) :
    ordinaryDegree g x c v ≤ failCount A c x v := by
  rw [ordinary_degree_card]
  exact paid_card_le_fail _ _ _ _ _

theorem ordinary_grade_quota {v : Rows G d} (hv : v ∈ H) :
    failCount A c x v ≤ c.quota + if v ∈ B then 1 else 0 := by
  by_cases hb : v ∈ B
  · have h := (Finset.mem_filter.mp hb).2
    have h1 := h.1
    have h2 := h.2.1
    simp only [if_pos hb]
    omega
  · have h := (Finset.mem_filter.mp hv).2.2.resolve_right
      (fun hg => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
    simpa [hb] using h.1

theorem ordinary_shape (hB : B ⊆ H) :
    (B).card < 2*c.quota+4 ∧ (H \ B).card < 2*c.quota+2 ∧
      Numeric.feasibleShape c.quota (B).card (H \ B).card = true := by
  let P := H \ B
  have eq := ordinary_parts g x c hB
  have hP : P ⊆ H := Finset.sdiff_subset
  have fg : ∀ v ∈ B, ordinaryDegree g x c v ≤ c.quota+1 := by
    intro v hv
    have h := ordinary_grade_quota g x c (hB hv)
    exact (ordinary_degree_le_fail g x c v).trans (by simpa [hv] using h)
  have fp : ∀ v ∈ P, ordinaryDegree g x c v ≤ c.quota := by
    intro v hv
    have h := ordinary_grade_quota g x c (hP hv)
    exact (ordinary_degree_le_fail g x c v).trans (by simpa [(Finset.mem_sdiff.mp hv).2] using h)
  have psize : P.card ≤ 2*c.quota+1 :=
    Transfer.all_lengths (arena_tournament (d:=d) g) P _ (by
      intro v hv
      exact (Finset.card_le_card (Finset.inter_subset_inter_left hP)).trans (fp v hv))
  have hsize : (H).card ≤ 2*(c.quota+1)+1 :=
    Transfer.all_lengths (arena_tournament (d:=d) g) H _ (by
      intro v hv
      by_cases h : v ∈ B
      · exact fg v h
      · exact (fp v (Finset.mem_sdiff.mpr ⟨hv,h⟩)).trans (Nat.le_succ _))
  have htr : Numeric.tri (H).card ≤ (B).card*(c.quota+1)+P.card*c.quota := by
    calc
      _ = ∑ v ∈ H, ordinaryDegree g x c v := (ordinary_degrees_sum g x c).symm
      _ = (∑ v ∈ P, ordinaryDegree g x c v) + ∑ v ∈ B, ordinaryDegree g x c v :=
        (Finset.sum_sdiff hB).symm
      _ ≤ (∑ _ ∈ P, c.quota) + ∑ _ ∈ B, (c.quota+1) :=
        Nat.add_le_add (Finset.sum_le_sum fp) (Finset.sum_le_sum fg)
      _ = _ := by simp [Nat.add_comm]
  change (B).card < 2*c.quota+4 ∧ P.card < 2*c.quota+2 ∧ Numeric.feasibleShape c.quota (B).card P.card = true
  refine ⟨by have := Finset.card_le_card hB; omega, by omega,?_⟩
  have he : (B).card + P.card = (H).card := eq
  unfold Numeric.feasibleShape
  rw [he]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega,htr⟩

end
end Lean2144209.Paired212

-- Source module: Paired144MarkedGain
/-! The marked positive-tier transfer connects row geometry to a
finite envelope on the multiset of high-row degrees and charges. -/
namespace Lean2144209.Paired212

open Graph212 Transfer
open scoped Classical BigOperators

open Numeric212 (PairedFees)

theorem maxN_upper {n : Nat} (f : Nat → Nat) {m : Nat} (h : ∀ i < n, f i ≤ m) :
    Numeric.maxN n f ≤ m := by
  have aux (xs : List Nat) (g : ∀ i∈xs, f i ≤ m) (z : Nat) (hz : z ≤ m) :
      xs.foldl (fun a i => max a (f i)) z ≤ m := by
    induction xs generalizing z with
    | nil => exact hz
    | cons x xs ih =>
      exact ih (fun i hi => g i (by simp [hi])) _ (max_le hz (g x (by simp)))
  exact aux _ (fun i hi => h i (List.mem_range.mp hi)) _ (Nat.zero_le _)

theorem tailFee_antitone (down : Nat → Nat → Nat) (g : Nat) {i j : Nat} (h : i ≤ j) :
    tailFee down g j ≤ tailFee down g i := by
  unfold tailFee
  apply maxN_upper
  intro k hk
  have he : i+(j+k-i) = j+k := by omega
  rw [← he]
  exact Numeric.le_maxN (n := 12-i) (i := j+k-i) (fun s => down g (i+s)) (by omega)

theorem combine_marked
    {actual high ext w0 pos save discount highG highP saveG saveP bound : Int}
    (paid : actual ≤ high + ext + w0 + pos - save - discount)
    (num : w0 + pos - discount + (highG + ext - saveG) + (highP - saveP) ≤ bound)
    (hs : highG + highP = high) (ss : saveG + saveP = save) : actual ≤ bound := by
  omega

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


theorem marked_tier_bill_joint {V : Type} [DecidableEq V]
    (S H G : Finset V) (grade : V → Nat) (q K J jc ext conv : Nat)
    (lo : Nat → Nat) (res rep high : V → Nat) (save : Nat → V → Nat)
    (hq : 1 ≤ q)
    (hgrade : ∀ v ∈ S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hz : lo (q+1) = 0)
    (hcap1 : tierPopulation S grade 0 + tierPopulation S grade 1 ≤ jc)
    (hcap : ∀ t, 2 ≤ t → t ≤ q →
      tierPopulation S grade t + ∑ v ∈ H, save t v ≤ (2*t+1)*K)
    (he : ∀ v ∈ G, rep v ≤ res v)
    (hjoint : ∀ v ∈ G, tierPopulation S grade 0 ≤ J + rep v)
    (hc : conv ≤ ext) :
    (((∑ v ∈ S, lo (grade v)) + ∑ v ∈ H, high v) +
      ∑ v ∈ G, ((res v - rep v)*ext + rep v*conv) : Nat) ≤
      (↑(∑ v ∈ H, high v) : Int) + ↑(∑ v ∈ G, res v*ext) +
      ((tierPopulation S grade 0 * tierWeight lo 0 +
        (jc - tierPopulation S grade 0) * tierWeight lo 1 +
        ∑ r ∈ Finset.Ico 2 (q+1), ((2*r+1)*K)*tierWeight lo r : Nat) : Int) -
      (∑ v ∈ H, ∑ r ∈ Finset.Ico 2 (q+1), (save r v : Int) * (tierWeight lo r : Int)) -
      (G.card*(tierPopulation S grade 0 - J)*(ext - conv) : Nat) := by
  have htier := tier_cost S grade q lo hgrade hmono hz
  have hsplit : ∑ r ∈ Finset.range (q+1), tierPopulation S grade r * tierWeight lo r =
      tierPopulation S grade 0 * tierWeight lo 0 +
      tierPopulation S grade 1 * tierWeight lo 1 +
      ∑ r ∈ Finset.Ico 2 (q+1), tierPopulation S grade r * tierWeight lo r :=
    split_second q hq (fun r => tierPopulation S grade r * tierWeight lo r)
  have h1 : tierPopulation S grade 1 ≤ jc - tierPopulation S grade 0 := by omega
  have h2 : ∑ r ∈ Finset.Ico 2 (q+1), tierPopulation S grade r * tierWeight lo r +
      ∑ r ∈ Finset.Ico 2 (q+1), (∑ v ∈ H, save r v) * tierWeight lo r ≤
      ∑ r ∈ Finset.Ico 2 (q+1), ((2*r+1)*K) * tierWeight lo r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (hcap r (Finset.mem_Ico.mp hr).1 (by have := (Finset.mem_Ico.mp hr).2; omega))
  have hG : (∑ v ∈ G, ((res v - rep v)*ext + rep v*conv)) +
      G.card*(tierPopulation S grade 0 - J)*(ext - conv) ≤ ∑ v ∈ G, res v*ext := by
    have hpt : ∀ v ∈ G, ((res v - rep v)*ext + rep v*conv) +
        (tierPopulation S grade 0 - J)*(ext - conv) ≤ res v * ext := by
      intro v hv
      have hr := he v hv
      have hj := hjoint v hv
      have hrep : tierPopulation S grade 0 - J ≤ rep v := by omega
      have h1' : (res v - rep v)*ext + rep v*conv + rep v*(ext - conv) = res v * ext := by
        have hmul : rep v * conv + rep v * (ext - conv) = rep v * ext := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hc]
        rw [Nat.add_assoc, hmul, ← Nat.add_mul, Nat.sub_add_cancel hr]
      have h2' : (tierPopulation S grade 0 - J)*(ext - conv) ≤ rep v*(ext - conv) :=
        Nat.mul_le_mul_right _ hrep
      omega
    calc
      (∑ v ∈ G, ((res v - rep v)*ext + rep v*conv)) +
          G.card*(tierPopulation S grade 0 - J)*(ext - conv)
        = (∑ v ∈ G, ((res v - rep v)*ext + rep v*conv)) +
          ∑ _ ∈ G, (tierPopulation S grade 0 - J)*(ext - conv) := by
          simp [Nat.mul_assoc]
      _ = ∑ v ∈ G, (((res v - rep v)*ext + rep v*conv) +
          (tierPopulation S grade 0 - J)*(ext - conv)) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ v ∈ G, res v * ext := Finset.sum_le_sum hpt
  have hnat :
      (((∑ v ∈ S, lo (grade v)) + ∑ v ∈ H, high v) +
        ∑ v ∈ G, ((res v - rep v)*ext + rep v*conv)) +
      ((∑ r ∈ Finset.Ico 2 (q+1), (∑ v ∈ H, save r v)*tierWeight lo r) +
        G.card*(tierPopulation S grade 0 - J)*(ext - conv)) ≤
      (∑ v ∈ H, high v) + (∑ v ∈ G, res v*ext) +
      (tierPopulation S grade 0 * tierWeight lo 0 +
        (jc - tierPopulation S grade 0) * tierWeight lo 1 +
        ∑ r ∈ Finset.Ico 2 (q+1), ((2*r+1)*K)*tierWeight lo r) := by
    rw [htier, hsplit]
    have hm1 := Nat.mul_le_mul_right (tierWeight lo 1) h1
    omega
  have hp' : (↑((((∑ v ∈ S, lo (grade v)) + ∑ v ∈ H, high v) +
        ∑ v ∈ G, ((res v - rep v)*ext + rep v*conv)) +
      ((∑ r ∈ Finset.Ico 2 (q+1), (∑ v ∈ H, save r v)*tierWeight lo r) +
        G.card*(tierPopulation S grade 0 - J)*(ext - conv))) : Int) ≤
      ↑((∑ v ∈ H, high v) + (∑ v ∈ G, res v*ext) +
      (tierPopulation S grade 0 * tierWeight lo 0 +
        (jc - tierPopulation S grade 0) * tierWeight lo 1 +
        ∑ r ∈ Finset.Ico 2 (q+1), ((2*r+1)*K)*tierWeight lo r)) := Int.ofNat_le.mpr hnat
  push_cast at hp' ⊢
  have hsum :
      (∑ r ∈ Finset.Ico 2 (q+1), (∑ v ∈ H, (save r v : Int))*(tierWeight lo r : Int)) =
      (∑ v ∈ H, ∑ r ∈ Finset.Ico 2 (q+1), (save r v : Int) * (tierWeight lo r : Int)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum] at hp'
  omega

theorem paidSlots_true_card {G d : Nat} [NeZero G] (g : Signed G)
    (x : Rows G d → Bool → Nat) (c : RowSpec) (v : Rows G d) :
    (paidSlots g x c true v).card =
      (arrows (arena g) v ∩ highCandidates (arena g) x c).card +
      ((arrows (arena g) v ∩ highCandidates (arena g) x c).filter
        (fun w => rowGroup w = rowGroup v)).card := by
  classical
  let A := arena (d:=d) g
  let H := highCandidates A x c
  let S := paidSlots g x c true v
  let S0 := paidSlots g x c false v
  let S1 := S \ S0
  have hsub : S0 ⊆ S := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1, Or.inl rfl⟩
  have hcard : S.card = S0.card + S1.card := by
    exact (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (Nat.add_comm _ _)
  rw [hcard, paid_card_rep]
  congr 1
  have hbij : S1 = ((arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v)).image (fun w => (w, true)) := by
    ext ⟨w, b⟩
    simp only [S1, S, S0, paidSlots, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image,
      Finset.mem_inter, mem_arrows]
    constructor
    · rintro ⟨⟨hsl, hw, _⟩, hnot⟩
      have hb : b = true := by
        cases b
        · exact (hnot ⟨hsl, hw, Or.inr (Or.inr rfl)⟩).elim
        · rfl
      have hgrp : rowGroup w = rowGroup v := by
        by_contra hne
        exact hnot ⟨hsl, hw, Or.inr (Or.inl hne)⟩
      exact ⟨w, ⟨⟨⟨b, hsl⟩, hw⟩, hgrp⟩, by simp [hb]⟩
    · rintro ⟨w', ⟨⟨⟨b', hsl'⟩, hw'⟩, hgrp⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hsl_true : (w', true) ∈ A.slots v := by
        rcases mem_slots.mp hsl' with hg | ⟨he, hf⟩
        · simp [hgrp, g.label_zero] at hg
        · exact mem_slots.mpr (Or.inr ⟨he, hf⟩)
      refine ⟨⟨hsl_true, hw', Or.inl True.intro⟩, ?_⟩
      rintro ⟨_, _, hfalse⟩
      rcases hfalse with h1 | h2 | h3
      · cases h1
      · exact h2 hgrp
      · cases h3
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]

theorem marked_joint_q2_bound {G d : Nat} [NeZero G] (g : Signed G)
    (t : Nat) (x : Rows G d → Bool → Nat) (c : RowSpec)
    (K J1 J2 J3 : Nat)
    (rc : Transfer.Regular c)
    (hq : c.quota = 2)
    (hK : ∀ U, g.coherent U → U.card ≤ K)
    (hJ1 : ∀ M U, g.coherent U → g.sourced M U → M.Nonempty → U.card ≤ J1)
    (hJ2 : ∀ M U, g.coherent U → g.sourced M U → 2 ≤ M.card → U.card ≤ J2)
    (hJ3 : ∀ M U, g.coherent U → g.sourced M U → 3 ≤ M.card → U.card ≤ J3)
    {jc : Nat} (hjc : (if c.quota = 2 ∧ (guardCandidates (arena g) x c).card +
      ((highCandidates (arena g) x c) \ (guardCandidates (arena g) x c)).card = 3 then
        some (K + max (2 * J1 + 1) (2 * J2 + 5))
      else if c.quota = 2 ∧ (guardCandidates (arena g) x c).card +
      ((highCandidates (arena g) x c) \ (guardCandidates (arena g) x c)).card = 4 then
        some (K + (2 * J2 + 3))
      else none) = some jc) :
    (lowPrefix g x c 0).card + (lowPrefix g x c 1).card ≤ jc := by
  classical
  set A := arena (d:=d) g
  set H := highCandidates A x c
  set B := guardCandidates A x c
  set S := lowPrefix g x c 1
  set Z := lowPrefix g x c 0
  have hB : B ⊆ H := guard_subset_high g x c rc
  have hParts : B.card + (H \ B).card = H.card := ordinary_parts g x c hB
  have hH_cases : (H.card = 3 ∧ jc = K + max (2 * J1 + 1) (2 * J2 + 5)) ∨ (H.card = 4 ∧ jc = K + (2 * J2 + 3)) := by
    rw [hParts, hq] at hjc
    split_ifs at hjc with h3 h4
    · left; exact ⟨h3.2, by simpa using hjc.symm⟩
    · right; exact ⟨h4.2, by simpa using hjc.symm⟩
  let e (v : Rows G d) : Nat := failCount A c x v - (paidSlots g x c true v).card
  have hZeq : S.filter (fun v => failCount A c x v = 0) = Z := by
    ext v
    simp only [S, Z, lowPrefix, Finset.mem_filter, Nat.le_zero]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, by omega⟩, h.2⟩
  have hpack (M : Finset (Rows G d)) (hMH : M ⊆ H) (hJ : Nat)
      (hcapM : ∀ U, g.coherent U → g.sourced (M.image rowGroup) U → U.card ≤ hJ) :
      Z.card + S.card ≤ K + 2 * hJ + ∑ v ∈ M, e v := by
    have hb := marked_joint_pack (g:=g) (x:=x) (c:=c) (S:=S) (M:=M) K hJ hK hcapM
      ((low_prefix_disjoint g x c 1).symm.mono_left hMH)
      (fun v hv => prefix_active g x c rc hv)
      (fun v hv => high_full g x c (hMH hv))
      (fun v hv => (Finset.mem_filter.mp hv).2) e
      (fun v _ => (convertedTier_conflict_le g x c true 1 v).trans (convertedTier_bound g x c true 1 v))
    rw [hZeq] at hb
    omega
  have hfail_le (v : Rows G d) (hv : v ∈ H) : failCount A c x v ≤ 3 := by
    have h := ordinary_grade_quota g x c hv
    change failCount A c x v ≤ c.quota + if v ∈ B then 1 else 0 at h
    rw [hq] at h
    split_ifs at h <;> omega
  have hdeg_le (v : Rows G d) : (paidSlots g x c true v).card ≤ failCount A c x v :=
    paid_card_le_fail g x c true v
  let G_H := H.image rowGroup
  let blk (grp : ZMod G) := H.filter (fun v => rowGroup v = grp)
  have hintra_sum :
      ∑ v ∈ H, ((arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v)).card =
      ∑ grp ∈ G_H, Numeric.tri (blk grp).card := by
    have hfib : ∑ grp ∈ G_H, ∑ v ∈ blk grp,
        ((arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v)).card =
        ∑ v ∈ H, ((arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v)).card :=
      Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem rowGroup hv) _
    rw [← hfib]
    refine Finset.sum_congr rfl fun grp _ => ?_
    have hsub_eq (v : Rows G d) (hv : v ∈ blk grp) :
        (arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v) = arrows A v ∩ blk grp := by
      have hv_grp : rowGroup v = grp := (Finset.mem_filter.mp hv).2
      ext w
      simp [blk, hv_grp, and_assoc]
    rw [Finset.sum_congr rfl (fun v hv => congrArg Finset.card (hsub_eq v hv))]
    exact Transfer.high_degrees_sum (arena_tournament (d:=d) g) (blk grp)
  have hpaid_sum :
      ∑ v ∈ H, (paidSlots g x c true v).card =
      Numeric.tri H.card + ∑ grp ∈ G_H, Numeric.tri (blk grp).card := by
    simp_rw [paidSlots_true_card]
    rw [Finset.sum_add_distrib]
    have hdeg_all : ∑ v ∈ H, (arrows A v ∩ H).card = Numeric.tri H.card :=
      Transfer.high_degrees_sum (arena_tournament (d:=d) g) H
    change (∑ v ∈ H, (arrows A v ∩ H).card) +
      (∑ v ∈ H, ((arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v)).card) = _
    rw [hdeg_all, hintra_sum]
  have hSe_le :
      (∑ v ∈ H, e v) + Numeric.tri H.card + ∑ grp ∈ G_H, Numeric.tri (blk grp).card ≤ 3 * H.card := by
    have hsum_add : (∑ v ∈ H, e v) + ∑ v ∈ H, (paidSlots g x c true v).card = ∑ v ∈ H, failCount A c x v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hdeg_le v)
    have hle : ∑ v ∈ H, failCount A c x v ≤ 3 * H.card := by
      calc ∑ v ∈ H, failCount A c x v ≤ ∑ _ ∈ H, 3 := Finset.sum_le_sum hfail_le
        _ = 3 * H.card := by simp [Nat.mul_comm]
    rw [hpaid_sum] at hsum_add
    omega
  have hblk_card : ∑ grp ∈ G_H, (blk grp).card = H.card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter H G_H rowGroup
    have hf : H.filter (fun v => rowGroup v ∈ G_H) = H :=
      Finset.filter_true_of_mem (fun v hv => Finset.mem_image_of_mem rowGroup hv)
    simpa [blk, hf] using h
  have hblk_pos (grp : ZMod G) (hgrp : grp ∈ G_H) : 1 ≤ (blk grp).card := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hgrp
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hGH_pos : 1 ≤ G_H.card := by
    have hne : H.Nonempty := Finset.card_pos.mp (by rcases hH_cases with ⟨h,_⟩ | ⟨h,_⟩ <;> omega)
    exact Finset.card_pos.mpr (hne.image rowGroup)
  have hGH_le : G_H.card ≤ H.card := Finset.card_image_le
  -- Helper: pick one minimum-e vertex from each group in G_H
  have pick_rep (grp : ZMod G) (hgrp : grp ∈ G_H) :
      ∃ v ∈ blk grp, ∀ w ∈ blk grp, e v ≤ e w := by
    have hne : (blk grp).Nonempty := Finset.card_pos.mp (hblk_pos grp hgrp)
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (blk grp) e hne
    exact ⟨v, hv, hmin⟩
  have hpick_M (G' : Finset (ZMod G)) (hG' : G' ⊆ G_H) :
      ∃ M : Finset (Rows G d), M ⊆ H ∧ M.image rowGroup = G' ∧ M.card = G'.card ∧
        (∑ v ∈ M, e v) ≤ ∑ v ∈ H, e v ∧
        ∀ grp ∈ G', ∃ v ∈ M, v ∈ blk grp ∧ ∀ w ∈ blk grp, e v ≤ e w := by
    have hHne : H.Nonempty := Finset.card_pos.mp (by rcases hH_cases with ⟨h,_⟩ | ⟨h,_⟩ <;> omega)
    let f (grp : ZMod G) : Rows G d :=
      if h : grp ∈ G_H then (pick_rep grp h).choose else hHne.choose
    have hf_mem (grp : ZMod G) (hgrp : grp ∈ G_H) : f grp ∈ blk grp := by
      simpa [f, hgrp] using (pick_rep grp hgrp).choose_spec.1
    have hf_min (grp : ZMod G) (hgrp : grp ∈ G_H) : ∀ w ∈ blk grp, e (f grp) ≤ e w := by
      simpa [f, hgrp] using (pick_rep grp hgrp).choose_spec.2
    have hf_grp (grp : ZMod G) (hgrp : grp ∈ G_H) : rowGroup (f grp) = grp :=
      (Finset.mem_filter.mp (hf_mem grp hgrp)).2
    have hf_inj : Set.InjOn f (G' : Set (ZMod G)) := by
      intro g1 hg1 g2 hg2 heq
      have h1 := hf_grp g1 (hG' hg1)
      have h2 := hf_grp g2 (hG' hg2)
      rw [← h1, ← h2, heq]
    let M := G'.image f
    have hMH : M ⊆ H := by
      intro v hv
      obtain ⟨grp, hgrp, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (hf_mem grp (hG' hgrp))).1
    have hMimg : M.image rowGroup = G' := by
      ext grp
      simp only [M, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨g', hg', rfl⟩, rfl⟩
        rwa [hf_grp g' (hG' hg')]
      · intro hgrp
        exact ⟨f grp, ⟨grp, hgrp, rfl⟩, hf_grp grp (hG' hgrp)⟩
    refine ⟨M, hMH, hMimg, Finset.card_image_of_injOn hf_inj,
      Finset.sum_le_sum_of_subset hMH, ?_⟩
    intro grp hgrp
    exact ⟨f grp, Finset.mem_image_of_mem f hgrp, hf_mem grp (hG' hgrp), hf_min grp (hG' hgrp)⟩
  -- Helper: lower bound on ∑ tri (blk grp).card from G_H.card
  have htri_lower : ∀ (k : Nat), G_H.card = k →
      (H.card = 3 → (k = 1 → 3 ≤ ∑ grp ∈ G_H, Numeric.tri (blk grp).card) ∧
                    (k = 2 → 1 ≤ ∑ grp ∈ G_H, Numeric.tri (blk grp).card)) ∧
      (H.card = 4 → (k = 1 → 6 ≤ ∑ grp ∈ G_H, Numeric.tri (blk grp).card) ∧
                    (k = 2 → 2 ≤ ∑ grp ∈ G_H, Numeric.tri (blk grp).card) ∧
                    (k = 3 → 1 ≤ ∑ grp ∈ G_H, Numeric.tri (blk grp).card)) := by
    intro k hk
    have htri2 (n : Nat) : 2 * Numeric.tri n = n * (n - 1) := by
      unfold Numeric.tri
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hconvex (n : Nat) : n ≤ Numeric.tri n + 1 := by
      rcases n with _ | _ | n
      · decide
      · decide
      · unfold Numeric.tri
        have : 2 * (n + 1) ≤ (n + 1 + 1) * (n + 1 + 1 - 1) := by
          simpa using Nat.mul_le_mul_right (n + 1) (show 2 ≤ n + 2 by omega)
        omega
    have hsum_tri_ge : H.card - k ≤ ∑ grp ∈ G_H, Numeric.tri (blk grp).card := by
      have h := Finset.sum_le_sum (s := G_H) (fun grp _ => hconvex (blk grp).card)
      rw [hblk_card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hk] at h
      omega
    have hsingle (hc : k = 1) : ∑ grp ∈ G_H, Numeric.tri (blk grp).card = Numeric.tri H.card := by
      obtain ⟨g0, hg0⟩ := Finset.card_eq_one.mp (hk.trans hc)
      rw [hg0] at hblk_card ⊢
      simp at hblk_card ⊢
      rw [hblk_card]
    refine ⟨fun h3 => ⟨fun hc => by rw [hsingle hc, h3]; decide,
                      fun hc => by omega⟩,
            fun h4 => ⟨fun hc => by rw [hsingle hc, h4]; decide,
                      fun hc => ?_,
                      fun hc => by omega⟩⟩
    -- H.card = 4, G_H.card = 2: sizes are (3,1) or (2,2), both have sum tri >= 2
    obtain ⟨g1, g2, hne, hpair⟩ := Finset.card_eq_two.mp (hk.trans hc)
    rw [hpair, Finset.sum_pair hne] at hblk_card ⊢
    have hp1 := hblk_pos g1 (by rw [hpair]; simp)
    have hp2 := hblk_pos g2 (by rw [hpair]; simp)
    have ha : (blk g1).card = 1 ∨ (blk g1).card = 2 ∨ (blk g1).card = 3 := by omega
    rcases ha with h | h | h
    · have hb : (blk g2).card = 3 := by omega
      rw [h, hb]; decide
    · have hb : (blk g2).card = 2 := by omega
      rw [h, hb]; decide
    · have hb : (blk g2).card = 1 := by omega
      rw [h, hb]; decide
  rcases hH_cases with ⟨hH3, rfl⟩ | ⟨hH4, rfl⟩
  · -- H.card = 3, target K + 15
    have hk : G_H.card = 1 ∨ G_H.card = 2 ∨ G_H.card = 3 := by omega
    rcases hk with hk1 | hk2 | hk3
    · have htri := (htri_lower 1 hk1).1 hH3 |>.1 rfl
      have hSe3 : ∑ v ∈ H, e v ≤ 3 := by
        have ht3 : Numeric.tri H.card = 3 := by rw [hH3]; decide
        omega
      obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image H e (Finset.card_pos.mp (by omega))
      have hev : e v ≤ 1 := by
        have hmul : 3 * e v ≤ ∑ w ∈ H, e w := by
          calc 3 * e v = ∑ _ ∈ H, e v := by simp [hH3, Nat.mul_comm]
            _ ≤ ∑ w ∈ H, e w := Finset.sum_le_sum hmin
        omega
      have hb := hpack {v} (Finset.singleton_subset_iff.mpr hv) J1
        (fun U coh src => hJ1 _ U coh src (Finset.singleton_nonempty _))
      simp only [Finset.sum_singleton] at hb
      omega
    · have htri := (htri_lower 2 hk2).1 hH3 |>.2 rfl
      have hSe5 : ∑ v ∈ H, e v ≤ 5 := by
        have ht3 : Numeric.tri H.card = 3 := by rw [hH3]; decide
        omega
      obtain ⟨M, hMH, hMimg, _, hMsum, _⟩ := hpick_M G_H (Finset.Subset.refl _)
      have hb := hpack M hMH J2 (fun U coh src => hJ2 _ U coh src (by rw [hMimg]; omega))
      omega
    · have hSe6 : ∑ v ∈ H, e v ≤ 6 := by
        have ht3 : Numeric.tri H.card = 3 := by rw [hH3]; decide
        omega
      obtain ⟨vmax, hvmax, hmax⟩ := Finset.exists_max_image H e (Finset.card_pos.mp (by omega))
      let M' := H.erase vmax
      have hM'H : M' ⊆ H := Finset.erase_subset vmax H
      have hM'card : M'.card = 2 := by rw [Finset.card_erase_of_mem hvmax, hH3]
      have hinj : Set.InjOn rowGroup (H : Set (Rows G d)) :=
        Finset.injOn_of_card_image_eq (by rw [hH3]; exact hk3)
      have hM'img : (M'.image rowGroup).card = 2 := by
        rw [Finset.card_image_of_injOn (hinj.mono hM'H), hM'card]
      have hM'sum : ∑ v ∈ M', e v ≤ 4 := by
        have hsplit : (∑ v ∈ M', e v) + e vmax = ∑ v ∈ H, e v := Finset.sum_erase_add H e hvmax
        have h3max : ∑ v ∈ H, e v ≤ 3 * e vmax := by
          calc ∑ v ∈ H, e v ≤ ∑ _ ∈ H, e vmax := Finset.sum_le_sum hmax
            _ = 3 * e vmax := by simp [hH3]
        omega
      have hb := hpack M' hM'H J2 (fun U coh src => hJ2 _ U coh src (by omega))
      have hb' : Z.card + S.card ≤ K + 2 * J2 + 4 := hb.trans (Nat.add_le_add_left hM'sum _)
      omega
  · -- H.card = 4, target K + 13
    have hk : G_H.card = 1 ∨ G_H.card = 2 ∨ G_H.card = 3 ∨ G_H.card = 4 := by omega
    rcases hk with hk1 | hk2 | hk3 | hk4
    · -- Impossible: all 4 in 1 group => some v has degree >= 2 => paidSlots true v >= 4 > 3
      exfalso
      have htri := (htri_lower 1 hk1).2 hH4 |>.1 rfl
      have hsum_deg : ∑ v ∈ H, (paidSlots g x c true v).card = 12 := by
        have ht4 : Numeric.tri H.card = 6 := by rw [hH4]; decide
        have hle12 : ∑ v ∈ H, (paidSlots g x c true v).card ≤ 12 := by
          calc ∑ v ∈ H, (paidSlots g x c true v).card
              ≤ ∑ v ∈ H, failCount A c x v := Finset.sum_le_sum (fun v _ => hdeg_le v)
            _ ≤ ∑ _ ∈ H, 3 := Finset.sum_le_sum hfail_le
            _ = 12 := by simp [hH4]
        omega
      -- Every v in H has even paidSlots true card (since all in 1 group) and <= 3, so <= 2 => sum <= 8 < 12!
      obtain ⟨g0, hg0⟩ := Finset.card_eq_one.mp hk1
      have hle2 : ∀ v ∈ H, (paidSlots g x c true v).card ≤ 2 := by
        intro v hv
        have h3 := (hdeg_le v).trans (hfail_le v hv)
        have heven : (paidSlots g x c true v).card = 2 * (arrows A v ∩ H).card := by
          have hpt := paidSlots_true_card g x c v
          change (paidSlots g x c true v).card = (arrows A v ∩ H).card +
            ((arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v)).card at hpt
          rw [hpt]
          have hfilt : (arrows A v ∩ H).filter (fun w => rowGroup w = rowGroup v) = arrows A v ∩ H := by
            refine Finset.filter_true_of_mem fun w hw => ?_
            have hv0 : rowGroup v = g0 := by
              have : rowGroup v ∈ G_H := Finset.mem_image_of_mem _ hv
              rw [hg0, Finset.mem_singleton] at this; exact this
            have hw0 : rowGroup w = g0 := by
              have : rowGroup w ∈ G_H := Finset.mem_image_of_mem _ (Finset.mem_inter.mp hw).2
              rw [hg0, Finset.mem_singleton] at this; exact this
            rw [hv0, hw0]
          rw [hfilt]; omega
        omega
      have hle8 : ∑ v ∈ H, (paidSlots g x c true v).card ≤ 8 := by
        calc ∑ v ∈ H, (paidSlots g x c true v).card ≤ ∑ _ ∈ H, 2 := Finset.sum_le_sum hle2
          _ = 8 := by simp [hH4]
      omega
    · -- G_H.card = 2: sizes (3,1) => S_e <= 3, or sizes (2,2) => S_e <= 4 and min from each gives sum <= 2
      obtain ⟨M, hMH, hMimg, hMcard, hMsum, hMmin⟩ := hpick_M G_H (Finset.Subset.refl _)
      have hMle3 : ∑ v ∈ M, e v ≤ 3 := by
        have ht4 : Numeric.tri H.card = 6 := by rw [hH4]; decide
        obtain ⟨g1, g2, hne, hpair⟩ := Finset.card_eq_two.mp hk2
        rw [hpair, Finset.sum_pair hne] at hblk_card
        have hp1 := hblk_pos g1 (by rw [hpair]; simp)
        have hp2 := hblk_pos g2 (by rw [hpair]; simp)
        have htri_pair : ∑ grp ∈ G_H, Numeric.tri (blk grp).card =
            Numeric.tri (blk g1).card + Numeric.tri (blk g2).card := by
          rw [hpair, Finset.sum_pair hne]
        by_cases h22 : (blk g1).card = 2
        · have h22' : (blk g2).card = 2 := by omega
          have ht22 : ∑ grp ∈ G_H, Numeric.tri (blk grp).card = 2 := by
            rw [htri_pair, h22, h22']; decide
          have hSe4 : ∑ v ∈ H, e v ≤ 4 := by omega
          obtain ⟨v1, hv1M, hv1b, hv1min⟩ := hMmin g1 (by rw [hpair]; simp)
          obtain ⟨v2, hv2M, hv2b, hv2min⟩ := hMmin g2 (by rw [hpair]; simp)
          have hv12 : v1 ≠ v2 := fun heq => hne (by
            have h1 := (Finset.mem_filter.mp hv1b).2
            have h2 := (Finset.mem_filter.mp hv2b).2
            rw [heq] at h1; exact h1.symm.trans h2)
          have hMpair : M = {v1, v2} := by
            have hsub : {v1, v2} ⊆ M := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_pair hv12]
              omega)).symm
          have hs1 : 2 * e v1 ≤ ∑ w ∈ blk g1, e w := by
            calc 2 * e v1 = ∑ _ ∈ blk g1, e v1 := by simp [h22, Nat.mul_comm]
              _ ≤ ∑ w ∈ blk g1, e w := Finset.sum_le_sum hv1min
          have hs2 : 2 * e v2 ≤ ∑ w ∈ blk g2, e w := by
            calc 2 * e v2 = ∑ _ ∈ blk g2, e v2 := by simp [h22', Nat.mul_comm]
              _ ≤ ∑ w ∈ blk g2, e w := Finset.sum_le_sum hv2min
          have hdisj : Disjoint (blk g1) (blk g2) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact hne ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
          have hunion : blk g1 ∪ blk g2 ⊆ H := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hsum_blk : (∑ w ∈ blk g1, e w) + (∑ w ∈ blk g2, e w) ≤ ∑ w ∈ H, e w := by
            rw [← Finset.sum_union hdisj]
            exact Finset.sum_le_sum_of_subset hunion
          rw [hMpair, Finset.sum_pair hv12]
          omega
        · -- sizes (3, 1) or (1, 3): tri sum = 3 => S_e <= 3
          have htri3 : ∑ grp ∈ G_H, Numeric.tri (blk grp).card = 3 := by
            have hc : ((blk g1).card = 1 ∧ (blk g2).card = 3) ∨ ((blk g1).card = 3 ∧ (blk g2).card = 1) := by omega
            rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [htri_pair, ha, hb] <;> decide
          omega
      have hb := hpack M hMH J2 (fun U coh src => hJ2 _ U coh src (by rw [hMimg]; omega))
      omega
    · -- G_H.card = 3: tri sum >= 1 => S_e <= 5; pick 3 distinct-group rows, drop max-e => pair with sum <= 3
      have htri := (htri_lower 3 hk3).2 hH4 |>.2.2 rfl
      have hSe5 : ∑ v ∈ H, e v ≤ 5 := by
        have ht4 : Numeric.tri H.card = 6 := by rw [hH4]; decide
        omega
      obtain ⟨M, hMH, hMimg, hMcard, hMsum, _⟩ := hpick_M G_H (Finset.Subset.refl _)
      have hM3 : M.card = 3 := by rw [hMcard, hk3]
      obtain ⟨vmax, hvmax, hmax⟩ := Finset.exists_max_image M e (Finset.card_pos.mp (by omega))
      let M' := M.erase vmax
      have hM'H : M' ⊆ H := (Finset.erase_subset vmax M).trans hMH
      have hM'card : M'.card = 2 := by rw [Finset.card_erase_of_mem hvmax, hM3]
      have hinjM : Set.InjOn rowGroup (M : Set (Rows G d)) :=
        Finset.injOn_of_card_image_eq (by rw [hMimg, hMcard])
      have hM'img : (M'.image rowGroup).card = 2 := by
        rw [Finset.card_image_of_injOn (hinjM.mono (Finset.erase_subset vmax M)), hM'card]
      have hM'sum : ∑ v ∈ M', e v ≤ 3 := by
        have hsplit : (∑ v ∈ M', e v) + e vmax = ∑ v ∈ M, e v := Finset.sum_erase_add M e hvmax
        have h3max : ∑ v ∈ M, e v ≤ 3 * e vmax := by
          calc ∑ v ∈ M, e v ≤ ∑ _ ∈ M, e vmax := Finset.sum_le_sum hmax
            _ = 3 * e vmax := by simp [hM3]
        omega
      have hb := hpack M' hM'H J2 (fun U coh src => hJ2 _ U coh src (by omega))
      have hb' : Z.card + S.card ≤ K + 2 * J2 + 3 := hb.trans (Nat.add_le_add_left hM'sum _)
      omega
    · -- G_H.card = 4: S_e <= 6, drop two max-e vertices => 2 distinct groups with sum <= 3
      have hSe6 : ∑ v ∈ H, e v ≤ 6 := by
        have ht4 : Numeric.tri H.card = 6 := by rw [hH4]; decide
        omega
      obtain ⟨v1, hv1, hmax1⟩ := Finset.exists_max_image H e (Finset.card_pos.mp (by omega))
      let H1 := H.erase v1
      have hH1card : H1.card = 3 := by rw [Finset.card_erase_of_mem hv1, hH4]
      obtain ⟨v2, hv2, hmax2⟩ := Finset.exists_max_image H1 e (Finset.card_pos.mp (by omega))
      let M' := H1.erase v2
      have hM'H : M' ⊆ H := (Finset.erase_subset v2 H1).trans (Finset.erase_subset v1 H)
      have hM'card : M'.card = 2 := by rw [Finset.card_erase_of_mem hv2, hH1card]
      have hinj : Set.InjOn rowGroup (H : Set (Rows G d)) :=
        Finset.injOn_of_card_image_eq (by rw [hH4]; exact hk4)
      have hM'img : (M'.image rowGroup).card = 2 := by
        rw [Finset.card_image_of_injOn (hinj.mono hM'H), hM'card]
      have hM'sum : ∑ v ∈ M', e v ≤ 3 := by
        have hs1 : (∑ v ∈ H1, e v) + e v1 = ∑ v ∈ H, e v := Finset.sum_erase_add H e hv1
        have hs2 : (∑ v ∈ M', e v) + e v2 = ∑ v ∈ H1, e v := Finset.sum_erase_add H1 e hv2
        have hle2 : ∑ v ∈ M', e v ≤ 2 * e v2 := by
          calc ∑ v ∈ M', e v ≤ ∑ _ ∈ M', e v2 := Finset.sum_le_sum (fun u hu => hmax2 u (Finset.mem_of_mem_erase hu))
            _ = 2 * e v2 := by simp [hM'card]
        have hv21 : e v2 ≤ e v1 := hmax1 v2 (Finset.mem_of_mem_erase hv2)
        omega
      have hb := hpack M' hM'H J2 (fun U coh src => hJ2 _ U coh src (by omega))
      have hb' : Z.card + S.card ≤ K + 2 * J2 + 3 := hb.trans (Nat.add_le_add_left hM'sum _)
      omega

section Crossing
variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (t : Nat) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool) (C : Nat)
  (child : BoundsProfile 12 rank (fun i j => C*Numeric212.up t i j)
    (fun i j => C*Numeric212.down t i j)) (height : ∀ z, rank z ≤ 12)
  (i j : Fin 12) (ht : t%5 ≠ 0) (hij : i ≤ j)

local notation "A" => arena (d:=d) g
local notation "X" => (fun v b => rank (input v b))
local notation "eC" => Numeric212.entries t j
local notation "cfg" => Numeric.Entry.toRowSpec eC
local notation "L" => lowCandidates A X cfg
local notation "H" => highCandidates A X cfg
local notation "B" => guardCandidates A X cfg

include child height ht hij

theorem marked_gain (fee : Bool → Nat → Nat → Option Nat) (amount : Nat)
    (start : gateRank A (recipe t) X < i.val+1)
    (hc : Numeric212.highChargeOK t i j fee = true)
    (qpos : 1 ≤ (eC).quota)
    (hmono : ∀ r ≤ (eC).quota, lowFee (Numeric212.up t) eC (r+1) ≤ lowFee (Numeric212.up t) eC r)
    (hJK : Numeric212.source1 t ≤ Numeric212.pack t)
    (hK : ∀ U, g.coherent U → U.card ≤ Numeric212.pack t)
    (hJ : ∀ m U, g.coherent U → g.sourced {m} U → U.card ≤ Numeric212.source1 t)
    (hJ1 : ∀ M U, g.coherent U → g.sourced M U → M.Nonempty → U.card ≤ Numeric212.source1 t)
    (hJ2 : ∀ M U, g.coherent U → g.sourced M U → 2 ≤ M.card → U.card ≤ Numeric212.source2 t)
    (hJ3 : ∀ M U, g.coherent U → g.sourced M U → 3 ≤ M.card → U.card ≤ Numeric212.source3 t)
    (env : MarkedEnvelope (Numeric212.pairedFees t i j fee) amount) :
    (parentRises A (recipe t) (postAt rank input) j).card ≤ C*amount := by
  classical
  let P := H \ B
  let p := Numeric212.pairedFees t i j fee
  have env' : MarkedEnvelope p amount := env
  have pQuota : p.q = (cfg).quota := rfl
  have pJ : p.J = Numeric212.source1 t := rfl
  let F := failCount A cfg X
  let deg := ordinaryDegree g X cfg
  let hits := ordinaryHits g X cfg
  let res (v : Rows G d) := F v-deg v
  let rep (v : Rows G d) := (convertedSlots g X cfg false v).card
  let high (v : Rows G d) := (fee (decide (v ∈ B)) (F v) (hits v)).getD 0
  let save r (v : Rows G d) := tierSaving g X cfg H p.K p.J r v
  let n0 := (lowPrefix g X cfg 0).card
  have ra := recipe_regular t ht i
  have rc := recipe_regular t ht j
  have ord := recipe_entries t ht i j hij
  have sub : B ⊆ H := guard_subset_high g X cfg rc
  have eqParts : (B).card + P.card = (H).card := ordinary_parts g X cfg sub
  have hs := raw_ordinary_cost g (Numeric212.entries t) rank input (Numeric212.up t)
    (Numeric212.down t) C child height i j false hits (fun b d h => (fee b d h).getD 0)
    ra rc ord (recipe_nested A t ht) start (Numeric212.highChargeOK_plain hc)
    (fun v hv => ordinary_hit_cap g X cfg sub hv)
  have raw :
      (parentRises A (recipe t) (postAt rank input) j).card ≤ C*(
        (∑ v∈L, p.low (F v)) + (∑ v∈H, high v) +
        ∑ v∈B, ((res v-rep v)*p.external+rep v*p.converted)) := by
    have h := hs.2
    simp only [←ordinary_degree_card] at h
    exact h
  have hlgrade : ∀ v∈L, F v ≤ p.q := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2.1.1
  have ft (r : Nat) : tierPopulation L F r = (lowPrefix g X cfg r).card := rfl
  have hz : p.low (p.q+1) = 0 := by
    unfold p Numeric212.pairedFees lowFee
    simp
  have cap (r : Nat) : tierPopulation L F r ≤ (2*r+1)*p.K := by
    rw [ft]
    have h := pack_bound (g:=g) (x:=X) (a:=(cfg).guard) p.K r hK
      (S := lowPrefix g X cfg r) (fun v hv => prefix_active g X cfg rc hv)
      (fun v hv => (conflict_out_le A X cfg (lowPrefix g X cfg r) v).trans (Finset.mem_filter.mp hv).2)
    simpa [Nat.mul_comm] using h
  have zeroBound : n0 ≤ p.K := by simpa only [ft, Nat.mul_zero, Nat.zero_add, Nat.one_mul] using cap 0
  by_cases he : (H) = ∅
  · have hb : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by simpa [he] using sub hv)
    have joint : tierPopulation L F 0 + tierPopulation L F 1 ≤ 3*p.K := by
      have hh := low_one_pack g X cfg p.K rc hK
      rw [he] at hh
      simpa [ft, Nat.add_comm] using hh
    have bill := empty_tier_bill L F p.q p.K p.low qpos hlgrade hmono hz (fun r _ => cap r) joint
    have hBill := bill.trans env.empty
    simp only [he,hb,Finset.sum_empty,Nat.add_zero] at raw
    exact raw.trans (Nat.mul_le_mul_left C hBill)
  · have own : (H).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    have resCap (v : Rows G d) : rep v ≤ res v := by
      simpa only [rep,res,F,deg,ordinary_degree_card] using converted_le_residual g X cfg false v
    have convertBound (v : Rows G d) (hv : v∈H) : n0 ≤ p.J+rep v := by
      have hm : ({v} : Finset (Rows G d)) ⊆ H := Finset.singleton_subset_iff.mpr hv
      have hh := low_marked_pack g X cfg false hm rc p.J (by simpa only [pJ,Finset.image_singleton] using hJ (rowGroup v))
      simpa only [n0,rep,Finset.sum_singleton] using hh
    have capMarked (r : Nat) : tierPopulation L F r + ∑ v∈H, save r v ≤ (2*r+1)*p.K := by
      rw [ft]
      exact tier_pack_bound p.K p.J r hJK hK hJ (lowPrefix g X cfg r) H
        (low_prefix_disjoint g X cfg r) (fun v hv => prefix_active g X cfg rc hv)
        (fun v hv => high_full g X cfg hv) (fun v hv => (Finset.mem_filter.mp hv).2)
    have hfee : p.converted ≤ p.external := by
      have cut := (ra.above_guard 0 (Nat.zero_le _)).trans (ord.lower 0 (Nat.zero_le _))
      exact tailFee_antitone _ _ (Nat.le_of_succ_le_succ cut)
    have paid := marked_tier_bill L H B F p.q p.K p.J p.external p.converted p.low res rep high save
      hlgrade hmono hz (fun r _ _ => capMarked r) (fun v _ => resCap v)
      (fun v hv => convertBound v (sub hv)) hfee
    have hfit (v : Rows G d) (hv : v ∈ H) :
        markedFits p (B).card P.card n0 (decide (v∈B)) ⟨deg v,F v⟩ := by
      have h4 := ordinary_grade_quota g X cfg hv
      have h3 := ordinary_degree_le_fail g X cfg v
      have h4' : F v ≤ p.q+1 := by
        change F v ≤ (eC).quota+1
        exact h4.trans (Nat.add_le_add_left (by split <;> omega) _)
      have h2 : deg v ≤ p.q + (if decide (v∈B) then 1 else 0) :=
        h3.trans (by simpa only [pQuota,decide_eq_true_eq] using h4)
      have h5 : n0 ≤ p.J+(F v-deg v) :=
        (convertBound v hv).trans (Nat.add_le_add_left (resCap v) _)
      have hh := (ordinary_hit_cap g X cfg sub hv).2
      have eh := ordinary_hits_eq g X cfg sub v
      have h6 := Numeric212.highChargeOK_present hc h4' hh (hs.1 v hv)
      change (fee (decide (v∈B)) (F v) (ordinaryHits g X cfg v)).isSome = true at h6
      rw [eh] at h6
      exact ⟨by rw [eqParts]; exact ordinary_degree_size g X cfg hv,h2,h3,h4',h5,h6⟩
    let tk (v : Rows G d) : Numeric.HeadToken := ⟨deg v,F v⟩
    let gs := (B).toList.map tk
    let ps := P.toList.map tk
    have gLen : gs.length = (B).card := by simp [gs]
    have pLen : ps.length = P.card := by simp [ps]
    obtain ⟨mg,mp,shape⟩ := ordinary_shape g X cfg sub
    have ds : (gs.map Numeric.HeadToken.degree).sum + (ps.map Numeric.HeadToken.degree).sum =
        Numeric.tri (gs.length+ps.length) := by
      rw [gLen,pLen,eqParts]
      simp only [gs,ps,List.map_map,Finset.sum_map_toList,Function.comp_def,tk]
      rw [Nat.add_comm, Finset.sum_sdiff sub]
      exact ordinary_degrees_sum g X cfg
    have gb : ∀ v∈gs, markedFits p gs.length ps.length n0 true v := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      have hv := Finset.mem_toList.mp hv
      rw [gLen,pLen]
      simpa only [tk, decide_eq_true hv] using hfit v (sub hv)
    have pb : ∀ v∈ps, markedFits p gs.length ps.length n0 false v := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hv)
      rw [gLen,pLen]
      simpa only [tk, decide_eq_false hv'] using hfit v hv
    have num_or := env'.marked gs ps n0
      (by simpa only [gLen,pQuota] using mg) (by simpa only [pLen,pQuota] using mp)
      (by simpa only [gLen,pLen,pQuota] using shape)
      zeroBound (by rw [gLen,pLen,eqParts]; exact Finset.card_pos.mpr own) ds gb pb
    rw [gLen,pLen] at num_or
    simp only [gs,ps,List.map_map,Finset.sum_map_toList,Function.comp_def] at num_or
    have mergeSum (f : Rows G d → Int) : (∑ v∈B, f v) + (∑ v∈P, f v) = ∑ v∈H, f v := by
      rw [add_comm, Finset.sum_sdiff sub]
    have hHigh := mergeSum (fun v => (high v : Int))
    have pWeight : p.weight = tierWeight p.low := rfl
    have hN0 : tierPopulation L F 0 = n0 := rfl
    rcases num_or with num | ⟨jc, hjc, numJ⟩
    · have merge (v : Rows G d) :
          markedRow p (B).card P.card (decide (v∈B)) (tk v) =
            (high v : Int) + (if v∈B then res v*p.external else 0 : Nat) -
            ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
        unfold markedRow
        simp only [tk, high, res, deg, hits, ordinary_hits_eq g X cfg sub, decide_eq_true_eq]
        congr 1
        simp only [Nat.cast_sum, Nat.cast_mul]
        apply Finset.sum_congr rfl
        intro r hr
        rfl
      have gMerge (v : Rows G d) (hv : v∈B) :
          markedRow p (B).card P.card true (tk v) =
            (high v : Int) + (res v*p.external : Nat) -
            ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
        simpa only [decide_eq_true hv,if_pos hv] using merge v
      have pMerge (v : Rows G d) (hv : v∈P) :
          markedRow p (B).card P.card false (tk v) =
            (high v : Int) -
            ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
        have hnb := (Finset.mem_sdiff.mp hv).2
        simpa only [decide_eq_false hnb,if_neg hnb,Int.natCast_zero,add_zero] using merge v
      rw [Finset.sum_congr rfl gMerge, Finset.sum_congr rfl pMerge] at num
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at num
      have hSave := mergeSum (fun v => ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int))
      unfold markedBase at num
      rw [hN0, ← pWeight] at paid
      push_cast at num paid
      have hFinal :
        (↑((∑ v∈L, p.low (F v)) + (∑ v∈H, high v) +
          ∑ v∈B, ((res v-rep v)*p.external+rep v*p.converted)) : Int) ≤ (amount : Int) := by
        push_cast
        exact combine_marked paid num hHigh hSave
      exact raw.trans (Nat.mul_le_mul_left C (Int.ofNat_le.mp hFinal))
    · have hq2 : (cfg).quota = 2 := by
        unfold Numeric212.markedJointCap at hjc
        split_ifs at hjc with h1 h2
        · exact h1.1
        · exact h2.1
      have hcap1 : tierPopulation L F 0 + tierPopulation L F 1 ≤ jc :=
        marked_joint_q2_bound g t X cfg p.K (Numeric212.source1 t) (Numeric212.source2 t)
          (Numeric212.source3 t) rc hq2 hK hJ1 hJ2 hJ3 hjc
      have paidJ := marked_tier_bill_joint L H B F p.q p.K p.J jc p.external p.converted p.low
        res rep high save qpos hlgrade hmono hz hcap1 (fun r _ _ => capMarked r)
        (fun v _ => resCap v) (fun v hv => convertBound v (sub hv)) hfee
      have mergeJ (v : Rows G d) :
          markedJointRow p (B).card P.card (decide (v∈B)) (tk v) =
            (high v : Int) + (if v∈B then res v*p.external else 0 : Nat) -
            ∑ r ∈ Finset.Ico 2 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
        unfold markedJointRow
        simp only [tk, high, res, deg, hits, ordinary_hits_eq g X cfg sub, decide_eq_true_eq]
        congr 1
        simp only [Nat.cast_sum, Nat.cast_mul]
        apply Finset.sum_congr rfl
        intro r hr
        rfl
      have gMergeJ (v : Rows G d) (hv : v∈B) :
          markedJointRow p (B).card P.card true (tk v) =
            (high v : Int) + (res v*p.external : Nat) -
            ∑ r ∈ Finset.Ico 2 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
        simpa only [decide_eq_true hv,if_pos hv] using mergeJ v
      have pMergeJ (v : Rows G d) (hv : v∈P) :
          markedJointRow p (B).card P.card false (tk v) =
            (high v : Int) -
            ∑ r ∈ Finset.Ico 2 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
        have hnb := (Finset.mem_sdiff.mp hv).2
        simpa only [decide_eq_false hnb,if_neg hnb,Int.natCast_zero,add_zero] using mergeJ v
      rw [Finset.sum_congr rfl gMergeJ, Finset.sum_congr rfl pMergeJ] at numJ
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at numJ
      have hSaveJ := mergeSum (fun v => ∑ r ∈ Finset.Ico 2 (p.q+1), (save r v : Int)*(p.weight r : Int))
      unfold markedJointBase' at numJ
      rw [hN0, ← pWeight] at paidJ
      push_cast at numJ paidJ
      have hFinal :
        (↑((∑ v∈L, p.low (F v)) + (∑ v∈H, high v) +
          ∑ v∈B, ((res v-rep v)*p.external+rep v*p.converted)) : Int) ≤ (amount : Int) := by
        push_cast
        have hcomb : ∀ {actual high ext base save discount highG highP saveG saveP bound : Int},
            actual ≤ high + ext + base - save - discount →
            base - discount + (highG + ext - saveG) + (highP - saveP) ≤ bound →
            highG + highP = high → saveG + saveP = save → actual ≤ bound := by
          intros; omega
        exact hcomb paidJ numJ hHigh hSaveJ
      exact raw.trans (Nat.mul_le_mul_left C (Int.ofNat_le.mp hFinal))

end Crossing

end Lean2144209.Paired212

-- Source module: Paired144ConcreteMarked
namespace Lean2144209.Paired212

open Graph212 Transfer

/- The finite marked checker gives the paired rising-transfer estimate for
all stages with positive-tier source savings. -/
theorem concrete_marked_gain {G d : Nat} [NeZero G] (g : Signed G)
    {I : Type} [Fintype I] [DecidableEq I] (t : Nat) (rank : (I → Bool) → Nat)
    (input : Rows G d → Bool → I → Bool) (C : Nat)
    (child : BoundsProfile 12 rank (fun i j => C*Numeric212.up t i j)
      (fun i j => C*Numeric212.down t i j))
    (height : ∀ x, rank x ≤ 12) (i j : Fin 12) (ht : t % 5 ≠ 0) (hij : i ≤ j)
    (start : gateRank (arena (d:=d) g) (recipe t) (fun v b => rank (input v b)) < i.val+1)
    (hq : 1 < (Numeric212.entries t j).quota)
    (checked : Numeric212.nonuniformGainOK t i j = true)
    (hJK : Numeric212.source1 t ≤ Numeric212.pack t)
    (hK : ∀ U, g.coherent U → U.card ≤ Numeric212.pack t)
    (hJ : ∀ m U, g.coherent U → g.sourced {m} U → U.card ≤ Numeric212.source1 t)
    (hJ1 : ∀ M U, g.coherent U → g.sourced M U → M.Nonempty → U.card ≤ Numeric212.source1 t)
    (hJ2 : ∀ M U, g.coherent U → g.sourced M U → 2 ≤ M.card → U.card ≤ Numeric212.source2 t)
    (hJ3 : ∀ M U, g.coherent U → g.sourced M U → 3 ≤ M.card → U.card ≤ Numeric212.source3 t) :
    (parentRises (arena (d:=d) g) (recipe t) (postAt rank input) j).card ≤
      C * Numeric212.pairedGainBound t i j := by
  obtain ⟨hc,_,hm,hcMark⟩ := Numeric212.nonuniformGain_fields checked
  have hq' : ¬ (Numeric212.witnessFees t i j).q ≤ 1 := Nat.not_le.mpr hq
  rw [if_neg hq'] at hcMark
  exact marked_gain g t rank input C child height i j ht hij _ _ start hc
    (Nat.le_of_lt hq) hm hJK hK hJ hJ1 hJ2 hJ3 (marked_envelope_of_check hcMark)

end Lean2144209.Paired212

-- Source module: Solution212
namespace Lean2144209.Concrete212

open Graph212 Numeric212 Paired212
open scoped Classical

set_option maxHeartbeats 1000000

theorem markedRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (hp : t%5 ≠ 0)
    (caps : PairedCaps212 g t) : MarkedRise212 (d:=d) g t := by
  classical
  intro I _ rank C height child x a c ac quota checked A start
  rw [rising_eq_parentRises]
  exact concrete_marked_gain g t rank (fun v b w => x ((v,b),w)) C child height
    a c hp ac start quota checked (sourceCap_le_pack t) caps.ordinary caps.singleton
    caps.first caps.second caps.third

theorem concretePairedRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (ht : t<5)
    (hp : t%5 ≠ 0) (caps : PairedCaps212 g t) : PairedRise212 (d:=d) g t :=
  pairedRise g t ht hp caps (markedRise g t hp caps)

end Lean2144209.Concrete212

open Lean2144209.Concrete212 Lean2144209.Graph212 in
theorem SensitivityCampaign.reach_2144208_v2 : SensitivityCampaign.AchievesExponent (2.144208 : ℝ) := by
  exact achieveOfPairedRise
    (concretePairedRise (d:=15) signed89 1 (by decide) (by decide) (pairedCaps89First 1 rfl))
    (concretePairedRise (d:=29) signed89 2 (by decide) (by decide) (pairedCaps89Second 2 rfl))
    (concretePairedRise (d:=14) signed181 3 (by decide) (by decide) (pairedCaps181Last 3 rfl))
    (concretePairedRise (d:=15) signed181 4 (by decide) (by decide) (pairedCaps181Final 4 rfl))
