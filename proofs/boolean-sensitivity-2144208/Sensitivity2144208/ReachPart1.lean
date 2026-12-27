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

@[expose] public section

set_option autoImplicit false
-- Elab.async enabled for parallel elaboration
set_option maxRecDepth 6000
set_option maxHeartbeats 0


-- Source module: Graph144Signed
namespace Lean2144209.Graph212

/- A cyclic tournament whose arcs carry the quiet socket at their head. -/
structure Signed (G : ℕ) [NeZero G] where
  label : ZMod G → Option Bool
  label_zero : label 0 = none
  label_isSome_flip : ∀ {d : ZMod G}, d ≠ 0 → (label d).isSome = !(label (-d)).isSome
  label_degree : (Finset.univ.filter fun d => (label d).isSome).card = (G - 1) / 2

namespace Signed

variable {G : ℕ} [NeZero G] (g : Signed G)

def arrows (x : ZMod G) : Finset (ZMod G) :=
  Finset.univ.filter fun y => (g.label (y - x)).isSome

@[simp] theorem mem_arrows {x y : ZMod G} : y ∈ g.arrows x ↔ (g.label (y - x)).isSome = true := by
  simp [arrows]

theorem degree (x : ZMod G) : (g.arrows x).card = (G - 1) / 2 := by
  rw [← g.label_degree]
  exact Finset.card_equiv (Equiv.addRight (-x)) (by intro i; simp [sub_eq_add_neg])

theorem arrows_irrefl (x : ZMod G) : x ∉ g.arrows x := by simp [g.label_zero]

theorem arrows_asymm {x y : ZMod G} (h : y ∈ g.arrows x) : x ∉ g.arrows y := by
  have ne : y - x ≠ 0 := by
    intro he
    simp [he, g.label_zero] at h
  have f := g.label_isSome_flip ne
  rw [neg_sub, g.mem_arrows.mp h] at f
  cases hh : g.label (x - y) with
  | none => simp [hh]
  | some b => simp [hh] at f

theorem arrows_total {x y : ZMod G} (h : x ≠ y) : y ∈ g.arrows x ∨ x ∈ g.arrows y := by
  have f := g.label_isSome_flip (sub_ne_zero.mpr h.symm)
  rw [neg_sub] at f
  simp only [mem_arrows]
  cases hy : (g.label (x-y)).isSome <;> simp [hy] at f ⊢
  exact f

/- The signed vertices of a cross-group quiet configuration. -/
def linked (x y : ZMod G × Bool) : Prop :=
  g.label (y.1 - x.1) = some y.2 ∨ g.label (x.1 - y.1) = some x.2

def coherent (S : Finset (ZMod G × Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g.linked x y

def sourced (X : Finset (ZMod G)) (S : Finset (ZMod G × Bool)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ S, g.label (y.1 - x) = some y.2

theorem linked_groups_ne {x y : ZMod G × Bool} (h : g.linked x y) : x.1 ≠ y.1 := by
  intro he
  simp [linked, he, g.label_zero] at h

theorem linked_symm {x y : ZMod G × Bool} : g.linked x y ↔ g.linked y x := or_comm

end Signed

end Lean2144209.Graph212

-- Source module: Graph144FastLog
namespace Lean2144209.Graph212

/- Find the highest bit by halving its position range at each step. -/
def logBound : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x =>
      let mid := 2^k
      let b := 2^mid
      if b ≤ x then mid + logBound k (x/b) else logBound k x

theorem logBound_eq (k x : Nat) (hx : x < 2^(2^k)) : logBound k x = x.log2 := by
  induction k generalizing x with
  | zero =>
    have hx' : x < 2 := hx
    have h : x = 0 ∨ x = 1 := by omega
    rcases h with rfl | rfl <;> rfl
  | succ k ih =>
    let mid : Nat := 2^k
    let b : Nat := 2^mid
    have bpos : 0 < b := by positivity
    have twice : 2^(2^(k+1)) = b*b := by
      change 2^(2^(k+1)) = 2^mid * 2^mid
      rw [← pow_add, pow_succ, Nat.mul_two]
    by_cases short : x < b
    · change (if b ≤ x then mid + logBound k (x/b) else logBound k x) = x.log2
      rw [if_neg (not_le.mpr short)]
      exact ih x short
    · have long : b ≤ x := Nat.le_of_not_gt short
      have divbound : x/b < b := (Nat.div_lt_iff_lt_mul bpos).mpr (twice ▸ hx)
      have hne : x/b ≠ 0 := by
        have h1 : 1 ≤ x/b := (Nat.le_div_iff_mul_le bpos).mpr (by simpa using long)
        omega
      have xne : x ≠ 0 := by omega
      obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff hne).mp rfl
      change (if b≤x then mid + logBound k (x/b) else logBound k x) = x.log2
      rw [if_pos long, ih _ divbound, eq_comm, Nat.log2_eq_iff xne]
      constructor
      · rw [pow_add, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le bpos).mp lo
      · rw [Nat.add_assoc, pow_add, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul bpos).mp hi

set_option exponentiation.threshold 4096 in
def fastLog (x : Nat) : Nat :=
  if x < 2^1024 then logBound 10 x else x.log2

theorem fastLog_eq (x : Nat) : fastLog x = x.log2 := by
  unfold fastLog
  split
  · exact logBound_eq 10 x ‹_›
  · rfl

end Lean2144209.Graph212

-- Source module: Graph144Clique
namespace Lean2144209.Graph212.CliqueCheck
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/- Candidate sets and adjacency rows are packed into natural-number bitsets. -/
def In (s v : Nat) : Prop := s.testBit v = true

def Sub (s t : Nat) : Prop := ∀ ⦃i⦄, In s i → In t i

def Clique (adj : Nat → Nat) (S : Finset Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → In (adj x) y

theorem in_and {s t v : Nat} : In (s &&& t) v ↔ In s v ∧ In t v := by
  simp only [In, Nat.testBit_and, Bool.and_eq_true]

def clear (s v : Nat) : Nat := s ^^^ 2^v

theorem in_clear {s v i : Nat} (h : In s v) :
    In (clear s v) i ↔ In s i ∧ i ≠ v := by
  unfold In clear at *
  simp only [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases eq : i = v
  · subst i; simp [h]
  · simp [eq, Ne.symm eq]

def without (s t : Nat) : Nat := s ^^^ (s &&& t)

theorem in_without {s t i : Nat} : In (without s t) i ↔ In s i ∧ ¬In t i := by
  simp only [In, without, Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> decide

theorem in_log {s : Nat} (h : s ≠ 0) : In s (fastLog s) := by simpa only [In,fastLog_eq] using Nat.testBit_log2 h

/- Greedily remove one independent class, maintaining eligibility under all
selected adjacency rows. Fuel bounds the number of selected vertices. -/
def selectClass (adj : Nat → Nat) : Nat → Nat → Nat → List Nat × Nat
  | 0, _, rem => ([], rem)
  | fuel + 1, avail, rem =>
      if avail = 0 then ([], rem) else
        let v := fastLog avail
        let out := selectClass adj fuel (without (clear avail v) (adj v)) (clear rem v)
        (v :: out.1, out.2)

theorem select_sound (adj : Nat → Nat) (fuel avail rem : Nat) (sub : Sub avail rem) :
    let out := selectClass adj fuel avail rem
    (∀ v ∈ out.1, In avail v) ∧
    (∀ v, In rem v ↔ v ∈ out.1 ∨ In out.2 v) ∧
    out.1.Pairwise (fun x y => ¬In (adj x) y) := by
  induction fuel generalizing avail rem with
  | zero => simp [selectClass]
  | succ fuel ih =>
    by_cases h : avail = 0
    · simp [selectClass, h]
    · simp only [selectClass, if_neg h]
      let v := fastLog avail
      have hv : In avail v := in_log h
      have hr : In rem v := sub hv
      have subs : Sub (without (clear avail v) (adj v)) (clear rem v) := by
        intro i hi
        obtain ⟨hx, hn⟩ := in_clear hv |>.mp (in_without.mp hi).1
        exact (in_clear hr).mpr ⟨sub hx, hn⟩
      obtain ⟨mem, cover, pair⟩ := ih _ _ subs
      refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, pair⟩⟩
      · intro i hi
        rcases List.mem_cons.mp hi with (rfl | hi)
        · exact hv
        · exact ((in_clear hv).mp (in_without.mp (mem _ hi)).1).1
      · intro i
        have eq : In rem i ↔ i = v ∨ In (clear rem v) i := by
          rw [in_clear hr]
          by_cases hi : i = v
          · simpa [hi] using hr
          · simp [hi]
        rw [eq, cover, List.mem_cons, or_assoc]
      · intro i hi
        exact (in_without.mp (mem _ hi)).2

/- Greedy coloring in descending order, as required by the branching test. -/
def color (adj : Nat → Nat) (perClass : Nat) : Nat → Nat → Option (List (List Nat))
  | 0, rem => if rem = 0 then some [] else none
  | fuel + 1, rem =>
      if rem = 0 then some [] else
        let out := selectClass adj perClass rem rem
        (color adj perClass fuel out.2).map fun colors => colors ++ [out.1]

def Coloring (adj : Nat → Nat) (colors : List (List Nat)) : Prop :=
  ∀ cls ∈ colors, cls.Pairwise (fun x y => ¬In (adj x) y)

def Covered (colors : List (List Nat)) (x : Nat) : Prop :=
  ∃ cls ∈ colors, x ∈ cls

theorem color_sound (adj : Nat → Nat) (perClass fuel rem : Nat) (cs : List (List Nat))
    (h : color adj perClass fuel rem = some cs) :
    Coloring adj cs ∧ ∀ x, In rem x → Covered cs x := by
  induction fuel generalizing rem cs with
  | zero =>
    by_cases hrem : rem = 0 <;> simp_all [color, Coloring, In]
  | succ fuel ih =>
    by_cases hrem : rem = 0
    · simp_all [color, Coloring, In]
    · let out := selectClass adj perClass rem rem
      have he : (color adj perClass fuel out.2).map (fun colors => colors ++ [out.1]) = some cs :=
        by simpa [color, hrem, out] using h
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp he
      have tailGood := ih out.2 xs hx
      have own := select_sound adj perClass rem rem (fun _ h => h)
      refine ⟨?_, ?_⟩
      · intro cls hc
        rcases List.mem_append.mp hc with (hc | hc)
        · exact tailGood.1 _ hc
        · simpa [List.mem_singleton.mp hc] using own.2.2
      · intro x hx
        rcases (own.2.1 _).mp hx with (hfirst | hr)
        · exact ⟨out.1, by simp, hfirst⟩
        · obtain ⟨cls, hc, hv⟩ := tailGood.2 x hr
          exact ⟨cls, List.mem_append_left _ hc, hv⟩

theorem class_inter_card (adj : Nat → Nat) (cls : List Nat) (S : Finset Nat)
    (p : cls.Pairwise (fun x y => ¬In (adj x) y)) (cl : Clique adj S) :
    (S ∩ cls.toFinset).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxS, hxC⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyS, hyC⟩ := Finset.mem_inter.mp hy
  rw [List.mem_toFinset] at hxC hyC
  by_contra hn
  obtain ⟨i, hi, ex⟩ := List.getElem_of_mem hxC
  obtain ⟨j, hj, ey⟩ := List.getElem_of_mem hyC
  have hij : i ≠ j := by
    intro he
    subst j
    exact hn (ex.symm.trans ey)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hz := List.pairwise_iff_getElem.mp p i j hi hj hlt
    rw [ex, ey] at hz
    exact hz (cl x hxS y hyS hn)
  · have hz := List.pairwise_iff_getElem.mp p j i hj hi hgt
    rw [ex, ey] at hz
    exact hz (cl y hyS x hxS (Ne.symm hn))

theorem coloring_card (adj : Nat → Nat) (cs : List (List Nat)) (S : Finset Nat)
    (C : Coloring adj cs) (cl : Clique adj S) (cover : ∀ x ∈ S, Covered cs x) :
    S.card ≤ cs.length := by
  induction cs generalizing S with
  | nil =>
    by_contra h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by simpa only [List.length_nil, not_le] using h)
    obtain ⟨_,hno,_⟩ := cover v hv
    exact List.not_mem_nil hno
  | cons head rest ih =>
    let T := S \ head.toFinset
    have sub : T ⊆ S := Finset.sdiff_subset
    have trunc : T.card ≤ rest.length := by
      apply ih T (fun a h => C a (List.mem_cons_of_mem _ h))
      · exact fun v hv w hw ne => cl v (sub hv) w (sub hw) ne
      · intro v hv
        obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨cls, hcls, hvcls⟩ := cover v hc
        rcases List.mem_cons.mp hcls with (rfl | hh)
        · exact (hn (List.mem_toFinset.mpr hvcls)).elim
        · exact ⟨cls,hh,hvcls⟩
    have hin := class_inter_card adj head S (C _ (by simp)) cl
    have split : T.card + (S ∩ head.toFinset).card = S.card := by
      change (S \ head.toFinset).card + (S ∩ head.toFinset).card = S.card
      rw [Finset.card_sdiff_add_card_inter]
    simp only [List.length_cons]
    omega

/- Check each branch for vertices in a single color class. -/
def explore (child : Nat → Bool) (adj : Nat → Nat) : List Nat → Nat → Option Nat
  | [], rem => some rem
  | v :: more, rem =>
      if rem.testBit v then
        if child (rem &&& adj v) then explore child adj more (clear rem v) else none
      else explore child adj more rem

theorem explore_sound (child : Nat → Bool) (adj : Nat → Nat) (k : Nat)
    (ih : ∀ b, child b = true → ∀ S, Clique adj S → (∀ x ∈ S, In b x) → S.card < k)
    (vs : List Nat) (rem res : Nat) (run : explore child adj vs rem = some res)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x) (size : k+1 ≤ S.card) :
    (∀ x ∈ S, In res x) ∧ ∀ x ∈ S, x ∉ vs := by
  induction vs generalizing rem with
  | nil =>
    simp only [explore, Option.some.injEq] at run
    subst res
    exact ⟨bits, by simp⟩
  | cons v more rec =>
    by_cases hb : In rem v
    · have hb' : rem.testBit v = true := hb
      simp only [explore, hb', if_true] at run
      split at run
      next h =>
        have absent : v ∉ S := by
          intro hv
          let T := S.erase v
          have incl : T ⊆ S := Finset.erase_subset _ _
          have bound := ih _ h T (fun i hi j hj hn => cl i (incl hi) j (incl hj) hn) (by
            intro i hi
            have aux := Finset.mem_erase.mp hi
            exact in_and.mpr ⟨bits i aux.2, cl v hv i aux.2 aux.1.symm⟩)
          have hs := Finset.card_erase_of_mem hv
          change T.card = S.card - 1 at hs
          omega
        have tail := rec _ run (by
          intro i hi
          exact (in_clear hb).mpr ⟨bits _ hi, fun e => absent (e ▸ hi)⟩)
        exact ⟨tail.1, fun i hi hc => (List.mem_cons.mp hc).elim (fun he => absent (he ▸ hi)) (tail.2 i hi)⟩
      next => contradiction
    · have hb' : rem.testBit v = false := Bool.eq_false_iff.mpr hb
      simp only [explore, hb', Bool.false_eq_true, ↓reduceIte] at run
      have tail := rec _ run bits
      exact ⟨tail.1, fun i hi hc => (List.mem_cons.mp hc).elim (fun he => hb (he ▸ bits _ hi)) (tail.2 i hi)⟩

def searchColors (child : Nat → Bool) (adj : Nat → Nat) (need : Nat) :
    List (List Nat) → Nat → Bool
  | [], _ => true
  | cls :: more, rem =>
      if more.length + 1 < need then true
      else match explore child adj cls rem with
      | none => false
      | some next => searchColors child adj need more next

theorem search_sound (child : Nat → Bool) (adj : Nat → Nat) (k : Nat)
    (ih : ∀ b, child b = true → ∀ S, Clique adj S → (∀ x ∈ S, In b x) → S.card < k)
    (cs : List (List Nat)) (rem : Nat) (run : searchColors child adj (k+1) cs rem = true)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x)
    (C : Coloring adj cs) (cover : ∀ x ∈ S, Covered cs x) : S.card < k+1 := by
  induction cs generalizing rem with
  | nil =>
    have h := coloring_card adj [] S C cl cover
    simp only [List.length_nil] at h
    omega
  | cons cls more rec =>
    by_cases hsize : more.length + 1 < k+1
    · exact (coloring_card adj (cls :: more) S C cl cover).trans_lt hsize
    · simp only [searchColors, if_neg hsize] at run
      split at run
      next => contradiction
      next res hres =>
        by_contra hn
        have hs := explore_sound child adj k ih cls rem res hres S cl bits (by omega)
        exact hn (rec _ run hs.1 (fun c hc => C _ (List.mem_cons_of_mem _ hc)) (by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := cover x hx
          rcases List.mem_cons.mp hy with (rfl | hh)
          · exact (hs.2 x hx hxy).elim
          · exact ⟨y, hh, hxy⟩))

/- `check adj fuel k candidates` certifies that candidates contain no `k`-clique. -/
def check (adj : Nat → Nat) (fuel : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, rem =>
      match color adj fuel fuel rem with
      | none => false
      | some cs => searchColors (check adj fuel k) adj (k+1) cs rem

theorem sound (adj : Nat → Nat) (fuel k rem : Nat) (run : check adj fuel k rem = true)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x) : S.card < k := by
  induction k generalizing rem S with
  | zero => contradiction
  | succ k ih =>
    change (match color adj fuel fuel rem with
      | none => false
      | some cs => searchColors (check adj fuel k) adj (k+1) cs rem) = true at run
    split at run
    next => contradiction
    next cs hc =>
      have good := color_sound adj fuel fuel rem cs hc
      exact search_sound _ _ _ ih cs rem run S cl bits good.1 (fun x hx => good.2 x (bits x hx))

/- Check that a deterministic greedy coloring covers all the candidates
within the given number of classes. -/
def colorOnly (adj : Nat → Nat) (perClass classes rem : Nat) : Bool :=
  (color adj perClass classes rem).isSome

theorem color_length (adj : Nat → Nat) (perClass fuel rem : Nat)
    (cs : List (List Nat)) (h : color adj perClass fuel rem = some cs) :
    cs.length ≤ fuel := by
  induction fuel generalizing rem cs with
  | zero =>
    by_cases hz : rem = 0 <;> simp_all [color]
  | succ f ih =>
    by_cases hz : rem = 0
    · simp_all [color]
    · simp only [color, if_neg hz] at h
      obtain ⟨pre,hpre,rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using Nat.succ_le_succ (ih _ _ hpre)

theorem colorOnly_sound (adj : Nat → Nat) (perClass k rem : Nat)
    (h : colorOnly adj perClass k rem = true) (S : Finset Nat) (cl : Clique adj S)
    (incl : ∀ x ∈ S, In rem x) : S.card ≤ k := by
  obtain ⟨cs,hcs⟩ := Option.isSome_iff_exists.mp h
  have hc := color_sound adj perClass k rem cs hcs
  exact (coloring_card adj cs S hc.1 cl (fun v hv => hc.2 v (incl v hv))).trans
    (color_length adj perClass k rem cs hcs)

/- Compute only the residual candidates of one greedy class. -/
def stripClass (adj : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, rem => rem
  | fuel+1, avail, rem =>
    if avail = 0 then rem else
      let v := fastLog avail
      let bit := 1 <<< v
      let keep := avail ^^^ bit
      stripClass adj fuel (keep ^^^ (keep &&& adj v)) (rem ^^^ bit)

theorem stripClass_eq (adj : Nat → Nat) (fuel avail rem : Nat) :
    stripClass adj fuel avail rem = (selectClass adj fuel avail rem).2 := by
  induction fuel generalizing avail rem with
  | zero => rfl
  | succ fuel ih =>
    simp only [stripClass,selectClass]
    split
    · simp_all
    · simp only [clear,without,Nat.shiftLeft_eq,Nat.one_mul,ih]

/- Test the same greedy coloring by discarding each class once it is complete. -/
def colorOnlyFast (adj : Nat → Nat) (perClass : Nat) : Nat → Nat → Bool
  | 0, rem => rem == 0
  | n+1, rem =>
    if rem = 0 then true else colorOnlyFast adj perClass n (stripClass adj perClass rem rem)

theorem colorOnlyFast_eq (adj : Nat → Nat) (perClass n rem : Nat) :
    colorOnlyFast adj perClass n rem = colorOnly adj perClass n rem := by
  induction n generalizing rem with
  | zero => by_cases h : rem = 0 <;> simp [h,colorOnlyFast,colorOnly,color]
  | succ n ih =>
    by_cases h : rem = 0
    · simp [h,colorOnlyFast,colorOnly,color]
    · simp only [colorOnlyFast,colorOnly,color,if_neg h,stripClass_eq,ih,Option.isSome_map]

theorem colorOnlyFast_sound (adj : Nat → Nat) (perClass k rem : Nat)
    (h : colorOnlyFast adj perClass k rem = true) (S : Finset Nat) (cl : Clique adj S)
    (incl : ∀ x ∈ S, In rem x) : S.card ≤ k :=
  colorOnly_sound adj perClass k rem ((colorOnlyFast_eq adj perClass k rem) ▸ h) S cl incl

end Lean2144209.Graph212.CliqueCheck

-- Source module: Graph144Masks
namespace Lean2144209.Graph212

open CliqueCheck

/- A signed vertex has the canonical dense index `2 * group + socket`. -/
def signedCode {G : ℕ} [NeZero G] (v : ZMod G × Bool) : Nat :=
  2 * v.1.val + v.2.toNat

theorem signedCode_lt {G : ℕ} [NeZero G] (v : ZMod G × Bool) : signedCode v < 2 * G := by
  have h := ZMod.val_lt v.1
  have b := Bool.toNat_lt v.2
  unfold signedCode
  omega

theorem signedCode_inj {G : ℕ} [NeZero G] : Function.Injective (signedCode : ZMod G × Bool → Nat) := by
  intro x y h
  have bx := Bool.toNat_lt x.2
  have by' := Bool.toNat_lt y.2
  change 2*x.1.val+x.2.toNat = 2*y.1.val+y.2.toNat at h
  apply Prod.ext
  · exact ZMod.val_injective G (by omega)
  · have bits : x.2.toNat = y.2.toNat := by omega
    have fromNat (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl
    rw [← fromNat x.2, ← fromNat y.2, bits]

/- Rotate a width-`n` bitset left by `k` places. -/
def rotate (n k b : Nat) : Nat := 2^k * (b % 2^(n-k)) + b / 2^(n-k)

theorem rotate_bit {n k b j : Nat} (hb : b < 2^n) (hk : k ≤ n) (hj : j < n) :
    (rotate n k b).testBit j = b.testBit (if j < k then j + n - k else j-k) := by
  have hrest : b / 2^(n-k) < 2^k := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [Nat.mul_comm, Nat.pow_sub_mul_pow _ hk]
    exact hb
  unfold rotate
  rw [Nat.testBit_two_pow_mul_add _ hrest, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  split
  next h => rw [show j+(n-k)=j+n-k by omega]
  next h => simp [show j-k<n-k by omega]

theorem val_sub_cases {G : ℕ} [NeZero G] (x y : ZMod G) :
    (y-x).val = if y.val < x.val then y.val+G-x.val else y.val-x.val := by
  split
  next ht =>
    have hn : x ≠ y := by intro e; rw [e] at ht; omega
    let hf : NeZero (x-y) := ⟨sub_ne_zero.mpr hn⟩
    rw [← neg_sub, ZMod.val_neg_of_ne_zero, ZMod.val_sub (by omega)]
    have hx := ZMod.val_lt x
    omega
  next h => apply ZMod.val_sub (by omega)

theorem rotate_signed {G : ℕ} [NeZero G] (x : ZMod G) (v : ZMod G × Bool) {b : Nat}
    (hb : b < 2^(2*G)) :
    (rotate (2*G) (2*x.val) b).testBit (signedCode v) = b.testBit (signedCode (v.1-x,v.2)) := by
  have hx := ZMod.val_lt x
  have hv := signedCode_lt v
  have hs := Bool.toNat_lt v.2
  rw [rotate_bit hb (by omega) hv, signedCode, signedCode, val_sub_cases]
  dsimp only
  by_cases h : v.1.val < x.val
  · rw [if_pos h, if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg h, if_neg (by omega)]
    congr 1
    omega

/- Three bitsets at the origin determine every adjacency and source-neighbor
row by rotation. The bound and correspondence are checked independently. -/
structure Masks {G : ℕ} [NeZero G] (g : Signed G) where
  base : Bool → Nat
  target : Nat
  base_lt : ∀ b, base b < 2^(2*G)
  target_lt : target < 2^(2*G)
  base_eq : ∀ b v, In (base b) (signedCode v) ↔ g.linked (0,b) v
  target_eq : ∀ v, In target (signedCode v) ↔ g.label v.1 = some v.2

namespace Masks

variable {G : ℕ} [NeZero G] {g : Signed G} (M : Masks g)

def adj (i : Nat) : Nat :=
  rotate (2*G) (2*(i/2 % G)) (M.base (i % 2 = 1))

def source (x : ZMod G) : Nat := rotate (2*G) (2*x.val) M.target

theorem adj_code (v : ZMod G × Bool) : M.adj (signedCode v) =
    rotate (2*G) (2*v.1.val) (M.base v.2) := by
  have ht := Bool.toNat_lt v.2
  have hv := ZMod.val_lt v.1
  have h1 : signedCode v / 2 = v.1.val := by unfold signedCode; omega
  have h2 : decide (signedCode v % 2 = 1) = v.2 := by
    rcases v with ⟨a,b⟩
    cases b <;> simp [signedCode]
  unfold adj
  rw [h1, Nat.mod_eq_of_lt hv, h2]

theorem adj_iff (x y : ZMod G × Bool) : In (M.adj (signedCode x)) (signedCode y) ↔ g.linked x y := by
  rw [adj_code, In, rotate_signed _ _ (M.base_lt x.2), ← In, M.base_eq]
  have he : 0 - (y.1 - x.1) = x.1 - y.1 := by rw [zero_sub, neg_sub]
  simp [Signed.linked, he]

theorem source_iff (x : ZMod G) (y : ZMod G × Bool) :
    In (M.source x) (signedCode y) ↔ g.label (y.1-x) = some y.2 := by
  rw [source, In, rotate_signed _ _ M.target_lt, ← In, M.target_eq]

theorem clique_of_coherent {S : Finset (ZMod G × Bool)} (h : g.coherent S) :
    Clique M.adj (S.image signedCode) := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact (M.adj_iff a b).mpr (h a ha b hb (fun eq => ne (congrArg signedCode eq)))

theorem cap_of_run {S : Finset (ZMod G × Bool)} (h : g.coherent S) {bits need fuel : Nat}
    (run : check M.adj fuel need bits = true) (below : ∀ x ∈ S, In bits (signedCode x)) :
    S.card < need := by
  have b := sound M.adj fuel need bits run (S.image signedCode) (M.clique_of_coherent h) (by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact below v hv)
  rwa [Finset.card_image_of_injective _ signedCode_inj] at b

end Masks

end Lean2144209.Graph212

-- Source module: Graph144Raw
namespace Lean2144209.Graph212

open CliqueCheck

/- Binary digit access by reducing a quotient modulo two. -/
def digit (bits i : Nat) : Bool := decide (bits / 2^i % 2 = 1)

theorem digit_eq (bits i : Nat) : digit bits i = bits.testBit i := by
  simp [digit, Nat.testBit_eq_decide_div_mod_eq]

/- A finite presentation records the three adjacency masks rooted at group zero. -/
structure Raw where
  target : Nat
  baseZero : Nat
  baseOne : Nat

def Raw.base (raw : Raw) (b : Bool) : Nat := if b then raw.baseOne else raw.baseZero

def Raw.tag (raw : Raw) (i : Nat) : Option Bool :=
  if digit raw.target (2*i) then some false else
    if digit raw.target (2*i+1) then some true else none

def Raw.flipOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, d.val = 0 ∨ (raw.tag d.val).isSome = !(raw.tag (G-d.val)).isSome

def Raw.degreeOK (raw : Raw) (G : Nat) : Prop :=
  ((Finset.univ : Finset (Fin G)).filter (fun d => (raw.tag d.val).isSome)).card = (G-1)/2

def Raw.baseOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, ∀ a b : Bool, digit (raw.base a) (2*d.val+b.toNat) =
    decide (raw.tag d.val = some b ∨ raw.tag (if d.val = 0 then 0 else G-d.val) = some a)

def Raw.targetOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, ∀ b : Bool, digit raw.target (2*d.val+b.toNat) = decide (raw.tag d.val = some b)

instance (raw : Raw) (G : Nat) : Decidable (raw.flipOK G) := by unfold Raw.flipOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.degreeOK G) := by unfold Raw.degreeOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.baseOK G) := by unfold Raw.baseOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.targetOK G) := by unfold Raw.targetOK; infer_instance

theorem val_neg_cases {G : Nat} [NeZero G] (v : ZMod G) :
    (-v).val = if v.val = 0 then 0 else G-v.val := by
  split
  next h =>
    have hv : v = 0 := ZMod.val_injective G (by simpa only [ZMod.val_zero] using h)
    simp [hv]
  next h =>
    let hv : NeZero v := ⟨fun eq => h (eq ▸ ZMod.val_zero)⟩
    exact ZMod.val_neg_of_ne_zero v

def Raw.signed {G : Nat} [NeZero G] (raw : Raw)
    (zero : raw.tag 0 = none) (flip : raw.flipOK G) (degree : raw.degreeOK G) : Signed G where
  label d := raw.tag d.val
  label_zero := by simpa only [ZMod.val_zero] using zero
  label_isSome_flip := by
    intro d hd
    have hn : d.val ≠ 0 := fun he => hd (ZMod.val_injective G (by simpa using he))
    rw [val_neg_cases, if_neg hn]
    exact (flip ⟨d.val, ZMod.val_lt d⟩).resolve_left hn
  label_degree := by
    rw [← degree]
    symm
    apply Finset.card_equiv (ZMod.finEquiv G).toEquiv
    intro a
    have he : (ZMod.finEquiv G a).val = a.val := by
      cases G with
      | zero => exact (Fin.elim0 a)
      | succ G => rfl
    simp [he]

def Raw.masks {G : Nat} [NeZero G] (raw : Raw) {z : raw.tag 0 = none} {f : raw.flipOK G} {d : raw.degreeOK G}
    (small : ∀ a, raw.base a < 2^(2*G)) (target : raw.target < 2^(2*G))
    (base : raw.baseOK G) (tar : raw.targetOK G) : Masks (raw.signed z f d) where
  base := raw.base
  target := raw.target
  base_lt := small
  target_lt := target
  base_eq := by
    intro b v
    have h := base ⟨v.1.val, ZMod.val_lt v.1⟩ b v.2
    rw [digit_eq] at h
    unfold In signedCode Signed.linked
    simp only [sub_zero, zero_sub, Raw.signed, val_neg_cases]
    rw [h]
    exact decide_eq_true_iff
  target_eq := by
    intro v
    have h := tar ⟨v.1.val, ZMod.val_lt v.1⟩ v.2
    rw [digit_eq] at h
    unfold In signedCode Raw.signed
    rw [h]
    exact decide_eq_true_iff

end Lean2144209.Graph212

-- Source module: Graph144Concrete
namespace Lean2144209.Graph212

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def raw89 : Raw := ⟨0x1005221044180a26006241069010a8284912205a194, 0x3cd0f522dc74180ae6c36e71369310a8eb79d22f5ad94, 0x31f05ee1347dbfa263c624dc69cdfab28491ee05a194⟩

def signed89 : Signed 89 := raw89.signed (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def masks89 : Masks signed89 := raw89.masks (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

def raw181 : Raw := ⟨0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200, 0x2622b46efe1b62e2da0f9af18654167f241ceafde972ddd27c1d5019eb2573ebf38e50c5a0d21234e1513b42230, 0x26ee876202d86e2e1af09a0db657d640e7d32a01294e111e43d15fd928e54c280cb25f35af1edec72d5dc87eecc⟩

def signed181 : Signed 181 := raw181.signed (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def masks181 : Masks signed181 := raw181.masks (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lean2144209.Graph212

-- Source module: Graph144SmallCaps
namespace Lean2144209.Graph212

theorem remote89 {S : Finset (ZMod 89 × Bool)} (h : signed89.coherent S) :
    S.card ≤ 7 ∧ ∀ X : Finset (ZMod 89), signed89.sourced X S →
      (X.Nonempty → S.card ≤ 5) ∧ (2 ≤ X.card → S.card ≤ 3) ∧ (3 ≤ X.card → S.card ≤ 3) :=
  ⟨SensitivityCampaign.signedOrdinary89 signed89.label (fun _ => rfl) S h,
   SensitivityCampaign.signedSources89 signed89.label (fun _ => rfl) S h⟩

theorem signed89_coherentCap {S : Finset (ZMod 89 × Bool)} (h : signed89.coherent S) :
    S.card ≤ 7 := (remote89 h).1

theorem signed89_sourceCap1 {S : Finset (ZMod 89 × Bool)} {X : Finset (ZMod 89)}
    (h : signed89.coherent S) (src : signed89.sourced X S) (sz : X.Nonempty) : S.card ≤ 5 :=
  ((remote89 h).2 X src).1 sz

theorem signed89_sourceCap2 {S : Finset (ZMod 89 × Bool)} {X : Finset (ZMod 89)}
    (h : signed89.coherent S) (src : signed89.sourced X S) (sz : 2 ≤ X.card) : S.card ≤ 3 :=
  ((remote89 h).2 X src).2.1 sz

theorem signed89_sourceCap3 {S : Finset (ZMod 89 × Bool)} {X : Finset (ZMod 89)}
    (h : signed89.coherent S) (src : signed89.sourced X S) (sz : 3 ≤ X.card) : S.card ≤ 3 :=
  ((remote89 h).2 X src).2.2 sz

theorem remote181 {S : Finset (ZMod 181 × Bool)} (h : signed181.coherent S) :
    S.card ≤ 9 ∧ ∀ X : Finset (ZMod 181), signed181.sourced X S →
      (X.Nonempty → S.card ≤ 7) ∧ (2 ≤ X.card → S.card ≤ 5) ∧ (3 ≤ X.card → S.card ≤ 4) :=
  ⟨SensitivityCampaign.signedOrdinary181 signed181.label (fun _ => rfl) S h,
   SensitivityCampaign.signedSources181 signed181.label (fun _ => rfl) S h⟩

theorem signed181_coherentCap {S : Finset (ZMod 181 × Bool)} (h : signed181.coherent S) :
    S.card ≤ 9 := (remote181 h).1

theorem signed181_sourceCap1 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : X.Nonempty) : S.card ≤ 7 :=
  ((remote181 h).2 X src).1 sz

theorem signed181_sourceCap2 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : 2 ≤ X.card) : S.card ≤ 5 :=
  ((remote181 h).2 X src).2.1 sz

theorem signed181_sourceCap3 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : 3 ≤ X.card) : S.card ≤ 4 :=
  ((remote181 h).2 X src).2.2 sz

end Lean2144209.Graph212

-- Source module: NumericData
/-! Integer data for the four-stage 401-group, 15-row separation. Table indices are
zero based. A physical scalar rank `r` reaches level `i` precisely if `i+1 ≤ r`. -/
namespace Lean2144209.Numeric

structure Profile where
  upData : Nat
  downData : Nat
  deriving Inhabited, Repr

def pairIndex (i j : Nat) : Nat := i*(45-i)/2 + (j-i)
def fieldAt (data width index : Nat) : Nat := ((data >>> (width*index)) &&& ((1 <<< width)-1))
def signedAt (data width index : Nat) : Int := (fieldAt data width index : Int) - ((1 <<< (width-1) : Nat) : Int)
def Profile.up (p : Profile) (i j : Nat) : Nat := fieldAt p.upData 80 (pairIndex i j)
def Profile.down (p : Profile) (i j : Nat) : Nat := fieldAt p.downData 80 (pairIndex i j)

end Lean2144209.Numeric

-- Source module: Numeric144Data
/-! Integer profiles and recipe data for the ten-stage separation.
The profile entries use zero-based level indices.
Unary cutoffs and targets use physical ranks and have sentinel `11`.
The proof derives all inequalities from Lean computations on these data. -/
namespace Lean2144209.Numeric212

/- Number of disjoint sensitive blocks supplied by a complete ten-stage cycle. -/
/- Sensitivity multiplier for the two-period cycle. -/
/- Number of groups at each paired stage, with zero at the unary stage. -/
/- Fiber size at each paired stage, with zero at the unary stage. -/
/- The paired-stage entries at absolute stage index `t`, from input stage 0.
The unary stage uses a separate recipe and has no paired entries. -/
/- Original unary recipe, using physical ranks. -/
/- Chosen subinterval for checking an upward transfer. Encoded as `12*a+c`. -/
/- Chosen subinterval for checking a downward transfer. Unary data uses
`12*a+c`, paired data uses `2*(12*a+c)+exact` with an exact-shell flag. -/
end Lean2144209.Numeric212

-- Source module: Gates
/-! Paired ranked gates. Scalar rank zero means that no level accepts. A level
indexed by `j : Fin k` corresponds to the positive rank `j.val + 1`. -/

namespace Lean2144209

structure RowSpec where
  guard : Nat
  quota : Nat
  lower : Nat → Nat
  upper : Nat → Nat

structure Arena (N : Nat) where
  arrows : Fin N → Finset (Fin N)
  selector : Fin N → Fin N → Option Bool
  loopless : ∀ v, v ∉ arrows v

def readGuard (selector : Option Bool) (ranks : Bool → Nat) : Nat :=
  match selector with
  | some b => ranks b
  | none => max (ranks false) (ranks true)

def failCount {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Nat :=
  ((a.arrows v).filter fun w => s.guard ≤ readGuard (a.selector v w) (r w)).card

def rowWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Prop :=
  let d := failCount a s r v
  d ≤ s.quota ∧ s.lower d ≤ min (r v false) (r v true) ∧
    s.upper d ≤ max (r v false) (r v true)

theorem rowWins_iff {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) :
    rowWins a s r v ↔ failCount a s r v ≤ s.quota ∧
      s.lower (failCount a s r v) ≤ min (r v false) (r v true) ∧
      s.upper (failCount a s r v) ≤ max (r v false) (r v true) := Iff.rfl

def levelWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat) : Prop :=
  ∃ v, rowWins a s r v

noncomputable def gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Fin k)).filter fun j => levelWins a (recipe j) r).sup
    fun j => j.val + 1

/- Conditions used for block growth. Stronger monotone recipe hypotheses for
one-bit upper bounds can be imposed separately. -/
structure BlockValid {k : Nat} (s : RowSpec) : Prop where
  guard_pos : 0 < s.guard
  lower_pos : ∀ d, d ≤ s.quota → 0 < s.lower d
  lower_zero_le : s.lower 0 ≤ k
  upper_zero_le : s.upper 0 ≤ k

theorem gateRank_le {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : gateRank a recipe r ≤ k := by
  classical
  unfold gateRank
  exact Finset.sup_le fun j _ => j.isLt

theorem le_gateRank_of_wins {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) (j : Fin k) (h : levelWins a (recipe j) r) :
    j.val + 1 ≤ gateRank a recipe r := by
  classical
  unfold gateRank
  exact Finset.le_sup (f := fun i : Fin k => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem gateRank_eq_zero_of_no_wins {N k : Nat} (a : Arena N)
    (recipe : Fin k → RowSpec) (r : Fin N → Bool → Nat)
    (h : ∀ j, ¬levelWins a (recipe j) r) : gateRank a recipe r = 0 := by
  classical
  unfold gateRank
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).elim

/- The inclusion needed to pass between the rank and a specific winning level. -/
def LevelsNested {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec) : Prop :=
  ∀ (r : Fin N → Bool → Nat) (i j : Fin k), i ≤ j →
    levelWins a (recipe j) r → levelWins a (recipe i) r

/- Pairwise conditions on the numeric tables, including grade monotonicity. -/
structure RecipeOrdered {k : Nat} (recipe : Fin k → RowSpec) : Prop where
  guard_anti : ∀ i j, i ≤ j → (recipe j).guard ≤ (recipe i).guard
  quota_anti : ∀ i j, i ≤ j → (recipe j).quota ≤ (recipe i).quota
  lower_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).lower d ≤ (recipe j).lower e
  upper_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).upper d ≤ (recipe j).upper e

theorem failCount_mono {N : Nat} (a : Arena N) (s t : RowSpec) (h : t.guard ≤ s.guard)
    (r : Fin N → Bool → Nat) (v : Fin N) : failCount a s r v ≤ failCount a t r v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw, hs⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hw,h.trans hs⟩

theorem levelsNested_of_ordered {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (h : RecipeOrdered recipe) : LevelsNested a recipe := by
  rintro r i j hij ⟨v,hv⟩
  obtain ⟨hd,hl,hu⟩ := (rowWins_iff _ _ _ _).mp hv
  have le := failCount_mono a _ _ (h.guard_anti i j hij) r v
  exact ⟨v,le.trans (hd.trans (h.quota_anti i j hij)),
    (h.lower_mono i j hij _ _ le hd).trans hl,(h.upper_mono i j hij _ _ le hd).trans hu⟩

theorem levelWins_iff_le_gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (hn : LevelsNested a recipe) (r : Fin N → Bool → Nat) (j : Fin k) :
    levelWins a (recipe j) r ↔ j.val + 1 ≤ gateRank a recipe r := by
  classical
  refine ⟨le_gateRank_of_wins a recipe r j, ?_⟩
  intro high
  by_contra low
  have bound : gateRank a recipe r ≤ j.val := by
    unfold gateRank
    apply Finset.sup_le
    intro i hi
    have iw := (Finset.mem_filter.mp hi).2
    have hlt : i < j := lt_of_not_ge fun h => low (hn r j i h iw)
    exact hlt
  omega

@[simp] theorem readGuard_zero (sel : Option Bool) :
    readGuard sel (fun _ => 0) = 0 := by cases sel <;> rfl

theorem gateRank_zero {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) :
    gateRank a recipe (fun _ _ => 0) = 0 := by
  apply gateRank_eq_zero_of_no_wins
  rintro j ⟨v,h⟩
  obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp h
  have hp := (ok j).lower_pos _ hd
  simp at hlo
  omega

theorem isolated_failCount {N : Nat} (a : Arena N) (s : RowSpec) (hs : 0 < s.guard)
    (v : Fin N) (t : Bool → Nat) :
    failCount a s (fun w b => if w = v then t b else 0) v = 0 := by
  classical
  unfold failCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hw
  have hn : w ≠ v := by rintro rfl; exact a.loopless _ ha
  have hz : readGuard (a.selector v w) (fun b => if w = v then t b else 0) = 0 := by
    simp [hn]
  rw [hz] at hb
  omega

theorem gateRank_isolated {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) (hk : 0 < k)
    (v : Fin N) (t : Bool → Nat) (ht : ∀ b, t b = 0 ∨ t b = k) :
    gateRank a recipe (fun w b => if w = v then t b else 0) =
      if t false = k ∧ t true = k then k else 0 := by
  classical
  split_ifs with h
  · apply le_antisymm (gateRank_le _ _ _)
    let j : Fin k := ⟨k-1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    apply hj.ge.trans
    apply le_gateRank_of_wins
    refine ⟨v, ?_⟩
    rw [rowWins_iff, isolated_failCount _ _ (ok j).guard_pos]
    simpa [h.1, h.2] using And.intro (Nat.zero_le (recipe j).quota)
      (And.intro (ok j).lower_zero_le (ok j).upper_zero_le)
  · apply gateRank_eq_zero_of_no_wins
    rintro j ⟨w, hw⟩
    obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp hw
    have hp := (ok j).lower_pos _ hd
    by_cases he : w = v
    · subst w
      rcases ht false with h0 | h0
      · simp [h0] at hlo; omega
      rcases ht true with h1 | h1
      · simp [h1] at hlo; omega
      exact h ⟨h0,h1⟩
    · simp [he] at hlo
      omega

end Lean2144209

-- Source module: TransferCore
/-! Local one-bit repair for a paired row. Ranks and thresholds may all be
shifted by one, so that rank zero denotes the inactive input. -/

namespace Lean2144209.Transfer

/- A pair meets the two sorted cutoffs. -/
def meets (t u x y : Nat) : Prop :=
  t ≤ x ∧ t ≤ y ∧ (u ≤ x ∨ u ≤ y)

/- A row target, including the guard quota. -/
def target (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) : Prop :=
  d ≤ q ∧ meets (lo d) (hi d) x y

theorem meets_iff_min_max (t u x y : Nat) :
    meets t u x y ↔ t ≤ min x y ∧ u ≤ max x y := by
  simp [meets, le_min_iff, le_max_iff, and_assoc]

theorem meets_comm (t u x y : Nat) : meets t u x y ↔ meets t u y x := by
  simp [meets, and_left_comm, or_comm]

theorem target_mono_count {q : Nat} {lo hi : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) {d e x y : Nat} (hde : d ≤ e)
    (h : target q lo hi e x y) : target q lo hi d x y := by
  rcases h with ⟨hq, hx, hy, hxy⟩
  exact ⟨hde.trans hq,(hlo hde).trans hx,(hlo hde).trans hy,
    hxy.imp ((hhi hde).trans ·) ((hhi hde).trans ·)⟩

/- Required value of the changing socket when the mate is fixed, if possible. -/
def needed (t u mate : Nat) : Option Nat :=
  if u ≤ mate then some t else if t ≤ mate then some u else none

theorem meets_iff_needed {t u x y : Nat} (htu : t ≤ u) :
    meets t u x y ↔ ∃ n, needed t u y = some n ∧ n ≤ x := by
  by_cases hu : u ≤ y
  · have ht : t ≤ y := htu.trans hu
    simp [meets, needed, hu, ht]
  · by_cases ht : t ≤ y
    · simp [meets, needed, hu, ht]
      exact fun h => htu.trans h
    · simp [meets, needed, hu, ht]

/- A repair to one target socket must cross its minimal feasible value. -/
theorem own_gain {q d x x' y : Nat} {lo hi : Nat → Nat}
    (htu : lo d ≤ hi d) (before : ¬ target q lo hi d x y)
    (after : target q lo hi d x' y) :
    d ≤ q ∧ lo d ≤ y ∧
      ∃ n, needed (lo d) (hi d) y = some n ∧ x < n ∧ n ≤ x' := by
  obtain ⟨n, hn, hn'⟩ := (meets_iff_needed htu).1 after.2
  refine ⟨after.1, after.2.2.1, n, hn, ?_, hn'⟩
  by_contra! h
  exact before ⟨after.1,(meets_iff_needed htu).2 ⟨n,hn,h⟩⟩

/- If both sockets were already below the guard cutoff then an own-target
repair is impossible, since the unchanged mate would stay too small. -/
theorem own_gain_mate_active {q d x x' y g : Nat} {lo hi : Nat → Nat}
    (hg : g ≤ lo d) (after : target q lo hi d x' y) : g ≤ y :=
  hg.trans after.2.2.1

/- Conversely, a one-socket loss must cross down through its minimal target. -/
theorem own_loss {q d x x' y : Nat} {lo hi : Nat → Nat}
    (htu : lo d ≤ hi d) (before : target q lo hi d x y)
    (after : ¬ target q lo hi d x' y) :
    ∃ n, needed (lo d) (hi d) y = some n ∧ x' < n ∧ n ≤ x := by
  obtain ⟨n, hn, hnx⟩ := (meets_iff_needed htu).1 before.2
  refine ⟨n,hn,?_,hnx⟩
  by_contra! h
  exact after ⟨before.1,(meets_iff_needed htu).2 ⟨n,hn,h⟩⟩

/- Number of currently failing outgoing guards. -/
def failures {V : Type*} (neighbors : Finset V) (threshold : Nat) (read : V → Nat) : Nat :=
  (neighbors.filter (fun v => threshold ≤ read v)).card

theorem failures_congr {V : Type*} {s : Finset V} {g : Nat} {x y : V → Nat}
    (h : ∀ v ∈ s, x v = y v) : failures s g x = failures s g y := by
  unfold failures
  congr 1
  exact Finset.filter_congr (fun v hv => by rw [h v hv])

theorem failures_antitone_cutoff {V : Type*} {s : Finset V} {g h : Nat}
    {x : V → Nat} (hgh : g ≤ h) : failures s h x ≤ failures s g x := by
  apply Finset.card_le_card
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hvs, hhv⟩
  exact Finset.mem_filter.mpr ⟨hvs, hgh.trans hhv⟩

theorem failures_split {V : Type*} [DecidableEq V] {s : Finset V} {v : V}
    (hv : v ∈ s) (g : Nat) (x : V → Nat) :
    failures s g x = failures (s.erase v) g x + if g ≤ x v then 1 else 0 := by
  unfold failures
  conv_lhs => rw [← Finset.insert_erase hv, Finset.filter_insert]
  by_cases h : g ≤ x v <;> simp [h]

/- A strict decrease at a fixed row under a change localized to one head
amounts to precisely one removed failure. The changed head crosses the cutoff. -/
theorem failures_drop {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g : Nat} (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (drop : failures s g y < failures s g x) :
    z ∈ s ∧ g ≤ x z ∧ y z < g ∧ failures s g x = failures s g y + 1 := by
  have hz : z ∈ s := by
    by_contra hz
    have := failures_congr (s := s) (g := g) (x := x) (y := y)
      (fun v hv => away v hv (fun e => hz (e ▸ hv)))
    omega
  have rest : failures (s.erase z) g x = failures (s.erase z) g y := by
    apply failures_congr
    intro v hv
    exact away v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  have ex := failures_split hz g x
  have ey := failures_split hz g y
  refine ⟨hz, ?_⟩
  by_cases hx : g ≤ x z <;> by_cases hy : g ≤ y z <;>
    simp only [hx, hy, if_true, if_false] at ex ey <;> omega

/- Winning with unchanged targets forces a guard decrease. -/
theorem guard_gain {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g q l r : Nat} {lo hi : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (before : ¬ target q lo hi (failures s g x) l r)
    (after : target q lo hi (failures s g y) l r) :
    z ∈ s ∧ g ≤ x z ∧ y z < g ∧
      failures s g x = failures s g y + 1 ∧
      1 ≤ failures s g x ∧ failures s g x ≤ q+1 := by
  have hd : failures s g y < failures s g x := by
    by_contra! h
    exact before (target_mono_count hlo hhi h after)
  obtain ⟨hz, hx, hy, eq⟩ := failures_drop away hd
  exact ⟨hz,hx,hy,eq,by omega,by have := after.1; omega⟩

/- A guard repair that enters both the weak and strong levels must fall
from at least the weak cutoff to below the strong cutoff. -/
theorem guard_gain_two_cutoffs {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g G q Q l r : Nat} {lo hi LO HI : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) (hLO : Monotone LO) (hHI : Monotone HI)
    (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (weak0 : ¬ target Q LO HI (failures s G x) l r)
    (weak1 : target Q LO HI (failures s G y) l r)
    (strong0 : ¬ target q lo hi (failures s g x) l r)
    (strong1 : target q lo hi (failures s g y) l r) :
    z ∈ s ∧ G ≤ x z ∧ y z < g ∧
      failures s g x = failures s g y+1 ∧ target q lo hi (failures s g x-1) l r := by
  obtain ⟨_, hx, _, _, _, _⟩ := guard_gain hLO hHI away weak0 weak1
  obtain ⟨hz, _, hy, eq, _, _⟩ := guard_gain hlo hhi away strong0 strong1
  exact ⟨hz,hx,hy,eq,by simpa [eq] using strong1⟩

end Lean2144209.Transfer

-- Source module: Transfer
namespace Lean2144209.Transfer

/- Pointwise adjacency after one input-bit flip inside the socket (p,b). -/
def SingleSocket {N : Nat} (x y : Fin N → Bool → Nat) (p : Fin N) (b : Bool) : Prop :=
  ∀ w t, w ≠ p ∨ t ≠ b → x w t = y w t

/- Static numeric monotonicity conditions for a single entry. -/
structure Regular (s : RowSpec) : Prop where
  lower_mono : Monotone s.lower
  upper_mono : Monotone s.upper
  ordered : ∀ d, d ≤ s.quota → s.lower d ≤ s.upper d
  above_guard : ∀ d, d ≤ s.quota → s.guard ≤ s.lower d

/- Weak entry a is nested below strong entry c. -/
structure OrderedEntries (a c : RowSpec) : Prop where
  cutoff : c.guard ≤ a.guard
  quota : c.quota ≤ a.quota
  lower : ∀ d, d ≤ c.quota → a.lower d ≤ c.lower d
  upper : ∀ d, d ≤ c.quota → a.upper d ≤ c.upper d

theorem wins_iff_target {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A s x v ↔
      target s.quota s.lower s.upper (failCount A s x v) (x v false) (x v true) := by
  rw [rowWins_iff]
  unfold target
  rw [meets_iff_min_max]

theorem target_swap (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) :
    target q lo hi d x y ↔ target q lo hi d y x := by
  unfold target
  rw [meets_comm]

theorem rowWins_weaken {N : Nat} {A : Arena N} {a c : RowSpec}
    (regular : Regular a) (ord : OrderedEntries a c)
    {x : Fin N → Bool → Nat} {v : Fin N} (wins : rowWins A c x v) : rowWins A a x v := by
  rw [wins_iff_target] at wins ⊢
  let d := failCount A c x v
  have hd : failCount A a x v ≤ d := failures_antitone_cutoff ord.cutoff
  rcases wins with ⟨dq, hx, hy, hxy⟩
  exact target_mono_count regular.lower_mono regular.upper_mono hd
    ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
      hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

theorem own_failures_equal {N : Nat} {A : Arena N} {s : RowSpec}
    {x y : Fin N → Bool → Nat} {v : Fin N} {b : Bool} (one : SingleSocket x y v b) :
    failCount A s x v = failCount A s y v := by
  apply failures_congr
  intro w hw
  have h : w ≠ v := by rintro rfl; exact A.loopless _ hw
  have eq : x w = y w := funext fun t => one w t (Or.inl h)
  rw [eq]

/- A repaired guard reading a maximum also certifies the crossing of
the actual changed socket. All unchanged sockets below the final cutoff
were below that cutoff initially. -/
theorem readGuard_drop {sel : Option Bool} {x y : Bool → Nat} {b : Bool}
    {g G : Nat} (cut : g ≤ G) (h : ∀ t, t ≠ b → x t = y t)
    (old : G ≤ readGuard sel x) (new : readGuard sel y < g) :
    G ≤ x b ∧ y b < g := by
  cases sel with
  | some s =>
    by_cases hs : s = b
    · subst s; exact ⟨old,new⟩
    · change G ≤ x s at old
      change y s < g at new
      have := h s hs
      omega
  | none =>
    change G ≤ max (x false) (x true) at old
    change max (y false) (y true) < g at new
    rw [le_max_iff] at old
    rw [max_lt_iff] at new
    cases b
    · have := h true (by decide)
      omega
    · have := h false (by decide)
      omega

/- The complete dichotomy for a flip that turns a losing row into a winner.
Every field is stated at the actual pre-flip input. -/
theorem row_gain_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (weak0 : ¬rowWins A a x v)
    (strong1 : rowWins A c y v) :
    let d := failCount A c x v
    (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
      ∃ k, needed (c.lower d) (c.upper d) (x v (!b)) = some k ∧
        x v b < k ∧ k ≤ y v b) ∨
    (v ≠ p ∧ p ∈ A.arrows v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
      1 ≤ d ∧ d ≤ c.quota+1 ∧
      target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  dsimp only
  have weak1 := rowWins_weaken ra ord strong1
  have strong0 : ¬rowWins A c x v := fun h => weak0 (rowWins_weaken ra ord h)
  by_cases vp : v = p
  · subst p
    have eq : failCount A c x v = failCount A c y v := own_failures_equal one
    rw [wins_iff_target] at strong0 strong1
    rw [←eq] at strong1
    have horder := rc.ordered _ strong1.1
    left
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at strong1
      rw [target_swap] at strong0 strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
  · right
    have targeteq : x v = y v := funext fun t => one v t (Or.inl vp)
    rw [wins_iff_target] at weak0 weak1 strong0 strong1
    rw [←targeteq] at weak1 strong1
    let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
    let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
    have away : ∀ w ∈ A.arrows v, w ≠ p → X w = Y w := by
      intro w _ h
      have eq : x w = y w := funext fun t => one w t (Or.inl h)
      simp [X,Y,eq]
    obtain ⟨mem,old,newR,eq,post⟩ := guard_gain_two_cutoffs
      rc.lower_mono rc.upper_mono ra.lower_mono ra.upper_mono away weak0 weak1 strong0 strong1
    obtain ⟨cross0,cross1⟩ := readGuard_drop ord.cutoff (fun t ht => one p t (Or.inr ht)) old newR
    have hz : 1 ≤ failCount A c x v := by change 1 ≤ failures _ _ X; omega
    have hb := post.1
    exact ⟨vp,mem,cross0,cross1,hz,by change failures _ _ X ≤ _; omega,post⟩

/- Pass from a crossing of the parent rank to the same row dichotomy. -/
theorem parent_gain_classification {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    ∃ v, let a := recipe i; let c := recipe j; let d := failCount A c x v
      (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
        ∃ n, needed (c.lower d) (c.upper d) (x v (!b)) = some n ∧
          x v b < n ∧ n ≤ y v b) ∨
      (v ≠ p ∧ p ∈ A.arrows v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
        1 ≤ d ∧ d ≤ c.quota+1 ∧
        target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have wo : ¬rowWins A (recipe i) x v := fun h => before.not_ge
    (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  exact ⟨v,row_gain_classification ra rc ord one wo hv⟩

end Lean2144209.Transfer

-- Source module: Paired144Core
/-! Gates with separate tests of the two sockets on an internal arrow. -/
namespace Lean2144209.Paired212
open Transfer

structure Arena (N : Nat) where
  slots : Fin N → Finset (Fin N × Bool)
  loopless : ∀ v b, (v,b) ∉ slots v

def arrows {N : Nat} (a : Arena N) (v : Fin N) : Finset (Fin N) :=
  (a.slots v).image Prod.fst

theorem mem_arrows {N : Nat} {a : Arena N} {v w : Fin N} :
    w ∈ arrows a v ↔ ∃ b, (w,b) ∈ a.slots v := by
  simp [arrows, Prod.exists]

def failCount {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Nat :=
  failures (a.slots v) s.guard (fun w => r w.1 w.2)

def rowWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Prop :=
  let d := failCount a s r v
  d ≤ s.quota ∧ s.lower d ≤ min (r v false) (r v true) ∧
    s.upper d ≤ max (r v false) (r v true)

theorem rowWins_iff {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) :
    rowWins a s r v ↔ failCount a s r v ≤ s.quota ∧
      s.lower (failCount a s r v) ≤ min (r v false) (r v true) ∧
      s.upper (failCount a s r v) ≤ max (r v false) (r v true) := Iff.rfl

def levelWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat) : Prop :=
  ∃ v, rowWins a s r v

noncomputable def gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Fin k)).filter fun j => levelWins a (recipe j) r).sup
    fun j => j.val + 1

theorem gateRank_le {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : gateRank a recipe r ≤ k := by
  classical
  unfold gateRank
  exact Finset.sup_le fun j _ => j.isLt

theorem le_gateRank_of_wins {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) (j : Fin k) (h : levelWins a (recipe j) r) :
    j.val + 1 ≤ gateRank a recipe r := by
  classical
  unfold gateRank
  exact Finset.le_sup (f := fun i : Fin k => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem gateRank_eq_zero_of_no_wins {N k : Nat} (a : Arena N)
    (recipe : Fin k → RowSpec) (r : Fin N → Bool → Nat)
    (h : ∀ j, ¬levelWins a (recipe j) r) : gateRank a recipe r = 0 := by
  classical
  unfold gateRank
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).elim

/- The inclusion needed to pass between the rank and a specific winning level. -/
def LevelsNested {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec) : Prop :=
  ∀ (r : Fin N → Bool → Nat) (i j : Fin k), i ≤ j →
    levelWins a (recipe j) r → levelWins a (recipe i) r

/- Pairwise conditions on the numeric tables, including grade monotonicity. -/
structure RecipeOrdered {k : Nat} (recipe : Fin k → RowSpec) : Prop where
  guard_anti : ∀ i j, i ≤ j → (recipe j).guard ≤ (recipe i).guard
  quota_anti : ∀ i j, i ≤ j → (recipe j).quota ≤ (recipe i).quota
  lower_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).lower d ≤ (recipe j).lower e
  upper_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).upper d ≤ (recipe j).upper e

theorem failCount_mono {N : Nat} (a : Arena N) (s t : RowSpec) (h : t.guard ≤ s.guard)
    (r : Fin N → Bool → Nat) (v : Fin N) : failCount a s r v ≤ failCount a t r v := by
  exact failures_antitone_cutoff h

theorem levelsNested_of_ordered {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (h : RecipeOrdered recipe) : LevelsNested a recipe := by
  rintro r i j hij ⟨v,hv⟩
  obtain ⟨hd,hl,hu⟩ := (rowWins_iff _ _ _ _).mp hv
  have le := failCount_mono a _ _ (h.guard_anti i j hij) r v
  exact ⟨v,le.trans (hd.trans (h.quota_anti i j hij)),
    (h.lower_mono i j hij _ _ le hd).trans hl,(h.upper_mono i j hij _ _ le hd).trans hu⟩

theorem levelWins_iff_le_gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (hn : LevelsNested a recipe) (r : Fin N → Bool → Nat) (j : Fin k) :
    levelWins a (recipe j) r ↔ j.val + 1 ≤ gateRank a recipe r := by
  classical
  refine ⟨le_gateRank_of_wins a recipe r j, ?_⟩
  intro high
  by_contra low
  have bound : gateRank a recipe r ≤ j.val := by
    unfold gateRank
    apply Finset.sup_le
    intro i hi
    have iw := (Finset.mem_filter.mp hi).2
    have hlt : i < j := lt_of_not_ge fun h => low (hn r j i h iw)
    exact hlt
  omega

theorem gateRank_zero {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) :
    gateRank a recipe (fun _ _ => 0) = 0 := by
  apply gateRank_eq_zero_of_no_wins
  rintro j ⟨v,h⟩
  obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp h
  have hp := (ok j).lower_pos _ hd
  simp at hlo
  omega

theorem isolated_failCount {N : Nat} (a : Arena N) (s : RowSpec) (hs : 0 < s.guard)
    (v : Fin N) (t : Bool → Nat) :
    failCount a s (fun w b => if w = v then t b else 0) v = 0 := by
  classical
  unfold failCount failures
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hw
  have hn : w.1 ≠ v := by
    intro he
    apply a.loopless v w.2
    convert ha using 1
    exact Prod.ext he.symm rfl
  simp [hn, Nat.ne_of_gt hs] at hb

theorem gateRank_isolated {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) (hk : 0 < k)
    (v : Fin N) (t : Bool → Nat) (ht : ∀ b, t b = 0 ∨ t b = k) :
    gateRank a recipe (fun w b => if w = v then t b else 0) =
      if t false = k ∧ t true = k then k else 0 := by
  classical
  split_ifs with h
  · apply le_antisymm (gateRank_le _ _ _)
    let j : Fin k := ⟨k-1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    apply hj.ge.trans
    apply le_gateRank_of_wins
    refine ⟨v, ?_⟩
    rw [rowWins_iff, isolated_failCount _ _ (ok j).guard_pos]
    simpa [h.1, h.2] using And.intro (Nat.zero_le (recipe j).quota)
      (And.intro (ok j).lower_zero_le (ok j).upper_zero_le)
  · apply gateRank_eq_zero_of_no_wins
    rintro j ⟨w, hw⟩
    obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp hw
    have hp := (ok j).lower_pos _ hd
    by_cases he : w = v
    · subst w
      rcases ht false with h0 | h0
      · simp [h0] at hlo; omega
      rcases ht true with h1 | h1
      · simp [h1] at hlo; omega
      exact h ⟨h0,h1⟩
    · simp [he] at hlo
      omega


end Lean2144209.Paired212

-- Source module: TransferLoss
namespace Lean2144209.Transfer

/- A target pair has capacity d exactly when d is the largest permitted
failure count for its fixed two ranks. -/
def isCapacity (s : RowSpec) (x y d : Nat) : Prop :=
  ∀ e, target s.quota s.lower s.upper e x y ↔ e ≤ d

theorem exists_capacity {s : RowSpec} (reg : Regular s) {x y d : Nat}
    (hd : target s.quota s.lower s.upper d x y) :
    ∃ cap, isCapacity s x y cap ∧ d ≤ cap := by
  classical
  let allowed := (Finset.range (s.quota+1)).filter
    (fun e => target s.quota s.lower s.upper e x y)
  have mem : ∀ e, e ∈ allowed ↔ target s.quota s.lower s.upper e x y := by
    intro e
    simp only [allowed, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      exact ⟨by have := h.1; omega,h⟩
  have ne : allowed.Nonempty := ⟨d,(mem d).2 hd⟩
  let cap := allowed.max' ne
  have hit : target s.quota s.lower s.upper cap x y := (mem cap).1 (Finset.max'_mem _ _)
  refine ⟨cap,?_,Finset.le_max' _ _ ((mem d).2 hd)⟩
  intro e
  exact ⟨fun h => Finset.le_max' _ _ ((mem e).2 h),
    fun h => target_mono_count reg.lower_mono reg.upper_mono h hit⟩

theorem singleSocket_symm {N : Nat} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (h : SingleSocket x y p b) : SingleSocket y x p b :=
  fun v c hv => (h v c hv).symm

theorem target_weaken_same {a c : RowSpec} (ord : OrderedEntries a c) {d x y : Nat}
    (h : target c.quota c.lower c.upper d x y) : target a.quota a.lower a.upper d x y := by
  rcases h with ⟨dq,hx,hy,hxy⟩
  exact ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
    hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

/- Actual weak/strong failure counts can only hit the strong target capacity
when a change at an external neighbor destroys the weak row. The changed
socket goes from below the strong cutoff to at least the weak cutoff. -/
theorem row_loss_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (strong0 : rowWins A c x v)
    (weak1 : ¬rowWins A a y v) {cap : Nat}
    (hcap : isCapacity c (x v false) (x v true) cap) :
    (v = p ∧ ∃ n, needed (a.lower cap) (a.upper cap) (x v (!b)) = some n ∧
        y v b < n ∧ n ≤ x v b) ∨
    (v ≠ p ∧ p ∈ A.arrows v ∧ x p b < c.guard ∧ a.guard ≤ y p b ∧
      failCount A a x v = cap ∧ failCount A c x v = cap ∧
      isCapacity a (x v false) (x v true) cap) := by
  have sole := row_gain_classification ra rc ord (singleSocket_symm one) weak1 strong0
  have target0 := (wins_iff_target _ _ _ _).1 strong0
  have dcle : failCount A c x v ≤ cap := (hcap _).1 target0
  have dac : failCount A a x v ≤ failCount A c x v := failures_antitone_cutoff ord.cutoff
  have pre := target_weaken_same ord ((hcap cap).2 (le_refl _))
  by_cases vp : v = p
  · subst p
    left
    have eq : failCount A a x v = failCount A a y v := own_failures_equal one
    have post : ¬ target a.quota a.lower a.upper cap (y v false) (y v true) := by
      intro h
      apply weak1
      apply (wins_iff_target _ _ _ _).2
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) h
    have ht := ra.ordered cap pre.1
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at post
      exact ⟨rfl,own_loss ht pre post⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at post
      rw [target_swap] at pre post
      exact ⟨rfl,own_loss ht pre post⟩
  · obtain h | ⟨_,hp,hnew,hold,_,_,_⟩ := sole
    · exact (vp h.1).elim
    right
    have xy : x v = y v := funext fun t => one v t (Or.inl vp)
    have nw := (wins_iff_target _ _ _ _).not.1 weak1
    have w0 := (wins_iff_target _ _ _ _).1 (rowWins_weaken ra ord strong0)
    rw [←xy] at nw
    let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
    let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
    have away : ∀ w ∈ A.arrows v, w ≠ p → Y w = X w := by
      intro w _ h
      have eq : x w = y w := funext fun t => one w t (Or.inl h)
      simp [X,Y,eq]
    obtain ⟨_,_,_,add,_,_⟩ := guard_gain ra.lower_mono ra.upper_mono away nw w0
    change failCount A a y v = failCount A a x v + 1 at add
    have nc : cap < failCount A a y v := by
      by_contra! h
      exact nw (target_mono_count ra.lower_mono ra.upper_mono h pre)
    have deq : failCount A a x v = cap := by omega
    refine ⟨vp,hp,hold,hnew,deq,by omega,?_⟩
    intro d
    constructor
    · intro hd
      by_contra! hc
      apply nw
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) hd
    · intro hd
      exact target_mono_count ra.lower_mono ra.upper_mono hd pre

/- The exact-source optimization. A stronger next row with the identical
guard and sufficient capacity would already have won, contradicting exactness. -/
theorem capacity_discard {N : Nat} {A : Arena N} {c next : RowSpec}
    {x : Fin N → Bool → Nat} {v : Fin N} (same : c.guard = next.guard)
    (reg : Regular next) {d : Nat}
    (hc : failCount A c x v ≤ d) (hn : ¬ rowWins A next x v) :
    ¬ target next.quota next.lower next.upper d (x v false) (x v true) := by
  intro h
  apply hn
  apply (wins_iff_target _ _ _ _).2
  apply target_mono_count reg.lower_mono reg.upper_mono _ h
  simpa [failCount,same] using hc

end Lean2144209.Transfer

-- Source module: Paired144Local
namespace Lean2144209.Paired212
open Transfer

theorem wins_iff_target {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A s x v ↔
      target s.quota s.lower s.upper (failCount A s x v) (x v false) (x v true) := by
  rw [rowWins_iff]
  unfold target
  rw [meets_iff_min_max]

theorem target_swap (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) :
    target q lo hi d x y ↔ target q lo hi d y x := by
  unfold target
  rw [meets_comm]

theorem rowWins_weaken {N : Nat} {A : Arena N} {a c : RowSpec}
    (regular : Regular a) (ord : OrderedEntries a c)
    {x : Fin N → Bool → Nat} {v : Fin N} (wins : rowWins A c x v) : rowWins A a x v := by
  rw [wins_iff_target] at wins ⊢
  let d := failCount A c x v
  have hd : failCount A a x v ≤ d := failures_antitone_cutoff ord.cutoff
  rcases wins with ⟨dq, hx, hy, hxy⟩
  exact target_mono_count regular.lower_mono regular.upper_mono hd
    ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
      hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

theorem own_failures_equal {N : Nat} {A : Arena N} {s : RowSpec}
    {x y : Fin N → Bool → Nat} {v : Fin N} {b : Bool} (one : SingleSocket x y v b) :
    failCount A s x v = failCount A s y v := by
  apply failures_congr
  rintro ⟨w,t⟩ hw
  have h : w ≠ v := by rintro rfl; exact A.loopless w t hw
  exact one w t (Or.inl h)

/- The complete dichotomy for a flip that turns a losing row into a winner.
Every field is stated at the actual pre-flip input. -/
theorem row_gain_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (weak0 : ¬rowWins A a x v)
    (strong1 : rowWins A c y v) :
    let d := failCount A c x v
    (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
      ∃ k, needed (c.lower d) (c.upper d) (x v (!b)) = some k ∧
        x v b < k ∧ k ≤ y v b) ∨
    (v ≠ p ∧ (p,b) ∈ A.slots v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
      1 ≤ d ∧ d ≤ c.quota+1 ∧
      target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  dsimp only
  have weak1 := rowWins_weaken ra ord strong1
  have strong0 : ¬rowWins A c x v := fun h => weak0 (rowWins_weaken ra ord h)
  by_cases vp : v = p
  · subst p
    have eq : failCount A c x v = failCount A c y v := own_failures_equal one
    rw [wins_iff_target] at strong0 strong1
    rw [←eq] at strong1
    have horder := rc.ordered _ strong1.1
    left
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at strong1
      rw [target_swap] at strong0 strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
  · right
    have targeteq : x v = y v := funext fun t => one v t (Or.inl vp)
    rw [wins_iff_target] at weak0 weak1 strong0 strong1
    rw [←targeteq] at weak1 strong1
    let X : Fin N × Bool → Nat := fun w => x w.1 w.2
    let Y : Fin N × Bool → Nat := fun w => y w.1 w.2
    have away : ∀ w ∈ A.slots v, w ≠ (p,b) → X w = Y w := by
      rintro ⟨w,t⟩ _ h
      apply one
      by_cases ht : t = b
      · exact Or.inl (fun hw => h (Prod.ext hw ht))
      · exact Or.inr ht
    obtain ⟨mem,old,newR,eq,post⟩ := guard_gain_two_cutoffs
      rc.lower_mono rc.upper_mono ra.lower_mono ra.upper_mono away weak0 weak1 strong0 strong1
    have hz : 1 ≤ failCount A c x v := by change 1 ≤ failures _ _ X; omega
    have hb := post.1
    exact ⟨vp,mem,old,newR,hz,by change failures _ _ X ≤ _; omega,post⟩

/- Actual weak/strong failure counts can only hit the strong target capacity
when a change at an external neighbor destroys the weak row. The changed
socket goes from below the strong cutoff to at least the weak cutoff. -/
theorem row_loss_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (strong0 : rowWins A c x v)
    (weak1 : ¬rowWins A a y v) {cap : Nat}
    (hcap : isCapacity c (x v false) (x v true) cap) :
    (v = p ∧ ∃ n, needed (a.lower cap) (a.upper cap) (x v (!b)) = some n ∧
        y v b < n ∧ n ≤ x v b) ∨
    (v ≠ p ∧ (p,b) ∈ A.slots v ∧ x p b < c.guard ∧ a.guard ≤ y p b ∧
      failCount A a x v = cap ∧ failCount A c x v = cap ∧
      isCapacity a (x v false) (x v true) cap) := by
  have sole := row_gain_classification ra rc ord (singleSocket_symm one) weak1 strong0
  have target0 := (wins_iff_target _ _ _ _).1 strong0
  have dcle : failCount A c x v ≤ cap := (hcap _).1 target0
  have dac : failCount A a x v ≤ failCount A c x v := failures_antitone_cutoff ord.cutoff
  have pre := target_weaken_same ord ((hcap cap).2 (le_refl _))
  by_cases vp : v = p
  · subst p
    left
    have eq : failCount A a x v = failCount A a y v := own_failures_equal one
    have post : ¬ target a.quota a.lower a.upper cap (y v false) (y v true) := by
      intro h
      apply weak1
      apply (wins_iff_target _ _ _ _).2
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) h
    have ht := ra.ordered cap pre.1
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at post
      exact ⟨rfl,own_loss ht pre post⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at post
      rw [target_swap] at pre post
      exact ⟨rfl,own_loss ht pre post⟩
  · obtain h | ⟨_,hp,hnew,hold,_,_,_⟩ := sole
    · exact (vp h.1).elim
    right
    have xy : x v = y v := funext fun t => one v t (Or.inl vp)
    have nw := (wins_iff_target _ _ _ _).not.1 weak1
    have w0 := (wins_iff_target _ _ _ _).1 (rowWins_weaken ra ord strong0)
    rw [←xy] at nw
    let X : Fin N × Bool → Nat := fun w => x w.1 w.2
    let Y : Fin N × Bool → Nat := fun w => y w.1 w.2
    have away : ∀ w ∈ A.slots v, w ≠ (p,b) → Y w = X w := by
      rintro ⟨w,t⟩ _ h
      symm
      apply one
      by_cases ht : t = b
      · exact Or.inl (fun hw => h (Prod.ext hw ht))
      · exact Or.inr ht
    obtain ⟨_,_,_,add,_,_⟩ := guard_gain ra.lower_mono ra.upper_mono away nw w0
    change failCount A a y v = failCount A a x v + 1 at add
    have nc : cap < failCount A a y v := by
      by_contra! h
      exact nw (target_mono_count ra.lower_mono ra.upper_mono h pre)
    have deq : failCount A a x v = cap := by omega
    refine ⟨vp,hp,hold,hnew,deq,by omega,?_⟩
    intro d
    constructor
    · intro hd
      by_contra! hc
      apply nw
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) hd
    · intro hd
      exact target_mono_count ra.lower_mono ra.upper_mono hd pre

/- The exact-source optimization. A stronger next row with the identical
guard and sufficient capacity would already have won, contradicting exactness. -/
theorem capacity_discard {N : Nat} {A : Arena N} {c next : RowSpec}
    {x : Fin N → Bool → Nat} {v : Fin N} (same : c.guard = next.guard)
    (reg : Regular next) {d : Nat}
    (hc : failCount A c x v ≤ d) (hn : ¬ rowWins A next x v) :
    ¬ target next.quota next.lower next.upper d (x v false) (x v true) := by
  intro h
  apply hn
  apply (wins_iff_target _ _ _ _).2
  apply target_mono_count reg.lower_mono reg.upper_mono _ h
  simpa [failCount,same] using hc


end Lean2144209.Paired212

-- Source module: TransferRows
namespace Lean2144209.Transfer

/- Socket that reads the maximal input in the initial state; every guard
repair at this head must occur here. -/
def chosen (sel : Option Bool) (x : Bool → Nat) : Bool :=
  match sel with
  | some b => b
  | none => if x false < x true then true else false

theorem chosen_of_drop {sel : Option Bool} {x y : Bool → Nat} {b : Bool} {g : Nat}
    (one : ∀ t, t ≠ b → x t = y t) (before : g ≤ readGuard sel x)
    (after : readGuard sel y < g) : chosen sel x = b := by
  cases sel with
  | some t =>
    change t = b
    by_contra h
    have he := one t h
    change g ≤ x t at before
    change y t < g at after
    omega
  | none =>
    change g ≤ max (x false) (x true) at before
    change max (y false) (y true) < g at after
    rw [le_max_iff] at before
    rw [max_lt_iff] at after
    cases b with
    | false =>
      have he := one true (by decide)
      have h : ¬ x false < x true := by omega
      simp [chosen,h]
    | true =>
      have he := one false (by decide)
      have h : x false < x true := by omega
      simp [chosen,h]

/- Every actual external repair chooses precisely the deterministic frozen
selector at its head, including a within-group test of a maximum. -/
theorem external_repair_chosen {N : Nat} {A : Arena N} {c : RowSpec}
    (rc : Regular c) {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (vp : v ≠ p)
    (before : ¬rowWins A c x v) (after : rowWins A c y v) :
    chosen (A.selector v p) (x p) = b := by
  rw [wins_iff_target] at before after
  have eq : x v = y v := funext fun t => one v t (Or.inl vp)
  rw [←eq] at after
  let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
  let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
  have away : ∀ w ∈ A.arrows v, w ≠ p → X w = Y w := by
    intro w _ h
    have eq : x w = y w := funext fun t => one w t (Or.inl h)
    simp [X,Y,eq]
  obtain ⟨_,hx,hy,_,_,_⟩ := guard_gain rc.lower_mono rc.upper_mono away before after
  exact chosen_of_drop (fun t ht => one p t (Or.inr ht)) hx hy

def isOwn {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  d ≤ c.quota ∧ ¬ rowWins A c x v ∧ c.lower d ≤ max (x v false) (x v true)

def isGuard {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  1 ≤ d ∧ target c.quota c.lower c.upper (d-1) (x v false) (x v true)

def isHigh {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  c.guard ≤ min (x v false) (x v true) ∧ (isOwn A c x v ∨ isGuard A c x v)

theorem guard_high {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (rc : Regular c) (hg : isGuard A c x v) : isHigh A c x v := by
  have ht := hg.2
  have hcut := rc.above_guard _ ht.1
  exact ⟨le_min (hcut.trans ht.2.1) (hcut.trans ht.2.2.1),Or.inr hg⟩

theorem high_active {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (h : isHigh A c x v) (sel : Option Bool) : c.guard ≤ readGuard sel (x v) := by
  obtain ⟨hx,hy⟩ := le_min_iff.mp h.1
  cases sel with
  | none => exact le_trans hx (le_max_left _ _)
  | some b => cases b <;> assumption

/- All arrows with high heads are part of the initial set of failed guards. -/
theorem internal_outdegree_le {N : Nat} {A : Arena N} {c : RowSpec}
    {x : Fin N → Bool → Nat} {H : Finset (Fin N)}
    (hH : ∀ w ∈ H, isHigh A c x w) (v : Fin N) :
    ((A.arrows v) ∩ H).card ≤ failCount A c x v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hv,hh⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_filter.mpr ⟨hv,high_active (hH w hh) _⟩

/- Number of failed guard incidences from a source to rows outside H. -/
theorem external_failure_count {N : Nat} {A : Arena N} {c : RowSpec}
    {x : Fin N → Bool → Nat} {H : Finset (Fin N)}
    (hH : ∀ w ∈ H, isHigh A c x w) (v : Fin N) :
    (((A.arrows v).filter (fun w => c.guard ≤ readGuard (A.selector v w) (x w))) \ H).card =
    failCount A c x v - ((A.arrows v) ∩ H).card := by
  let F := (A.arrows v).filter (fun w => c.guard ≤ readGuard (A.selector v w) (x w))
  change (F \ H).card = F.card - _
  have h : F ∩ H = A.arrows v ∩ H := by
    ext w
    simp only [F,Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,high_active (hH w h.2) _⟩,h.2⟩⟩
  rw [Finset.card_sdiff, Finset.inter_comm H F, h]

/- Every guard arrow in the set below charges one socket, so the number
of distinct charged sockets at the same head is bounded by its number
of incoming guard-source arrows and by two. -/
theorem charged_sockets_le {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat)
    (G : Finset (Fin N)) (p : Fin N) :
    let incoming := G.filter (fun v => p ∈ A.arrows v)
    let active := incoming.image (fun v => chosen (A.selector v p) (x p))
    active.card ≤ min 2 incoming.card := by
  dsimp only
  apply le_min
  · have bound := Finset.card_le_card (Finset.subset_univ ((G.filter (fun v => p ∈ A.arrows v)).image
       (fun v => chosen (A.selector v p) (x p))))
    have two : (Finset.univ : Finset Bool).card = 2 := by decide
    simpa only [two] using bound
  · exact Finset.card_image_le

/- Fixing a single physical socket partitions all possible rising flips into
its own promotions and the decreasing-guard charge. Each charge in the
second alternative comes from the actual set of incoming guard sources. -/
theorem locate_rise {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    let a := recipe i; let c := recipe j
    (isOwn A c x p ∧
      ∃ n, needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n ∧
        x p b < n ∧ n ≤ y p b) ∨
    (∃ v, isGuard A c x v ∧ p ∈ A.arrows v ∧ chosen (A.selector v p) (x p) = b ∧
      a.guard ≤ x p b ∧ y p b < c.guard) := by
  dsimp only
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have w0 : ¬rowWins A (recipe i) x v :=
    fun h => before.not_ge (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  have sn : ¬rowWins A (recipe j) x v := fun h => w0 (rowWins_weaken ra ord h)
  obtain h | h := row_gain_classification ra rc ord one w0 hv
  · rcases h with ⟨rfl,hd,hm,hn⟩
    refine Or.inl ⟨⟨hd,sn,?_⟩,hn⟩
    cases b with
    | false => exact hm.trans (le_max_right _ _)
    | true => exact hm.trans (le_max_left _ _)
  · rcases h with ⟨vp,mem,hx,hy,hd,_,ht⟩
    exact Or.inr ⟨v,⟨hd,ht⟩,mem,external_repair_chosen rc one vp sn hv,hx,hy⟩

end Lean2144209.Transfer

-- Source module: TransferCover
namespace Lean2144209.Transfer
open scoped BigOperators Classical

def lowSide {N : Nat} (x : Fin N → Bool → Nat) (v : Fin N) (g : Nat) : Bool :=
  if x v false < g then false else true

theorem needed_lower {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ n := by
  unfold needed at h
  split at h
  · exact le_of_eq (Option.some.inj h)
  · split at h
    · exact htu.trans_eq (Option.some.inj h)
    · contradiction

theorem needed_mate {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ m := by
  unfold needed at h
  split at h
  · exact htu.trans (by assumption)
  · split at h
    · assumption
    · contradiction

theorem only_low_socket {N : Nat} {A : Arena N} {c : RowSpec} (rc : Regular c)
    {x : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (own : isOwn A c x p) (low : ¬ isHigh A c x p) {n : Nat}
    (req : needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n) :
    b = lowSide x p c.guard ∧ x p b < c.guard ∧ c.lower (failCount A c x p) ≤ n := by
  have hd := own.1
  have ord := rc.ordered _ hd
  have lb := needed_lower ord req
  have ma := (rc.above_guard _ hd).trans (needed_mate ord req)
  have below : ¬ c.guard ≤ min (x p false) (x p true) := fun h => low ⟨h,Or.inl own⟩
  have lo : x p b < c.guard := by
    cases b <;> simp only [Bool.not_false,Bool.not_true] at ma <;> rw [le_min_iff] at below <;> omega
  refine ⟨?_,lo,lb⟩
  cases b with
  | false => simp [lowSide,lo]
  | true =>
    have h : ¬x p false < c.guard := by simpa using Nat.not_lt_of_ge ma
    simp [lowSide,h]

theorem chosen_value (s : Option Bool) (x : Bool → Nat) :
    x (chosen s x) = readGuard s x := by
  cases s with
  | some => rfl
  | none =>
    by_cases h : x false < x true
    · simp [chosen,readGuard,h,max_eq_right h.le]
    · simp [chosen,readGuard,h,max_eq_left (Nat.le_of_not_gt h)]

/- A leaf coordinate, tagged by its unique containing socket. -/
def lifted {I : Type*} {N : Nat} (s : Fin N × Bool) (T : Finset I) : Finset ((Fin N × Bool) × I) :=
  T.map ⟨fun k => (s,k), fun _ _ e => congrArg Prod.snd e⟩

theorem mem_lifted {I : Type*} {N : Nat} {s : Fin N × Bool} {T : Finset I} {u : I} (h : u ∈ T) :
    (s,u) ∈ lifted s T := Finset.mem_map.mpr ⟨u,h,rfl⟩

section
variable {N k : Nat} {I : Type*} [Fintype I] [DecidableEq I]
variable (A : Arena N) (R : Fin k → RowSpec) (x : Fin N → Bool → Nat)
variable (future : (Fin N × Bool) → I → Fin N → Bool → Nat)
variable (i j : Fin k)

/- All actual rising parent coordinates in the direct product presentation. -/
noncomputable def parentRises : Finset ((Fin N × Bool) × I) :=
  Finset.univ.filter fun s => j.val+1 ≤ gateRank A R (future s.1 s.2)

noncomputable def lowCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter fun p => isOwn A c x p ∧ ¬ isHigh A c x p

noncomputable def highCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isHigh A c x)

noncomputable def guardCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isGuard A c x)

noncomputable def downLeaf (a c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  Finset.univ.filter fun u => a.guard ≤ x p b ∧ future (p,b) u p b < c.guard

noncomputable def lowLeaf (c : RowSpec) (p : Fin N) : Finset I :=
  let b := lowSide x p c.guard
  Finset.univ.filter fun u => x p b < c.guard ∧
    c.lower (failCount A c x p) ≤ future (p,b) u p b

noncomputable def ownLeaf (c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  let d := failCount A c x p
  Finset.univ.filter fun u => isOwn A c x p ∧
    ∃ n, needed (c.lower d) (c.upper d) (x p (!b)) = some n ∧
      x p b < n ∧ n ≤ future (p,b) u p b

noncomputable def hitSockets (c : RowSpec) (p : Fin N) : Finset Bool :=
  ((guardCandidates A x c).filter (fun v => p ∈ A.arrows v)).image
    (fun v => chosen (A.selector v p) (x p))

noncomputable def externalHeads (c : RowSpec) (v : Fin N) : Finset (Fin N) :=
  ((A.arrows v).filter fun w => c.guard ≤ readGuard (A.selector v w) (x w)) \ highCandidates A x c

/- Set containment underlying all high/low/guard incidence accounting. One
family per low row; at most two target and hit sockets per high row; remaining
falls grouped by their guard source, one socket per failed external arrow. -/
theorem gain_cover
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1) :
    let a := R i; let c := R j
    let L := lowCandidates A x c; let H := highCandidates A x c; let G := guardCandidates A x c
    parentRises A R future j ⊆
      (L.biUnion fun p => lifted (p,lowSide x p c.guard) (lowLeaf A x future c p)) ∪
      (H.biUnion fun p =>
        ((Finset.univ : Finset Bool).biUnion fun b => lifted (p,b) (ownLeaf A x future c p b)) ∪
        ((hitSockets A x c p).biUnion fun b => lifted (p,b) (downLeaf x future a c p b))) ∪
      (G.biUnion fun v => (externalHeads A x c v).biUnion fun p =>
        let b := chosen (A.selector v p) (x p)
        lifted (p,b) (downLeaf x future a c p b)) := by
  dsimp only
  rintro ⟨⟨p,b⟩,u⟩ hu
  have after := (Finset.mem_filter.mp hu).2
  rcases locate_rise ra rc ord hnest (one p b u) start after with own | guard
  · rcases own with ⟨hp,n,hn,old,newR⟩
    apply Finset.mem_union.mpr
    left
    by_cases hh : isHigh A (R j) x p
    · apply Finset.mem_union.mpr; right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
          mem_lifted (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,n,hn,old,newR⟩)⟩))⟩
    · obtain ⟨be,bl,ltg⟩ := only_low_socket rc hp hh hn
      apply Finset.mem_union.mpr; left
      refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hh⟩,?_⟩
      rw [←be]
      apply mem_lifted
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [←be] using bl, by simpa [←be] using ltg.trans newR⟩
  · rcases guard with ⟨v,hg,arc,sel,old,newR⟩
    have gg : v ∈ guardCandidates A x (R j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    have dmem : u ∈ downLeaf x future (R i) (R j) p b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,old,newR⟩
    by_cases hh : p ∈ highCandidates A x (R j)
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hh,Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨b,?_,mem_lifted dmem⟩))⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨gg,arc⟩,sel⟩
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨v,gg, Finset.mem_biUnion.mpr ⟨p,?_,?_⟩⟩
      · apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨arc,?_⟩,hh⟩
        rw [← chosen_value,sel]
        exact ord.cutoff.trans old
      · rw [sel]
        exact mem_lifted dmem

/- Count the three families without requiring disjointness between charges. -/
theorem gain_card
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1) :
    let a := R i; let c := R j
    (parentRises A R future j).card ≤
      (∑ p ∈ lowCandidates A x c, (lowLeaf A x future c p).card) +
      (∑ p ∈ highCandidates A x c,
        ((∑ b : Bool, (ownLeaf A x future c p b).card) +
        (∑ b ∈ hitSockets A x c p, (downLeaf x future a c p b).card))) +
      ∑ v ∈ guardCandidates A x c, ∑ p ∈ externalHeads A x c v,
        (downLeaf x future a c p (chosen (A.selector v p) (x p))).card := by
  dsimp only
  have subset := gain_cover A R x future i j one ra rc ord hnest start
  apply (Finset.card_le_card subset).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · exact Finset.card_biUnion_le.trans (by simp [lifted])
    · apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro p _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add <;> exact Finset.card_biUnion_le.trans (by simp [lifted])
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v _
    exact Finset.card_biUnion_le.trans (by simp [lifted])

end
end Lean2144209.Transfer

-- Source module: Paired144Cover
namespace Lean2144209.Paired212
open Transfer
open scoped Classical BigOperators

def isOwn {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  d ≤ c.quota ∧ ¬ rowWins A c x v ∧ c.lower d ≤ max (x v false) (x v true)

def isGuard {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  1 ≤ d ∧ target c.quota c.lower c.upper (d-1) (x v false) (x v true)

def isHigh {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  c.guard ≤ min (x v false) (x v true) ∧ (isOwn A c x v ∨ isGuard A c x v)

theorem guard_high {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (rc : Regular c) (hg : isGuard A c x v) : isHigh A c x v := by
  have ht := hg.2
  have hcut := rc.above_guard _ ht.1
  exact ⟨le_min (hcut.trans ht.2.1) (hcut.trans ht.2.2.1),Or.inr hg⟩

theorem locate_rise {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    let a := recipe i; let c := recipe j
    (isOwn A c x p ∧
      ∃ n, needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n ∧
        x p b < n ∧ n ≤ y p b) ∨
    (∃ v, isGuard A c x v ∧ (p,b) ∈ A.slots v ∧
      a.guard ≤ x p b ∧ y p b < c.guard) := by
  dsimp only
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have w0 : ¬rowWins A (recipe i) x v :=
    fun h => before.not_ge (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  have sn : ¬rowWins A (recipe j) x v := fun h => w0 (rowWins_weaken ra ord h)
  obtain h | h := row_gain_classification ra rc ord one w0 hv
  · rcases h with ⟨rfl,hd,hm,hn⟩
    refine Or.inl ⟨⟨hd,sn,?_⟩,hn⟩
    cases b with
    | false => exact hm.trans (le_max_right _ _)
    | true => exact hm.trans (le_max_left _ _)
  · rcases h with ⟨vp,mem,hx,hy,hd,_,ht⟩
    exact Or.inr ⟨v,⟨hd,ht⟩,mem,hx,hy⟩

def lowSide {N : Nat} (x : Fin N → Bool → Nat) (v : Fin N) (g : Nat) : Bool :=
  if x v false < g then false else true

theorem needed_lower {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ n := by
  unfold needed at h
  split at h
  · exact le_of_eq (Option.some.inj h)
  · split at h
    · exact htu.trans_eq (Option.some.inj h)
    · contradiction

theorem needed_mate {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ m := by
  unfold needed at h
  split at h
  · exact htu.trans (by assumption)
  · split at h
    · assumption
    · contradiction

theorem only_low_socket {N : Nat} {A : Arena N} {c : RowSpec} (rc : Regular c)
    {x : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (own : isOwn A c x p) (low : ¬ isHigh A c x p) {n : Nat}
    (req : needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n) :
    b = lowSide x p c.guard ∧ x p b < c.guard ∧ c.lower (failCount A c x p) ≤ n := by
  have hd := own.1
  have ord := rc.ordered _ hd
  have lb := needed_lower ord req
  have ma := (rc.above_guard _ hd).trans (needed_mate ord req)
  have below : ¬ c.guard ≤ min (x p false) (x p true) := fun h => low ⟨h,Or.inl own⟩
  have lo : x p b < c.guard := by
    cases b <;> simp only [Bool.not_false,Bool.not_true] at ma <;> rw [le_min_iff] at below <;> omega
  refine ⟨?_,lo,lb⟩
  cases b with
  | false => simp [lowSide,lo]
  | true =>
    have h : ¬x p false < c.guard := by simpa using Nat.not_lt_of_ge ma
    simp [lowSide,h]

/- A leaf coordinate, tagged by its unique containing socket. -/
def lifted {I : Type*} {N : Nat} (s : Fin N × Bool) (T : Finset I) : Finset ((Fin N × Bool) × I) :=
  T.map ⟨fun k => (s,k), fun _ _ e => congrArg Prod.snd e⟩

theorem mem_lifted {I : Type*} {N : Nat} {s : Fin N × Bool} {T : Finset I} {u : I} (h : u ∈ T) :
    (s,u) ∈ lifted s T := Finset.mem_map.mpr ⟨u,h,rfl⟩

section
variable {N k : Nat} {I : Type*} [Fintype I] [DecidableEq I]
variable (A : Arena N) (R : Fin k → RowSpec) (x : Fin N → Bool → Nat)
variable (future : (Fin N × Bool) → I → Fin N → Bool → Nat)
variable (i j : Fin k)
variable (paid : Fin N → Finset (Fin N × Bool))

/- All actual rising parent coordinates in the direct product presentation. -/
noncomputable def parentRises : Finset ((Fin N × Bool) × I) :=
  Finset.univ.filter fun s => j.val+1 ≤ gateRank A R (future s.1 s.2)

noncomputable def lowCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter fun p => isOwn A c x p ∧ ¬ isHigh A c x p

noncomputable def highCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isHigh A c x)

noncomputable def guardCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isGuard A c x)

noncomputable def downLeaf (a c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  Finset.univ.filter fun u => a.guard ≤ x p b ∧ future (p,b) u p b < c.guard

noncomputable def lowLeaf (c : RowSpec) (p : Fin N) : Finset I :=
  let b := lowSide x p c.guard
  Finset.univ.filter fun u => x p b < c.guard ∧
    c.lower (failCount A c x p) ≤ future (p,b) u p b

noncomputable def ownLeaf (c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  let d := failCount A c x p
  Finset.univ.filter fun u => isOwn A c x p ∧
    ∃ n, needed (c.lower d) (c.upper d) (x p (!b)) = some n ∧
      x p b < n ∧ n ≤ future (p,b) u p b

/- Distinct sockets already charged at this high head. -/
noncomputable def hitSockets (c : RowSpec) (p : Fin N) : Finset Bool :=
  Finset.univ.filter fun b => ∃ v ∈ guardCandidates A x c, (p,b) ∈ paid v

def failedSlots (c : RowSpec) (v : Fin N) : Finset (Fin N × Bool) :=
  (A.slots v).filter fun p => c.guard ≤ x p.1 p.2

def residual (c : RowSpec) (v : Fin N) : Finset (Fin N × Bool) :=
  failedSlots A x c v \ paid v

/- Set containment underlying all high/low/guard incidence accounting. One
family per low row; at most two target and hit sockets per high row; remaining
falls grouped by their guard source, one socket per failed external arrow. -/
theorem gain_cover
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1)
    (isHighHead : ∀ v, ∀ p ∈ paid v, p.1 ∈ highCandidates A x (R j)) :
    let a := R i; let c := R j
    let L := lowCandidates A x c; let H := highCandidates A x c; let G := guardCandidates A x c
    parentRises A R future j ⊆
      (L.biUnion fun p => lifted (p,lowSide x p c.guard) (lowLeaf A x future c p)) ∪
      (H.biUnion fun p =>
        ((Finset.univ : Finset Bool).biUnion fun b => lifted (p,b) (ownLeaf A x future c p b)) ∪
        ((hitSockets A x paid c p).biUnion fun b => lifted (p,b) (downLeaf x future a c p b))) ∪
      (G.biUnion fun v => (residual A x paid c v).biUnion fun p =>
        lifted p (downLeaf x future a c p.1 p.2)) := by
  dsimp only
  rintro ⟨⟨p,b⟩,u⟩ hu
  have after := (Finset.mem_filter.mp hu).2
  rcases locate_rise ra rc ord hnest (one p b u) start after with own | guard
  · rcases own with ⟨hp,n,hn,old,newR⟩
    apply Finset.mem_union.mpr
    left
    by_cases hh : isHigh A (R j) x p
    · apply Finset.mem_union.mpr; right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
          mem_lifted (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,n,hn,old,newR⟩)⟩))⟩
    · obtain ⟨be,bl,ltg⟩ := only_low_socket rc hp hh hn
      apply Finset.mem_union.mpr; left
      refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hh⟩,?_⟩
      rw [←be]
      apply mem_lifted
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [←be] using bl, by simpa [←be] using ltg.trans newR⟩
  · rcases guard with ⟨v,hg,mem,old,newR⟩
    have gg : v ∈ guardCandidates A x (R j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    have dmem : u ∈ downLeaf x future (R i) (R j) p b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,old,newR⟩
    by_cases hh : (p,b) ∈ paid v
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨p,isHighHead v (p,b) hh,Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨b,?_,mem_lifted dmem⟩))⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,gg,hh⟩
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨v,gg, Finset.mem_biUnion.mpr ⟨(p,b),?_,mem_lifted dmem⟩⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem,ord.cutoff.trans old⟩,hh⟩

/- Count the three families without requiring disjointness between charges. -/
theorem gain_card
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1)
    (isHighHead : ∀ v, ∀ p ∈ paid v, p.1 ∈ highCandidates A x (R j)) :
    let a := R i; let c := R j
    (parentRises A R future j).card ≤
      (∑ p ∈ lowCandidates A x c, (lowLeaf A x future c p).card) +
      (∑ p ∈ highCandidates A x c,
        ((∑ b : Bool, (ownLeaf A x future c p b).card) +
        (∑ b ∈ hitSockets A x paid c p, (downLeaf x future a c p b).card))) +
      ∑ v ∈ guardCandidates A x c, ∑ p ∈ residual A x paid c v,
        (downLeaf x future a c p.1 p.2).card := by
  dsimp only
  have subset := gain_cover A R x future i j paid one ra rc ord hnest start isHighHead
  apply (Finset.card_le_card subset).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · exact Finset.card_biUnion_le.trans (by simp [lifted])
    · apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro p _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add <;> exact Finset.card_biUnion_le.trans (by simp [lifted])
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v _
    exact Finset.card_biUnion_le.trans (by simp [lifted])

end

end Lean2144209.Paired212

-- Source module: TransferLossGeometry
namespace Lean2144209.Transfer

/- All sockets from which a particular guard can take a value. A maximum gate
reads both sockets while a one-sided gate only reads its specified socket. -/
def canRead (sel : Option Bool) (b : Bool) : Prop := sel = none ∨ sel = some b

instance (sel : Option Bool) (b : Bool) : Decidable (canRead sel b) :=
  inferInstanceAs (Decidable (sel = none ∨ sel = some b))

def guardSockets {N : Nat} (A : Arena N) (v : Fin N) : Finset (Fin N × Bool) :=
  ((A.arrows v) ×ˢ Finset.univ).filter (fun s => canRead (A.selector v s.1) s.2)

@[simp] theorem mem_guardSockets {N : Nat} {A : Arena N} {v p : Fin N} {b : Bool} :
    (p,b) ∈ guardSockets A v ↔ p ∈ A.arrows v ∧ canRead (A.selector v p) b := by
  simp [guardSockets]

/- A socket attaining the observed guard value, also in the case of a tie. -/
def witnessSide (sel : Option Bool) (r : Bool → Nat) : Bool :=
  match sel with
  | some b => b
  | none => decide (r false ≤ r true)

theorem witnessSide_canRead (sel : Option Bool) (r : Bool → Nat) :
    canRead sel (witnessSide sel r) := by cases sel <;> simp [witnessSide,canRead]

theorem witnessSide_eq (sel : Option Bool) (r : Bool → Nat) :
    r (witnessSide sel r) = readGuard sel r := by
  cases sel with
  | some b => rfl
  | none =>
    by_cases h : r false ≤ r true
    · simp [witnessSide,readGuard,h]
    · simp [witnessSide,readGuard,h,max_eq_left (Nat.le_of_not_ge h)]

/- Eligible external sockets are those whose original value is strictly
below the strong threshold. Every failed guard removes at least one socket. -/
def coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) : Finset (Fin N × Bool) :=
  (guardSockets A v).filter (fun p => x p.1 p.2 < s.guard)

theorem card_coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    (coldSockets A s x v).card + failCount A s x v ≤ (guardSockets A v).card := by
  classical
  let hot := (guardSockets A v).filter fun p => ¬x p.1 p.2 < s.guard
  have inj : failCount A s x v ≤ hot.card := by
    let f (w : Fin N) := (w, witnessSide (A.selector v w) (x w))
    unfold failCount
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hv,ha⟩
      refine Finset.mem_filter.mpr ⟨mem_guardSockets.mpr ⟨hv,witnessSide_canRead _ _⟩,?_⟩
      change ¬x w (witnessSide (A.selector v w) (x w)) < s.guard
      rw [witnessSide_eq (A.selector v w) (x w)]
      exact Nat.not_lt.mpr ha
    · intro p _ w _ eq
      exact congrArg Prod.fst eq
  have exactCount : (coldSockets A s x v).card + hot.card = (guardSockets A v).card :=
    Finset.card_filter_add_card_filter_not _
  omega

end Lean2144209.Transfer

-- Source module: Growth
/-! Recursive paired gates, block amplification, and a concrete AND restriction. -/

namespace Lean2144209

abbrev RowPath (N d : Nat) := Fin d → Fin N
abbrev SidePath (d : Nat) := Fin d → Bool
abbrev Coord (N d : Nat) := RowPath N d × SidePath d

/- Reindexing from the product used by one-step transfer to the actual tree coordinates. -/
def coordSuccEquiv {N d : Nat} : Coord N (d+1) ≃ (Fin N × Bool) × Coord N d where
  toFun p := ((p.1 0,p.2 0),(Fin.tail p.1,Fin.tail p.2))
  invFun p := (Fin.cons p.1.1 p.2.1,Fin.cons p.1.2 p.2.2)
  left_inv p := by obtain ⟨u,b⟩ := p; simp
  right_inv p := by obtain ⟨⟨v,s⟩,u,b⟩ := p; simp

def childInput {N d : Nat} (x : Coord N (d+1) → Bool) (v : Fin N) (b : Bool)
    (p : Coord N d) : Bool := x (Fin.cons v p.1,Fin.cons b p.2)

/- The empty path is the address of the unique bit at the bottom. -/
def emptyPath {α : Type} : Fin 0 → α := Fin.elim0

noncomputable def rankAt {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec) :
    (d : Nat) → (Coord N d → Bool) → Nat
  | 0, x => if x (emptyPath, emptyPath) then k else 0
  | d+1, x => gateRank a (recipes d) fun v b =>
      rankAt a recipes d fun p => x (Fin.cons v p.1, Fin.cons b p.2)

noncomputable def stageFunction {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (d : Nat) (x : Coord N d → Bool) : Bool :=
  decide (0 < rankAt a recipes d x)

theorem rankAt_le {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (d : Nat) (x : Coord N d → Bool) : rankAt a recipes d x ≤ k := by
  cases d with
  | zero => simp [rankAt]; split <;> omega
  | succ d => exact gateRank_le _ _ _

theorem rankAt_zero {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (d : Nat) :
    rankAt a recipes d (fun _ => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [rankAt,ih]
    exact gateRank_zero a _ (ok d)

/- Retain a single row at each depth, varying its socket paths independently. -/
def slice {N d : Nat} (w : RowPath N d) (z : SidePath d → Bool) (p : Coord N d) : Bool :=
  if p.1 = w then z p.2 else false

theorem cons_eq_path_iff {α : Type} {d : Nat} (a : α) (p : Fin d → α)
    (w : Fin (d+1) → α) :
    Fin.cons a p = w ↔ a = w 0 ∧ p = Fin.tail w := by
  calc
    _ ↔ Fin.cons a p = Fin.cons (w 0) (Fin.tail w) := by rw [Fin.cons_self_tail]
    _ ↔ _ := Fin.cons_inj

theorem rankAt_slice {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (hk : 0 < k)
    (d : Nat) (w : RowPath N d) (z : SidePath d → Bool) :
    rankAt a recipes d (slice w z) = if ∀ b, z b = true then k else 0 := by
  classical
  induction d with
  | zero =>
    have all : (∀ b, z b = true) ↔ z emptyPath = true :=
      ⟨fun h => h _, fun h b => by simpa [Subsingleton.elim b emptyPath] using h⟩
    have ew : (emptyPath : RowPath N 0) = w := Subsingleton.elim _ _
    simp [rankAt,slice,ew,all]
  | succ d ih =>
    let t := fun b : Bool => if ∀ p, z (Fin.cons b p) = true then k else 0
    have table : (fun v b => rankAt a recipes d fun p : Coord N d =>
        slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
        fun v b => if v = w 0 then t b else 0 := by
      funext v b
      by_cases hv : v = w 0
      · have child : (fun p : Coord N d => slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
            slice (Fin.tail w) (fun p => z (Fin.cons b p)) := by
          funext p
          simp [slice,cons_eq_path_iff,hv]
        rw [child, ih]
        simp [hv,t]
      · have child : (fun p : Coord N d => slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
            fun _ => false := by
          funext p
          simp [slice,cons_eq_path_iff,hv]
        rw [child,rankAt_zero a recipes ok]
        simp [hv]
    have th (b : Bool) : t b = 0 ∨ t b = k := by
      dsimp [t]
      split <;> simp
    have tk (b : Bool) : t b = k ↔ ∀ p, z (Fin.cons b p) = true := by
      simp [t, Ne.symm (Nat.ne_of_gt hk)]
    have all : (t false = k ∧ t true = k) ↔ ∀ b, z b = true := by
      rw [tk,tk,Fin.forall_fin_succ_pi]
      exact ⟨fun h b => by cases b <;> first | exact h.1 | exact h.2,
        fun h => ⟨h false,h true⟩⟩
    rw [rankAt,table,gateRank_isolated _ _ (ok d) hk _ t th]
    simp only [all]

def flip {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I) (i : I) : Bool :=
  if i ∈ B then !(x i) else x i

theorem childInput_flip_singleton {N d : Nat} (x : Coord N (d+1) → Bool)
    (v w : Fin N) (b c : Bool) (p : Coord N d) :
    childInput (flip x {(Fin.cons w p.1, Fin.cons c p.2)}) v b =
      if v = w ∧ b = c then flip (childInput x v b) {p} else childInput x v b := by
  classical
  funext q
  obtain ⟨ur,us⟩ := q
  obtain ⟨wr,ws⟩ := p
  by_cases hv : v = w <;> by_cases hb : b = c <;>
    simp [childInput,flip,hv,hb,Fin.cons_inj,Prod.mk.injEq]

def sensitivityAt {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Nat :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : Nat := by
  classical
  exact Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Nat := by
  classical
  exact Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x) then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : Nat := by
  classical
  exact Finset.univ.sup (blockSensitivityAt f)

def rowBlock {N d : Nat} (w : RowPath N d) : Finset (Coord N d) :=
  Finset.univ.map ⟨fun b => (w,b), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_rowBlock {N d : Nat} (w : RowPath N d) (p : Coord N d) :
    p ∈ rowBlock w ↔ p.1 = w := by
  obtain ⟨u,b⟩ := p
  change (u,b) ∈ Finset.map _ Finset.univ ↔ u = w
  constructor
  · intro h
    obtain ⟨t, _, he⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst he).symm
  · rintro rfl
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩

theorem card_rowBlock {N d : Nat} (w : RowPath N d) : (rowBlock w).card = 2 ^ d := by
  simp [rowBlock, SidePath]

theorem rowBlock_ne {N d : Nat} {v w : RowPath N d} (hn : v ≠ w) :
    Disjoint (rowBlock v) (rowBlock w) := by
  refine Finset.disjoint_left.mpr fun p hv hw => hn ?_
  exact ((mem_rowBlock _ _).mp hv).symm.trans ((mem_rowBlock _ _).mp hw)

theorem rowBlock_injective {N d : Nat} : Function.Injective (@rowBlock N d) := by
  intro v w h
  let b : SidePath d := fun _ => false
  have hm : (v,b) ∈ rowBlock v := (mem_rowBlock _ _).mpr rfl
  exact (mem_rowBlock _ _).mp (h ▸ hm)

theorem stageFunction_zero {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (d : Nat) :
    stageFunction a recipes d (fun _ => false) = false := by
  simp [stageFunction,rankAt_zero a recipes ok]

theorem flip_zero_rowBlock {N d : Nat} (w : RowPath N d) :
    flip (fun _ => false) (rowBlock w) = slice w (fun _ => true) := by
  funext p
  simp [flip,slice]

theorem stageFunction_blockSensitivityAt {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (d : Nat) :
    N ^ d ≤ blockSensitivityAt (stageFunction a recipes d) (fun _ => false) := by
  classical
  let blocks := (Finset.univ : Finset (RowPath N d)).image rowBlock
  have hcard : blocks.card = N ^ d := by
    simp [blocks,Finset.card_image_of_injective _ rowBlock_injective,RowPath]
  have disj : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B := by
    rintro A hA B hB hab
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    exact rowBlock_ne fun e => hab (congrArg _ e)
  have sensitive : ∀ B ∈ blocks, B.Nonempty ∧
      stageFunction a recipes d (flip (fun _ => false) B) ≠
        stageFunction a recipes d (fun _ => false) := by
    intro B hB
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨⟨(w, fun _ => false), (mem_rowBlock _ _).mpr rfl⟩, ?_⟩
    simp [flip_zero_rowBlock,stageFunction,rankAt_slice a recipes ok hk,hk,rankAt_zero a recipes ok]
  let score (S : Finset (Finset (Coord N d))) := if
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ stageFunction a recipes d (flip (fun _ => false) B) ≠
          stageFunction a recipes d (fun _ => false)) then S.card else 0
  have hscore : score blocks = blocks.card := if_pos ⟨disj,sensitive⟩
  calc
    N^d = blocks.card := hcard.symm
    _ = score blocks := hscore.symm
    _ ≤ Finset.univ.sup score := Finset.le_sup (f := score) (Finset.mem_univ blocks)
    _ ≤ blockSensitivityAt (stageFunction a recipes d) (fun _ => false) := by
      unfold blockSensitivityAt
      apply Finset.sup_mono_fun
      intro S _
      dsimp only [score]
      split_ifs <;> simp_all

theorem stageFunction_blockSensitivity {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (d : Nat) :
    N ^ d ≤ blockSensitivity (stageFunction a recipes d) :=
  (stageFunction_blockSensitivityAt a recipes ok hk d).trans
    (Finset.le_sup (s := Finset.univ) (Finset.mem_univ (fun _ => false)))

theorem flip_on_slice {N d : Nat} (w : RowPath N d) (b : SidePath d) :
    flip (slice w (fun _ => true)) {(w,b)} = slice w (fun c => decide (c ≠ b)) := by
  funext p
  obtain ⟨v,c⟩ := p
  by_cases hv : v = w <;> by_cases hc : c = b <;> simp [flip,slice,hv,hc]

theorem stageFunction_sensitivity {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (hn : 0 < N) (d : Nat) :
    2 ^ d ≤ sensitivity (stageFunction a recipes d) := by
  classical
  let w : RowPath N d := fun _ => ⟨0,hn⟩
  let x := slice w (fun _ => true)
  have hacc : stageFunction a recipes d x = true := by
    simp [x,stageFunction,rankAt_slice a recipes ok hk,hk]
  have hsub : rowBlock w ⊆ Finset.univ.filter
      (fun i => stageFunction a recipes d (flip x {i}) ≠ stageFunction a recipes d x) := by
    rintro ⟨v,b⟩ hp
    obtain rfl : v = w := (mem_rowBlock _ _).mp hp
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hacc]
    change stageFunction a recipes d (flip (slice w (fun _ => true)) {(w,b)}) ≠ true
    rw [flip_on_slice]
    simp [stageFunction,rankAt_slice a recipes ok hk]
  calc
    2^d = (rowBlock w).card := (card_rowBlock w).symm
    _ ≤ sensitivityAt (stageFunction a recipes d) x := Finset.card_le_card hsub
    _ ≤ sensitivity (stageFunction a recipes d) :=
      Finset.le_sup (s := Finset.univ) (Finset.mem_univ x)


theorem stageFunction_sensitivity_unbounded {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (hn : 0 < N) (m : Nat) :
    m < sensitivity (stageFunction a recipes m) :=
  m.lt_two_pow_self.trans_le (stageFunction_sensitivity a recipes ok hk hn m)

end Lean2144209

-- Source module: Profile
namespace Lean2144209

open scoped Classical

/- Coordinates whose flip takes an input into the indicated rank interval. -/
noncomputable def rising {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) (j : ℕ) : Finset I :=
  Finset.univ.filter fun c => j + 1 ≤ rank (flip x {c})

noncomputable def falling {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) (i : ℕ) : Finset I :=
  Finset.univ.filter fun c => rank (flip x {c}) < i + 1

/- All profile indices are zero-based; the rank of an input is shifted by one
so that rank zero is the inactive input and level i corresponds to rank i+1. -/
def BoundsProfile {I : Type} [Fintype I] (k : ℕ) (rank : (I → Bool) → ℕ)
    (up down : ℕ → ℕ → ℕ) : Prop :=
  (∀ x i j, i ≤ j → j < k → rank x < i + 1 → (rising rank x j).card ≤ up i j) ∧
  (∀ x i j, i ≤ j → j < k → rank x = j + 1 → (falling rank x i).card ≤ down i j)

theorem rising_antitone {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) {c j : ℕ} (hc : c ≤ j) :
    rising rank x j ⊆ rising rank x c := by
  intro p hp
  simp only [rising, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem falling_monotone {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) {i a : ℕ} (ha : i ≤ a) :
    falling rank x i ⊆ falling rank x a := by
  intro p hp
  simp only [falling, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem BoundsProfile.mono {I : Type} [Fintype I] {k : ℕ} {rank : (I → Bool) → ℕ}
    {up down up' down' : ℕ → ℕ → ℕ} (H : BoundsProfile k rank up down)
    (hU : ∀ i j, i ≤ j → j < k → up i j ≤ up' i j)
    (hD : ∀ i j, i ≤ j → j < k → down i j ≤ down' i j) :
    BoundsProfile k rank up' down' :=
  ⟨fun x i j hij hj hx => (H.1 x i j hij hj hx).trans (hU i j hij hj),
    fun x i j hij hj hx => (H.2 x i j hij hj hx).trans (hD i j hij hj)⟩

theorem BoundsProfile.up_of_interval {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a c j : ℕ}
    (hia : i ≤ a) (hac : a ≤ c) (hcj : c ≤ j) (hj : j < k)
    (hx : rank x < i + 1) : (rising rank x j).card ≤ up a c :=
  (Finset.card_le_card (rising_antitone rank x hcj)).trans
    (H.1 x a c hac (hcj.trans_lt hj) (by omega))

theorem BoundsProfile.down_of_interval {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a j : ℕ}
    (hia : i ≤ a) (haj : a ≤ j) (hj : j < k) (hx : rank x = j + 1) :
    (falling rank x i).card ≤ down a j :=
  (Finset.card_le_card (falling_monotone rank x hia)).trans
    (H.2 x a j haj hj hx)

/- A non-exact downward crossing can use any envelope above the exact loss bounds. -/
theorem BoundsProfile.down_of_envelope {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a c v : ℕ}
    (hia : i ≤ a) (hac : a ≤ c) (hcv : c + 1 ≤ rank x) (hv : rank x ≤ k)
    (hBound : ∀ t, c ≤ t → t < k → down a t ≤ v) :
    (falling rank x i).card ≤ v := by
  let j := rank x - 1
  have hcj : c ≤ j := by dsimp [j]; omega
  have hj : j < k := by dsimp [j]; omega
  have hEq : rank x = j + 1 := by dsimp [j]; omega
  exact (H.down_of_interval x hia (hac.trans hcj) hj hEq).trans (hBound j hcj hj)

theorem BoundsProfile.of_base {N k : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    {up down : ℕ → ℕ → ℕ}
    (hu : ∀ i j, i ≤ j → j < k → 1 ≤ up i j)
    (hd : ∀ i, i < k → 1 ≤ down i (k - 1)) :
    BoundsProfile k (rankAt a recipes 0) up down := by
  have hcard (s : Finset (Coord N 0)) : s.card ≤ 1 := by
    have hEq : Fintype.card (Coord N 0) = 1 := by
      simp [Coord, RowPath, SidePath, Fintype.card_prod, Fintype.card_fun]
    exact (Finset.card_le_univ _).trans (le_of_eq hEq)
  constructor
  · intro x i j hij hj _
    exact (hcard _).trans (hu i j hij hj)
  · intro x i j hij hj hr
    simp only [rankAt] at hr
    split at hr
    · have heq : j = k - 1 := by omega
      exact (hcard _).trans (by simpa [heq] using hd i (hij.trans_lt hj))
    · omega

theorem BoundsProfile.sensitivity_le {I : Type} [Fintype I] [decI : DecidableEq I] {rank : (I → Bool) → ℕ}
    {k C : ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (hk : 0 < k) (hr : ∀ x, rank x ≤ k)
    (hU : up 0 0 ≤ C) (hD : ∀ j < k, down 0 j ≤ C) :
    sensitivity (fun x => decide (0 < rank x)) ≤ C := by
  classical
  unfold sensitivity
  refine Finset.sup_le_iff.mpr fun x _ => ?_
  unfold sensitivityAt
  have hflip (c : I) : @flip I decI x {c} = @flip I (Classical.decEq I) x {c} :=
    congrArg (fun dec => @flip I dec x {c}) (Subsingleton.elim _ _)
  by_cases hx : rank x = 0
  · have heq : (Finset.univ.filter fun c =>
        decide (0 < rank (flip x {c})) ≠ decide (0 < rank x)) = rising rank x 0 := by
      ext c
      simp only [rising, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add]
      rw [hx]
      simp [Nat.one_le_iff_ne_zero, hflip]
    rw [heq]
    exact (H.1 x 0 0 le_rfl hk (by omega)).trans hU
  · let j := rank x - 1
    have hj : j < k := by dsimp [j]; have h := hr x; omega
    have hEq : rank x = j + 1 := by dsimp [j]; omega
    have hpos : 0 < rank x := by omega
    have heq : (Finset.univ.filter fun c =>
        decide (0 < rank (flip x {c})) ≠ decide (0 < rank x)) = falling rank x 0 := by
      ext c
      simp [falling, hpos, hflip]
    rw [heq]
    exact (H.2 x 0 j (Nat.zero_le _) hj hEq).trans (hD j hj)

/- Taking the positivity test at the root turns a directional profile into a
global sensitivity bound. -/
theorem BoundsProfile.stageFunction_le {N k d C : ℕ} {a : Arena N}
    {recipes : ℕ → Fin k → RowSpec} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k (rankAt a recipes d) up down) (hk : 0 < k)
    (hU : up 0 0 ≤ C) (hD : ∀ j < k, down 0 j ≤ C) :
    sensitivity (stageFunction a recipes d) ≤ C := by
  unfold stageFunction
  exact BoundsProfile.sensitivity_le H hk (rankAt_le a recipes d) hU hD

end Lean2144209

-- Source module: TransferLossCount
namespace Lean2144209.Transfer

open scoped BigOperators Classical

theorem external_reads {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool} (vp : v ≠ p)
    (one : SingleSocket x y p b) (win : rowWins A c x v) (lose : ¬rowWins A a y v) :
    canRead (A.selector v p) b := by
  classical
  by_contra noc
  have pre := (wins_iff_target _ _ _ _).mp (rowWins_weaken ra ord win)
  apply lose
  apply (wins_iff_target _ _ _ _).mpr
  have hown : x v = y v := funext fun t => one v t (Or.inl vp)
  have hguards : failCount A a x v = failCount A a y v := by
    apply failures_congr
    intro w _
    by_cases hw : w = p
    · subst w
      cases hs : A.selector v p with
      | none => exact (noc (Or.inl hs)).elim
      | some bit =>
        have hbit : bit ≠ b := by rintro rfl; exact noc (Or.inr hs)
        simpa only [hs,readGuard] using one p bit (Or.inr hbit)
    · have eq : x w = y w := funext fun t => one w t (Or.inl hw)
      rw [eq]
  rw [←hguards,←hown]
  exact pre

/- Give coordinates of a child socket a unique parent-coordinate tag. -/
def tag {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) (t : Finset I) : Finset ((Fin N × Bool) × I) :=
  t.map ⟨Prod.mk s,fun _ _ h => congrArg Prod.snd h⟩

theorem tag_mem {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) {t : Finset I} {i : I} (hi : i ∈ t) :
    (s,i) ∈ tag s t :=
  Finset.mem_map.mpr ⟨i,hi,rfl⟩

def postAt {N : Nat} {I : Type} (rank : (I → Bool) → Nat)
    [DecidableEq I] (input : Fin N → Bool → I → Bool)
    (atSock : Fin N × Bool) (i : I) (w : Fin N) (b : Bool) : Nat :=
  if (w,b) = atSock then rank (flip (input w b) {i}) else rank (input w b)

theorem post_one {N : Nat} {I : Type} (rank : (I → Bool) → Nat)
    [DecidableEq I] (input : Fin N → Bool → I → Bool)
    (p : Fin N) (b : Bool) (i : I) :
    SingleSocket (fun w t => rank (input w t)) (postAt rank input (p,b) i) p b := by
  intro w t other
  have hn : (w,t) ≠ (p,b) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at other
  simp [postAt,hn]

/- A fixed initially winning row is killed by at most two child losses and
the number of available guard sockets times a single child gain.
The optional guard charge occurs only when both target capacities coincide.

The row specification and scalar child ranks are shifted by one. The tables
up and down use the zero-based convention of BoundsProfile. -/
theorem row_loss_count {N k : Nat} {I : Type} [Fintype I] [decI : DecidableEq I]
    {rank : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (H : BoundsProfile k rank up down) (height : ∀ z, rank z ≤ k)
    (input : Fin N → Bool → I → Bool) {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    (gpos : 0 < c.guard) (gbound : a.guard ≤ k)
    (v : Fin N) (D : Nat) (hD : (guardSockets A v).card ≤ D)
    (wins : rowWins A c (fun w t => rank (input w t)) v)
    (cap : Nat) (hc : isCapacity c (rank (input v false)) (rank (input v true)) cap)
    (req : Bool → Nat)
    (hreq : ∀ b, needed (a.lower cap) (a.upper cap) (rank (input v (!b))) = some (req b)) :
    let x := fun w t => rank (input w t)
    let E := fun b => down (req b-1) (x v b-1)
    let L := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
    L.card ≤ E false + E true +
      (if isCapacity a (x v false) (x v true) cap
       then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
  classical
  have eqDec : decI = Classical.decEq I := Subsingleton.elim _ _
  let x : Fin N → Bool → Nat := fun w t => rank (input w t)
  let E := fun b => down (req b-1) (x v b-1)
  let own := fun b => falling rank (input v b) (req b-1)
  let P : Prop := isCapacity a (x v false) (x v true) cap
  let live : Finset (Fin N × Bool) :=
    if P ∧ failCount A c x v = cap then coldSockets A c x v else ∅
  let ext := fun s : Fin N × Bool => rising rank (input s.1 s.2) (a.guard-1)
  let allExt := live.biUnion (fun s => tag s (ext s))
  let events := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
    (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
  change events.card ≤ E false + E true + (if P then _ else 0)
  have oldTargets := target_weaken_same ord ((hc cap).2 le_rfl)
  have ng (b : Bool) : 0 < req b ∧ req b ≤ x v b := by
    have ordt := ra.ordered cap oldTargets.1
    have liveg := ra.above_guard cap oldTargets.1
    have needlb : ∀ b, a.lower cap ≤ req b := by
      intro t
      have r := hreq t
      unfold needed at r
      split at r
      · exact le_of_eq (Option.some.inj r)
      · split at r
        · exact ordt.trans (le_of_eq (Option.some.inj r))
        · simp at r
    refine ⟨lt_of_lt_of_le gpos (ord.cutoff.trans (liveg.trans (needlb b))),?_⟩
    have targetPair : meets (a.lower cap) (a.upper cap) (x v b) (x v (!b)) := by
      cases b
      · exact oldTargets.2
      · exact (meets_comm _ _ _ _).mp oldTargets.2
    obtain ⟨n, hn, hle⟩ := (meets_iff_needed ordt).mp targetPair
    have hn' : n = req b := Option.some.inj (hn.symm.trans (hreq b))
    simpa [hn'] using hle
  have ownBound (b : Bool) : (own b).card ≤ E b := by
    have hh := height (input v b)
    have hn := ng b
    apply H.2
    · omega
    · dsimp [x] at hn ⊢; omega
    · change x v b = x v b-1+1; omega
  have cover : events ⊆ (tag (v,false) (own false) ∪ tag (v,true) (own true)) ∪ allExt := by
    rintro ⟨⟨p,b⟩,i⟩ hi
    have lost := (Finset.mem_filter.mp hi).2
    have one := post_one rank input p b i
    rcases row_loss_classification ra rc ord one wins lost hc with h | h
    · obtain ⟨rfl,n,hn,hafter,_⟩ := h
      have heq : n = req b := Option.some.inj (hn.symm.trans (hreq b))
      have hh : i ∈ own b := by
        simp only [own, falling, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp := (ng b).1
        have ee : req b - 1 + 1 = req b := by omega
        rw [ee,←heq]
        simp only [postAt, if_pos rfl, if_true] at hafter
        rw [eqDec] at hafter
        exact hafter
      apply Finset.mem_union_left
      cases b
      · exact Finset.mem_union_left _ (tag_mem _ hh)
      · exact Finset.mem_union_right _ (tag_mem _ hh)
    · obtain ⟨vp,hp,hold,hnew,_,eq,strong⟩ := h
      have can := external_reads ra ord vp one wins lost
      have mem : (p,b) ∈ live := by
        have hp' : P := strong
        simp only [live, if_pos (show P ∧ failCount A c x v = cap from ⟨hp',eq⟩)]
        exact Finset.mem_filter.mpr ⟨mem_guardSockets.mpr ⟨hp,can⟩,hold⟩
      have has : i ∈ ext (p,b) := by
        simp only [ext,rising,Finset.mem_filter,Finset.mem_univ,true_and]
        have eq : a.guard-1+1 = a.guard := by have := ord.cutoff; omega
        rw [eq]
        simp only [postAt, if_pos rfl, if_true] at hnew
        rw [eqDec] at hnew
        exact hnew
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p,b),mem,tag_mem _ has⟩)
  have boundExt : allExt.card ≤ (if P then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
    by_cases full : P ∧ failCount A c x v = cap
    · have lEq : live = coldSockets A c x v := if_pos full
      have sz := card_coldSockets A c x v
      rw [full.2] at sz
      have liveBound : live.card ≤ D-cap := by rw [lEq]; omega
      have mono (s : Fin N × Bool) (hs : s ∈ live) : (tag s (ext s)).card ≤ up (c.guard-1) (a.guard-1) := by
        have cold := (Finset.mem_filter.mp (lEq ▸ hs)).2
        simp only [tag, Finset.card_map]
        apply H.1
        · have := ord.cutoff; omega
        · have := ord.cutoff; omega
        · change rank (input s.1 s.2) < _; change rank (input s.1 s.2) < c.guard at cold; omega
      rw [if_pos full.1]
      calc
        allExt.card ≤ ∑ s ∈ live, (tag s (ext s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ live, up (c.guard-1) (a.guard-1) := Finset.sum_le_sum mono
        _ = live.card * _ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ liveBound
    · have empty : live = ∅ := if_neg full
      simp [allExt,empty]
  have c0 := Finset.card_union_le (tag (v,false) (own false)) (tag (v,true) (own true))
  have c1 := Finset.card_union_le (tag (v,false) (own false) ∪ tag (v,true) (own true)) allExt
  have t0 : (tag (v,false) (own false)).card = _ := Finset.card_map _
  have t1 : (tag (v,true) (own true)).card = _ := Finset.card_map _
  rw [t0,t1] at c0
  have raw := Finset.card_le_card cover
  have b0 := ownBound false
  have b1 := ownBound true
  omega

end Lean2144209.Transfer

-- Source module: Paired144LossCount
namespace Lean2144209.Paired212
open Transfer
open scoped BigOperators Classical

/- Give coordinates of a child socket a unique parent-coordinate tag. -/
def tag {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) (t : Finset I) : Finset ((Fin N × Bool) × I) :=
  t.map ⟨Prod.mk s,fun _ _ h => congrArg Prod.snd h⟩

theorem tag_mem {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) {t : Finset I} {i : I} (hi : i ∈ t) :
    (s,i) ∈ tag s t :=
  Finset.mem_map.mpr ⟨i,hi,rfl⟩

/- Guard sockets that do not yet meet the given cutoff. -/
def coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) : Finset (Fin N × Bool) :=
  (A.slots v).filter (fun p => x p.1 p.2 < s.guard)

theorem card_coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    (coldSockets A s x v).card + failCount A s x v = (A.slots v).card := by
  unfold coldSockets failCount failures
  simpa only [not_lt] using Finset.card_filter_add_card_filter_not (s := A.slots v)
    (fun p => x p.1 p.2 < s.guard)

/- A fixed initially winning row is killed by at most two child losses and
the number of available guard sockets times a single child gain.
The optional guard charge occurs only when both target capacities coincide.

The row specification and scalar child ranks are shifted by one. The tables
up and down use the zero-based convention of BoundsProfile. -/
theorem row_loss_count {N k : Nat} {I : Type} [Fintype I] [decI : DecidableEq I]
    {rank : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (H : BoundsProfile k rank up down) (height : ∀ z, rank z ≤ k)
    (input : Fin N → Bool → I → Bool) {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    (gpos : 0 < c.guard) (gbound : a.guard ≤ k)
    (v : Fin N) (D : Nat) (hD : (A.slots v).card ≤ D)
    (wins : rowWins A c (fun w t => rank (input w t)) v)
    (cap : Nat) (hc : isCapacity c (rank (input v false)) (rank (input v true)) cap)
    (req : Bool → Nat)
    (hreq : ∀ b, needed (a.lower cap) (a.upper cap) (rank (input v (!b))) = some (req b)) :
    let x := fun w t => rank (input w t)
    let E := fun b => down (req b-1) (x v b-1)
    let L := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
    L.card ≤ E false + E true +
      (if isCapacity a (x v false) (x v true) cap
       then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
  classical
  have eqDec : decI = Classical.decEq I := Subsingleton.elim _ _
  let x : Fin N → Bool → Nat := fun w t => rank (input w t)
  let E := fun b => down (req b-1) (x v b-1)
  let own := fun b => falling rank (input v b) (req b-1)
  let P : Prop := isCapacity a (x v false) (x v true) cap
  let live : Finset (Fin N × Bool) :=
    if P ∧ failCount A c x v = cap then coldSockets A c x v else ∅
  let ext := fun s : Fin N × Bool => rising rank (input s.1 s.2) (a.guard-1)
  let allExt := live.biUnion (fun s => tag s (ext s))
  let events := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
    (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
  change events.card ≤ E false + E true + (if P then _ else 0)
  have oldTargets := target_weaken_same ord ((hc cap).2 le_rfl)
  have ng (b : Bool) : 0 < req b ∧ req b ≤ x v b := by
    have ordt := ra.ordered cap oldTargets.1
    have liveg := ra.above_guard cap oldTargets.1
    have needlb : ∀ b, a.lower cap ≤ req b := by
      intro t
      have r := hreq t
      unfold needed at r
      split at r
      · exact le_of_eq (Option.some.inj r)
      · split at r
        · exact ordt.trans (le_of_eq (Option.some.inj r))
        · simp at r
    refine ⟨lt_of_lt_of_le gpos (ord.cutoff.trans (liveg.trans (needlb b))),?_⟩
    have targetPair : meets (a.lower cap) (a.upper cap) (x v b) (x v (!b)) := by
      cases b
      · exact oldTargets.2
      · exact (meets_comm _ _ _ _).mp oldTargets.2
    obtain ⟨n, hn, hle⟩ := (meets_iff_needed ordt).mp targetPair
    have hn' : n = req b := Option.some.inj (hn.symm.trans (hreq b))
    simpa [hn'] using hle
  have ownBound (b : Bool) : (own b).card ≤ E b := by
    have hh := height (input v b)
    have hn := ng b
    apply H.2
    · omega
    · dsimp [x] at hn ⊢; omega
    · change x v b = x v b-1+1; omega
  have cover : events ⊆ (tag (v,false) (own false) ∪ tag (v,true) (own true)) ∪ allExt := by
    rintro ⟨⟨p,b⟩,i⟩ hi
    have lost := (Finset.mem_filter.mp hi).2
    have one := post_one rank input p b i
    rcases row_loss_classification ra rc ord one wins lost hc with h | h
    · obtain ⟨rfl,n,hn,hafter,_⟩ := h
      have heq : n = req b := Option.some.inj (hn.symm.trans (hreq b))
      have hh : i ∈ own b := by
        simp only [own, falling, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp := (ng b).1
        have ee : req b - 1 + 1 = req b := by omega
        rw [ee,←heq]
        simp only [postAt, if_pos rfl, if_true] at hafter
        rw [eqDec] at hafter
        exact hafter
      apply Finset.mem_union_left
      cases b
      · exact Finset.mem_union_left _ (tag_mem _ hh)
      · exact Finset.mem_union_right _ (tag_mem _ hh)
    · obtain ⟨_,hp,hold,hnew,_,eq,strong⟩ := h
      have mem : (p,b) ∈ live := by
        have hp' : P := strong
        simp only [live, if_pos (show P ∧ failCount A c x v = cap from ⟨hp',eq⟩)]
        exact Finset.mem_filter.mpr ⟨hp,hold⟩
      have has : i ∈ ext (p,b) := by
        simp only [ext,rising,Finset.mem_filter,Finset.mem_univ,true_and]
        have eq : a.guard-1+1 = a.guard := by have := ord.cutoff; omega
        rw [eq]
        simp only [postAt, if_pos rfl, if_true] at hnew
        rw [eqDec] at hnew
        exact hnew
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p,b),mem,tag_mem _ has⟩)
  have boundExt : allExt.card ≤ (if P then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
    by_cases full : P ∧ failCount A c x v = cap
    · have lEq : live = coldSockets A c x v := if_pos full
      have sz := card_coldSockets A c x v
      rw [full.2] at sz
      have liveBound : live.card ≤ D-cap := by rw [lEq]; omega
      have mono (s : Fin N × Bool) (hs : s ∈ live) : (tag s (ext s)).card ≤ up (c.guard-1) (a.guard-1) := by
        have cold := (Finset.mem_filter.mp (lEq ▸ hs)).2
        simp only [tag, Finset.card_map]
        apply H.1
        · have := ord.cutoff; omega
        · have := ord.cutoff; omega
        · change rank (input s.1 s.2) < _; change rank (input s.1 s.2) < c.guard at cold; omega
      rw [if_pos full.1]
      calc
        allExt.card ≤ ∑ s ∈ live, (tag s (ext s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ live, up (c.guard-1) (a.guard-1) := Finset.sum_le_sum mono
        _ = live.card * _ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ liveBound
    · have empty : live = ∅ := if_neg full
      simp [allExt,empty]
  have c0 := Finset.card_union_le (tag (v,false) (own false)) (tag (v,true) (own true))
  have c1 := Finset.card_union_le (tag (v,false) (own false) ∪ tag (v,true) (own true)) allExt
  have t0 : (tag (v,false) (own false)).card = _ := Finset.card_map _
  have t1 : (tag (v,true) (own true)).card = _ := Finset.card_map _
  rw [t0,t1] at c0
  have raw := Finset.card_le_card cover
  have b0 := ownBound false
  have b1 := ownBound true
  omega


end Lean2144209.Paired212

-- Source module: TransferLossNumericDefs
namespace Lean2144209.Numeric

/- Translate zero-based certificate thresholds to the shifted gate ranks,
with zero the all-inactive rank. -/
def Entry.toRowSpec (e : Entry) : RowSpec :=
  ⟨e.guard+1,e.quota,(fun d => e.lo d+1),(fun d => e.hi d+1)⟩

end Lean2144209.Numeric

-- Source module: NumericSignatures
/-! The high-row bound is an affine certificate for a one-dimensional integer problem.
Only the sum of the outdegrees is needed. This avoids enumerating tournaments or
using a degree-sequence characterization. -/
namespace Lean2144209.Numeric

/- `tri n` is the number of unordered pairs of `n` distinct vertices. -/
/- A high-row charge net of any low-tier contribution already reserved for it. -/
/- Summing the affine price inequalities preserves the single shared slope. -/
theorem sum_affine (s : List WeightedHead) (den slope intercept : Int)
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

/- The certificate is allowed to round its rational upper bound down. The strict
inequality at `limit+1` proves the asserted integral bound. -/
theorem affine_tournament_bound (guards own : List WeightedHead)
    (den : Nat) (slope cG cP base limit : Int) (hd : 0 < den)
    (hg : ∀ v ∈ guards, (den : Int)*v.surplus ≤ cG + slope*(v.degree : Int))
    (hp : ∀ v ∈ own, (den : Int)*v.surplus ≤ cP + slope*(v.degree : Int))
    (ht : totalDegree guards + totalDegree own = (tri (guards.length + own.length) : Int))
    (hv : (den : Int)*base + slope*(tri (guards.length + own.length) : Int) +
      (guards.length : Int)*cG + (own.length : Int)*cP < (den : Int)*(limit+1)) :
    base + totalSurplus guards + totalSurplus own ≤ limit := by
  have A := sum_affine guards (den : Int) slope cG hg
  have B := sum_affine own (den : Int) slope cP hp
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

-- Source module: Numeric
namespace Lean2144209.Numeric

theorem of_allN {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)


theorem le_foldMax {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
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


theorem le_maxN {n i : Nat} (f : Nat → Nat) (hi : i < n) : f i ≤ maxN n f :=
  (le_foldMax (List.range n) f 0).2 i (List.mem_range.mpr hi)


def Profile.tail (p : Profile) (a t : Nat) : Nat :=
  maxN (22-t) (fun s => p.down a (t+s))


def lossAt (p : Profile) (a c : Entry) (cnext : Option Entry) (x y : Nat) : Nat :=
  let cap := c.capacity1 x y
  if cap = 0 || cnext.any (fun e => e.guard == c.guard && cap ≤ e.capacity1 x y) then 0 else
  let d := cap-1
  let owns := p.down (a.need d y) x + p.down (a.need d x) y
  owns + (if a.capacity1 x y == cap then (3014-d)*p.up c.guard a.guard else 0)


def lowFee (p : Profile) (c : Entry) (d : Nat) : Nat :=
  if d ≤ c.quota then p.up c.guard (c.lo d) else 0


end Lean2144209.Numeric

-- Source module: TransferPrices
namespace Lean2144209.Transfer

open Numeric
open scoped BigOperators Classical

theorem target_shift {c : Entry} {x y d : Nat} :
    target c.toRowSpec.quota c.toRowSpec.lower c.toRowSpec.upper d (x+1) (y+1) ↔
      c.accepts d x y = true := by
  simp [target,meets,Entry.toRowSpec,Entry.accepts,le_min_iff,le_max_iff,and_assoc]

theorem need_shift {c : Entry} {d y n : Nat}
    (hn : needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (y+1) = some n) :
    c.need d y+1 = n := by
  unfold needed at hn
  simp only [Entry.toRowSpec,Nat.add_le_add_iff_right] at hn
  by_cases h : c.hi d ≤ y
  · simpa [h,Entry.need] using hn
  · by_cases t : c.lo d ≤ y
    · simpa [h,t,Entry.need] using hn
    · simp [h,t] at hn

/- Scalar rise term in Numeric.localHead. -/
def promoFee (p : Profile) (c : Entry) (pos : Bool) (own mate d : Nat) : Nat :=
  let dest := c.need d mate
  if pos && own < dest && dest < 22 then p.up (own+1) dest else 0

/- Scalar drop term in Numeric.localHead. -/
def dropFee (p : Profile) (a c : Entry) (own : Nat) : Nat :=
  if a.guard ≤ own then p.down c.guard own else 0

section
variable {I : Type} [Fintype I] [decI : DecidableEq I] {N : Nat}
variable {A : Arena N} {rank : (I → Bool) → Nat}
variable (input : Fin N → Bool → I → Bool)
variable (p : Profile) (C : Nat)
variable (H : BoundsProfile 22 rank (fun i j => C*p.up i j) (fun i j => C*p.down i j))
variable (height : ∀ w, rank w ≤ 22)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

theorem lowLeaf_price (c : Entry) (v : Fin N) (rc : Regular c.toRowSpec)
    (hh : v ∈ lowCandidates A X c.toRowSpec) :
    (lowLeaf A X Y c.toRowSpec v).card ≤ C*lowFee p c (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let b := lowSide X v c.toRowSpec.guard
  let d := failCount A c.toRowSpec X v
  let F := lowLeaf A X Y c.toRowSpec v
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have hv := (Finset.mem_filter.mp hh).2.1
    have dq : d ≤ c.quota := hv.1
    have hc : c.guard ≤ c.lo d := by exact Nat.le_of_succ_le_succ (rc.above_guard d dq)
    have mem : ∀ w ∈ F, rank (input v b) < c.guard+1 ∧ c.lo d+1 ≤ rank (flip (input v b) {w}) := by
      intro w hw
      simpa only [F,lowLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,b,d,
        Entry.toRowSpec] using hw
    have hlow := (mem u hu).1
    have hdest := (mem u hu).2.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.lo d) := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ hc (by omega) hlow)
    change F.card ≤ C*lowFee p c d
    simpa [lowFee,dq] using bd
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem downLeaf_price (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    {z : Nat} (hz : rank (input v b) = z+1) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*dropFee p a c z := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  have mem : ∀ t ∈ F, a.guard ≤ z ∧ rank (flip (input v b) {t}) < c.guard+1 := by
    intro w hw
    simpa only [F,downLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,
      Entry.toRowSpec,hz,Nat.add_le_add_iff_right] using hw
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    have ha := (mem w hw).1
    have hid : c.guard ≤ z := (Nat.le_of_succ_le_succ ord.cutoff).trans ha
    have sub : F ⊆ falling rank (input v b) c.guard := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have hbound := height (input v b)
    have bd := (Finset.card_le_card sub).trans (H.2 _ _ _ hid (by omega) hz)
    simpa [dropFee,ha] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/- The generic outside guard charge uses the tail supremum of the exact loss profile. -/
theorem downLeaf_tail (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*p.tail c.guard a.guard := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have act : a.guard+1 ≤ rank (input v b) := (Finset.mem_filter.mp hu).2.1
    let z := rank (input v b)-1
    have eqz : rank (input v b) = z+1 := by dsimp [z]; omega
    have ha : a.guard ≤ z := by omega
    have zmax := height (input v b)
    have bd := downLeaf_price input p C H height a c v b ord eqz
    change F.card ≤ C*dropFee p a c z at bd
    rw [dropFee,if_pos ha] at bd
    apply bd.trans (Nat.mul_le_mul_left _ ?_)
    unfold Profile.tail
    have ht := le_maxN (fun t => p.down c.guard (a.guard+t)) (n := 22-a.guard)
      (i := z-a.guard) (by omega)
    simpa only [Nat.add_sub_of_le ha] using ht
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem ownLeaf_price (c : Entry) (v : Fin N) (b : Bool) {own mate : Nat}
    (ho : rank (input v b) = own+1) (hm : rank (input v (!b)) = mate+1)
    (pos : Bool) (elig : isOwn A c.toRowSpec X v → pos = true) :
    (ownLeaf A X Y c.toRowSpec v b).card ≤
      C*promoFee p c pos own mate (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := ownLeaf A X Y c.toRowSpec v b
  let d := failCount A c.toRowSpec X v
  change F.card ≤ C*promoFee p c pos own mate d
  have mem : ∀ t ∈ F, pos = true ∧ own < c.need d mate ∧
      c.need d mate+1 ≤ rank (flip (input v b) {t}) := by
    intro w hw
    obtain ⟨isP,n,hn,hx,hy⟩ := (Finset.mem_filter.mp hw).2
    change needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (rank (input v (!b))) = some n at hn
    rw [hm] at hn
    have eqn : c.need d mate+1 = n := need_shift hn
    change rank (input v b) < n at hx
    have hy' : n ≤ rank (flip (input v b) {w}) := by simpa only [postAt,if_pos rfl,if_true] using hy
    exact ⟨elig isP,by omega,by omega⟩
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨flag,hlo,hhi⟩ := mem w hw
    have endRank := hhi.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.need d mate) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2.2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ (show own+1 ≤ c.need d mate by omega)
      (by omega) (by omega))
    simpa [promoFee,flag,hlo,show c.need d mate < 22 by omega] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end
end Lean2144209.Transfer

-- Source module: Paired144Prices
namespace Lean2144209.Paired212
open Transfer Numeric
open scoped Classical BigOperators

/- Scalar rise term in Numeric.localHead. -/
/- Scalar drop term in Numeric.localHead. -/
/- Per-low-head upward price at its actual failure count. -/
/- Maximum exact loss price over a suffix of the ten ranks. -/
section
variable {I : Type} [Fintype I] [decI : DecidableEq I] {N : Nat}
variable {A : Arena N} {rank : (I → Bool) → Nat}
variable (input : Fin N → Bool → I → Bool)
variable (up down : Nat → Nat → Nat) (C : Nat)
variable (H : BoundsProfile 12 rank (fun i j => C*up i j) (fun i j => C*down i j))
variable (height : ∀ w, rank w ≤ 12)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

theorem lowLeaf_price (c : Entry) (v : Fin N) (rc : Regular c.toRowSpec)
    (hh : v ∈ lowCandidates A X c.toRowSpec) :
    (lowLeaf A X Y c.toRowSpec v).card ≤ C*lowFee up c (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let b := lowSide X v c.toRowSpec.guard
  let d := failCount A c.toRowSpec X v
  let F := lowLeaf A X Y c.toRowSpec v
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have hv := (Finset.mem_filter.mp hh).2.1
    have dq : d ≤ c.quota := hv.1
    have hc : c.guard ≤ c.lo d := by exact Nat.le_of_succ_le_succ (rc.above_guard d dq)
    have mem : ∀ w ∈ F, rank (input v b) < c.guard+1 ∧ c.lo d+1 ≤ rank (flip (input v b) {w}) := by
      intro w hw
      simpa only [F,lowLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,b,d,
        Entry.toRowSpec] using hw
    have hlow := (mem u hu).1
    have hdest := (mem u hu).2.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.lo d) := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ hc (by omega) hlow)
    change F.card ≤ C*lowFee up c d
    simpa [lowFee,dq] using bd
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem downLeaf_price (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    {z : Nat} (hz : rank (input v b) = z+1) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*dropFee down a c z := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  have mem : ∀ t ∈ F, a.guard ≤ z ∧ rank (flip (input v b) {t}) < c.guard+1 := by
    intro w hw
    simpa only [F,downLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,
      Entry.toRowSpec,hz,Nat.add_le_add_iff_right] using hw
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    have ha := (mem w hw).1
    have hid : c.guard ≤ z := (Nat.le_of_succ_le_succ ord.cutoff).trans ha
    have sub : F ⊆ falling rank (input v b) c.guard := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have hbound := height (input v b)
    have bd := (Finset.card_le_card sub).trans (H.2 _ _ _ hid (by omega) hz)
    simpa [dropFee,ha] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/- The generic outside guard charge uses the tail supremum of the exact loss profile. -/
theorem downLeaf_tail (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) (floor : Nat)
    (hx : floor + 1 ≤ rank (input v b)) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*tailFee down c.guard floor := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have act : a.guard+1 ≤ rank (input v b) := (Finset.mem_filter.mp hu).2.1
    let z := rank (input v b)-1
    have eqz : rank (input v b) = z+1 := by dsimp [z]; omega
    have ha : a.guard ≤ z := by omega
    have zmax := height (input v b)
    have bd := downLeaf_price input up down C H height a c v b ord eqz
    change F.card ≤ C*dropFee down a c z at bd
    rw [dropFee,if_pos ha] at bd
    apply bd.trans (Nat.mul_le_mul_left _ ?_)
    unfold tailFee
    have hf : floor ≤ z := by omega
    have ht := le_maxN (fun t => down c.guard (floor+t)) (n := 12-floor)
      (i := z-floor) (by omega)
    simpa only [Nat.add_sub_of_le hf] using ht
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem downLeaf_generic (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*tailFee down c.guard a.guard := by
  classical
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  by_cases he : F.Nonempty
  · obtain ⟨u,hu⟩ := he
    exact downLeaf_tail input up down C H height a c v b ord a.guard (Finset.mem_filter.mp hu).2.1
  · change F.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem ownLeaf_price (c : Entry) (v : Fin N) (b : Bool) {own mate : Nat}
    (ho : rank (input v b) = own+1) (hm : rank (input v (!b)) = mate+1)
    (pos : Bool) (elig : isOwn A c.toRowSpec X v → pos = true) :
    (ownLeaf A X Y c.toRowSpec v b).card ≤
      C*promoFee up c pos own mate (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := ownLeaf A X Y c.toRowSpec v b
  let d := failCount A c.toRowSpec X v
  change F.card ≤ C*promoFee up c pos own mate d
  have mem : ∀ t ∈ F, pos = true ∧ own < c.need d mate ∧
      c.need d mate+1 ≤ rank (flip (input v b) {t}) := by
    intro w hw
    obtain ⟨isP,n,hn,hx,hy⟩ := (Finset.mem_filter.mp hw).2
    change needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (rank (input v (!b))) = some n at hn
    rw [hm] at hn
    have eqn : c.need d mate+1 = n := need_shift hn
    change rank (input v b) < n at hx
    have hy' : n ≤ rank (flip (input v b) {w}) := by simpa only [postAt,if_pos rfl,if_true] using hy
    exact ⟨elig isP,by omega,by omega⟩
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨flag,hlo,hhi⟩ := mem w hw
    have endRank := hhi.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.need d mate) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2.2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ (show own+1 ≤ c.need d mate by omega)
      (by omega) (by omega))
    simpa [promoFee,flag,hlo,show c.need d mate < 12 by omega] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end

end Lean2144209.Paired212

-- Source module: Paired144HighPrice
namespace Lean2144209.Paired212
open Transfer Numeric
open scoped Classical BigOperators

/- Check how a sorted pair contributes rises and distinct incoming repairs. -/
/- Feasibility of a token, certified by a pair of attainable child ranks. -/
theorem support_sorted (up down : Nat → Nat → Nat) (a c : Entry) {x y d : Nat}
    (hx : c.guard ≤ x) (hxy : x ≤ y) (hy : y < 12) (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    LocalFeasible up down a c (guardFlag c d x y) d := by
  let g := guardFlag c d x y
  let pos := posFlag c d x y
  let v : LocalHead := ⟨g,promoFee up c pos x y d+promoFee up c pos y x d,
      dropFee down a c x,dropFee down a c y⟩
  refine ⟨⟨x,hxy.trans_lt hy⟩,⟨y,hy⟩,v,hxy,?_,rfl⟩
  have use : (!pos && !g) = false := by
    rcases active with h|h
    · have h' : pos=true := h; simp [h']
    · have h' : g=true := h; simp [h']
  simp [localHead,Nat.not_lt_of_ge hx,old,show posFlag c d x y = pos from rfl,
    show guardFlag c d x y = g from rfl,use,v]

theorem checker_sorted (up down : Nat → Nat → Nat) (a c : Entry) (charge : Bool → Nat → Nat → Nat)
    (chk : ChargeBound up down a c charge) {x y d h : Nat}
    (hx : c.guard ≤ x) (hxy : x ≤ y) (hy : y < 12) (hd : d ≤ c.quota+1) (hh : h < 3)
    (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    (promoFee up c (posFlag c d x y) x y d + promoFee up c (posFlag c d x y) y x d +
        twoDrops h (dropFee down a c x) (dropFee down a c y)) ≤
      charge (guardFlag c d x y) d h := by
  let g := guardFlag c d x y
  let pos := posFlag c d x y
  let v : LocalHead := ⟨g,promoFee up c pos x y d+promoFee up c pos y x d,
      dropFee down a c x,dropFee down a c y⟩
  have hs : localHead up down a c x y d = some v := by
    have use : (!pos && !g) = false := by
      rcases active with h|h
      · have h' : pos=true := h; simp [h']
      · have h' : g=true := h; simp [h']
    unfold localHead
    simp [Nat.not_lt_of_ge hx,old,show posFlag c d x y = pos from rfl,
      show guardFlag c d x y = g from rfl,use,v]
  have B := chk x y d h v hx hxy hy hd hh hs
  simpa only [v,LocalHead.fee,twoDrops,pos,g] using B

theorem checker_unsorted (up down : Nat → Nat → Nat) (a c : Entry) (charge : Bool → Nat → Nat → Nat)
    (chk : ChargeBound up down a c charge) {x y d h : Nat}
    (hx : c.guard ≤ x) (hy : c.guard ≤ y) (bx : x<12) (by' : y<12)
    (hd : d ≤ c.quota+1) (hh : h < 3) (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    (promoFee up c (posFlag c d x y) x y d + promoFee up c (posFlag c d x y) y x d +
        twoDrops h (dropFee down a c x) (dropFee down a c y)) ≤
      charge (guardFlag c d x y) d h := by
  rcases le_total x y with hxy|hyx
  · exact checker_sorted up down a c charge chk hx hxy by' hd hh old active
  · have acc (e : Entry) (r : Nat) : e.accepts r y x = e.accepts r x y := by
      simp only [Entry.accepts,min_comm y x,max_comm y x]
    have pos : posFlag c d y x = posFlag c d x y := by simp only [posFlag,acc,max_comm y x]
    have guard : guardFlag c d y x = guardFlag c d x y := by simp only [guardFlag,acc]
    have hcharge := checker_sorted up down a c charge chk hy hyx bx hd hh (by simpa only [acc] using old)
      (by simpa only [pos,guard] using active)
    rw [pos,guard] at hcharge
    simpa only [twoDrops,max_comm (dropFee down a c y),Nat.add_comm (dropFee down a c y),
      Nat.add_comm (promoFee up c (posFlag c d x y) y x d)] using hcharge

theorem hit_price (S : Finset Bool) (h : Nat) (hc : S.card ≤ h)
    (f : Bool → Nat) : (∑ b ∈ S, f b) ≤ twoDrops h (f false) (f true) := by
  classical
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · have he : S = {false,true} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp [twoDrops,show h≠0 by omega,show h≠1 by omega]
  · have he : S = {false} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp only [Finset.sum_singleton,twoDrops,if_neg (by omega : h≠0)]
    split <;> omega
  · have he : S = {true} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp only [Finset.sum_singleton,twoDrops,if_neg (by omega : h≠0)]
    split <;> omega
  · have he : S = ∅ := by ext b; cases b <;> simp [hf,ht]
    simp [he]

theorem sum_bool_nat (f : Bool → Nat) : ∑ b : Bool, f b = f false+f true := by
  have h : (Finset.univ : Finset Bool) = {false,true} := by ext b; cases b <;> simp
  rw [h]; simp

section
variable {N : Nat} {I : Type} [Fintype I] [DecidableEq I] {A : Arena N}
variable {rank : (I → Bool) → Nat} (input : Fin N → Bool → I → Bool)
variable (up down : Nat → Nat → Nat) (C : Nat)
variable (H : BoundsProfile 12 rank (fun i j => C*up i j) (fun i j => C*down i j))
variable (height : ∀ w, rank w ≤ 12)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

/- The positive numerical charge covers both own-socket leaf families and all
distinct incoming guard-hit sockets. This bound depends only on the row grade,
its guard-repair flag, and the upper bound on the number of hit sockets. -/
theorem high_row_price (a c : Entry) (charge : Bool → Nat → Nat → Nat)
    (paid : Fin N → Finset (Fin N × Bool)) (v : Fin N) (h : Nat)
    (ra : Regular a.toRowSpec) (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    (chk : ChargeBound up down a c charge) (old : ¬rowWins A a.toRowSpec X v)
    (high : isHigh A c.toRowSpec X v)
    (hit : (hitSockets A X paid c.toRowSpec v).card ≤ h) (hh : h < 3) :
    let d := failCount A c.toRowSpec X v
    let guard := decide (isGuard A c.toRowSpec X v)
    LocalFeasible up down a c guard d ∧
      ((∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) +
       (∑ b ∈ hitSockets A X paid c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card)) ≤
      C*charge guard d h := by
  classical
  dsimp only
  let d := failCount A c.toRowSpec X v
  let u (b : Bool) := rank (input v b)-1
  have strong (b : Bool) : c.guard+1 ≤ rank (input v b) := by
    have hs := le_min_iff.mp high.1
    cases b <;> first | exact hs.1 | exact hs.2
  have value (b : Bool) : rank (input v b) = u b + 1 := by
    have := strong b; dsimp [u]; omega
  have lower (b : Bool) : c.guard ≤ u b := by have := strong b; have := value b; omega
  have upper (b : Bool) : u b < 12 := by have := height (input v b); have := value b; omega
  have compat (e : Entry) (t : Nat) :
      e.accepts t (u false) (u true) = true ↔
      target e.quota e.toRowSpec.lower e.toRowSpec.upper t (rank (input v false)) (rank (input v true)) := by
    rw [value false,value true]; exact target_shift.symm
  have weakBad : a.accepts d (u false) (u true) = false := by
    cases e : a.accepts d (u false) (u true) with
    | false => rfl
    | true =>
      exfalso; apply old; apply (wins_iff_target _ _ _ _).mpr
      exact target_mono_count ra.lower_mono ra.upper_mono
        (failures_antitone_cutoff ord.cutoff) ((compat a d).mp e)
  let pos := posFlag c d (u false) (u true)
  let gu := guardFlag c d (u false) (u true)
  have ownpos (ho : isOwn A c.toRowSpec X v) : pos = true := by
    obtain ⟨dq,en,tar⟩ := ho
    have cneg : c.accepts d (u false) (u true) = false := by
      cases e : c.accepts d (u false) (u true) with
      | false => rfl
      | true => exact (en ((wins_iff_target _ _ _ _).mpr ((compat c d).mp e))).elim
    change d ≤ c.quota at dq
    change c.lo d+1 ≤ max (rank (input v false)) (rank (input v true)) at tar
    rw [value false,value true] at tar
    have htar : c.lo d ≤ max (u false) (u true) := by omega
    simp [pos,posFlag,dq,cneg,htar]
  have guardiff : gu = true ↔ isGuard A c.toRowSpec X v := by
    unfold isGuard
    change (decide (0<d) && c.accepts (d-1) (u false) (u true)) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,compat]
    rfl
  have geq : gu = decide (isGuard A c.toRowSpec X v) := by
    by_cases g : isGuard A c.toRowSpec X v
    · simpa [g] using guardiff.mpr g
    · cases eh : gu <;> simp_all
  have flags : pos = true ∨ gu = true := high.2.imp ownpos guardiff.mpr
  have hd : d ≤ c.quota+1 := by
    rcases high.2 with ho | hg
    · exact ho.1.trans (Nat.le_succ _)
    · have hn : 1≤d := hg.1
      have hq : d-1≤c.quota := hg.2.1
      omega
  let advance (b : Bool) := promoFee up c pos (u b) (u (!b)) d
  let drop (b : Bool) := dropFee down a c (u b)
  let pairFee := advance false + advance true + twoDrops h (drop false) (drop true)
  have fee : pairFee ≤ charge gu d h :=
    checker_unsorted up down a c charge chk (lower false) (lower true) (upper false) (upper true) hd hh weakBad flags
  rw [geq] at fee
  refine ⟨?_,?_⟩
  · rw [←geq]
    rcases le_total (u false) (u true) with h|h
    · exact support_sorted up down a c (lower false) h (upper true) weakBad flags
    · have acc (e : Entry) (r : Nat) : e.accepts r (u true) (u false) = e.accepts r (u false) (u true) := by
        simp only [Entry.accepts,min_comm (u true) (u false),max_comm (u true) (u false)]
      have ps : posFlag c d (u true) (u false) = pos := by
        simp only [pos,posFlag,acc,max_comm (u true) (u false)]
      have gs : guardFlag c d (u true) (u false) = gu := by simp only [gu,guardFlag,acc]
      rw [←gs]
      exact support_sorted up down a c (lower true) h (upper false) (by simpa only [acc] using weakBad)
        (by simpa only [ps,gs] using flags)
  have ownall : (∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) ≤ C*(advance false+advance true) := by
    calc
      _ ≤ ∑ b : Bool, C*advance b := Finset.sum_le_sum
        (fun b _ => ownLeaf_price input up down C H height c v b (value b) (value (!b)) pos ownpos)
      _ = _ := by rw [←Finset.mul_sum,sum_bool_nat]
  have fallall : (∑ b ∈ hitSockets A X paid c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card)
      ≤ C*twoDrops h (drop false) (drop true) := by
    calc
      _ ≤ ∑ b ∈ hitSockets A X paid c.toRowSpec v, C*drop b := Finset.sum_le_sum
        (fun b _ => downLeaf_price input up down C H height a c v b ord (value b))
      _ ≤ _ := by rw [←Finset.mul_sum]; exact Nat.mul_le_mul_left _ (hit_price _ _ hit _)
  apply (Nat.add_le_add ownall fallall).trans
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ fee

end

end Lean2144209.Paired212

-- Source module: Numeric144PairedFees
namespace Lean2144209.Numeric212
open Numeric

theorem highChargeOK_bound {t : Nat} {a c : Fin 12} {fee : Bool → Nat → Nat → Option Nat}
    (h : highChargeOK t a c fee = true) {x y d k : Nat} {u : LocalHead}
    (hx : (entries t c).guard ≤ x) (hxy : x ≤ y) (hy : y < 12)
    (hd : d ≤ (entries t c).quota+1) (hk : k < 3)
    (hu : Paired212.localHead (up t) (down t) (entries t a) (entries t c) x y d = some u) :
    ∃ b ∈ fee u.isGuard d k, u.fee k ≤ b := by
  unfold highChargeOK at h
  have v := of_allN h (i := x-(entries t c).guard) (by omega)
  dsimp only at v
  rw [show (entries t c).guard+(x-(entries t c).guard)=x by omega] at v
  have z := of_allN (of_allN v (i := y-x) (by omega)) (i := d) (by omega)
  rw [show x+(y-x)=y by omega, hu] at z
  have w := of_allN z hk
  cases hf : fee u.isGuard d k with
  | none => simp [hf] at w
  | some b =>
    rw [hf] at w
    exact ⟨b, by simp, of_decide_eq_true w⟩

theorem highChargeOK_plain {t : Nat} {a c : Fin 12} {fee : Bool → Nat → Nat → Option Nat}
    (h : highChargeOK t a c fee = true) :
    Paired212.ChargeBound (up t) (down t) (entries t a) (entries t c) fun b d k =>
      (fee b d k).getD 0 := by
  intro x y d k u hx hxy hy hd hk hu
  obtain ⟨z,hz,hv⟩ := highChargeOK_bound h hx hxy hy hd hk hu
  have eq : fee u.isGuard d k = some z := by simpa [eq_comm] using hz
  simpa [eq] using hv

theorem highChargeOK_present {t : Nat} {a c : Fin 12} {fee : Bool → Nat → Nat → Option Nat}
    (h : highChargeOK t a c fee = true) {b : Bool} {d k : Nat}
    (dBound : d ≤ (entries t c).quota+1) (hBound : k < 3)
    (active : Paired212.LocalFeasible (up t) (down t) (entries t a) (entries t c) b d) :
    (fee b d k).isSome := by
  obtain ⟨x,y,v,hxy,hv,rfl⟩ := active
  have hx : (entries t c).guard ≤ x.val := by
    by_contra h
    simp [Paired212.localHead,show x.val < (entries t c).guard by omega] at hv
  obtain ⟨q,hq,_⟩ := highChargeOK_bound h hx hxy y.isLt dBound hBound hv
  have eq : fee v.isGuard d k = some q := by simpa [eq_comm] using hq
  simp [eq]

end Lean2144209.Numeric212

-- Source module: Concrete144PairedCaps
namespace Lean2144209.Concrete212

open Graph212 Numeric212

/- The ordinary and three source-restricted packing bounds for a signed graph. -/
structure PairedCaps212 {G : Nat} [NeZero G] (g : Signed G) (t : Nat) : Prop where
  ordinary : ∀ S, g.coherent S → S.card ≤ pack t
  first : ∀ M S, g.coherent S → g.sourced M S → M.Nonempty → S.card ≤ source1 t
  second : ∀ M S, g.coherent S → g.sourced M S → 2 ≤ M.card → S.card ≤ source2 t
  third : ∀ M S, g.coherent S → g.sourced M S → 3 ≤ M.card → S.card ≤ source3 t

theorem PairedCaps212.bySourceCount {G : Nat} [NeZero G] {g : Signed G} {t : Nat}
    (cap : PairedCaps212 g t) (a c : Fin 12) (fee : Bool → Nat → Nat → Option Nat)
    (M : Finset (ZMod G)) (S : Finset (ZMod G × Bool)) :
    M.card ≤ 3 → g.coherent S → g.sourced M S → S.card ≤ (pairedFees t a c fee).cap M.card := by
  intro size coherent sourced
  rcases (show M.card = 0 ∨ M.card = 1 ∨ M.card = 2 ∨ M.card = 3 by omega) with e|e|e|e
  · rw [e]
    exact cap.ordinary _ coherent
  · rw [e]
    exact cap.first _ _ coherent sourced (Finset.card_pos.mp (by omega))
  · rw [e]
    exact cap.second _ _ coherent sourced (by omega)
  · rw [e]
    exact cap.third _ _ coherent sourced (by omega)

theorem PairedCaps212.singleton {G : Nat} [NeZero G] {g : Signed G} {t : Nat}
    (cap : PairedCaps212 g t) (m : ZMod G) (S : Finset (ZMod G × Bool)) :
    g.coherent S → g.sourced {m} S → S.card ≤ source1 t :=
  fun h src => cap.first _ _ h src (Finset.singleton_nonempty _)

theorem pairedCaps89First (t : Nat) (phase : t % 5 = 1) : PairedCaps212 signed89 t := by
  have k : pack t = 7 := by simp [pack, phase]
  have j1 : source1 t = 5 := by simp [source1, phase]
  have j2 : source2 t = 3 := by simp [source2, phase]
  have j3 : source3 t = 3 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed89_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed89_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed89_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed89_sourceCap3 h src n⟩

theorem pairedCaps89Second (t : Nat) (phase : t % 5 = 2) : PairedCaps212 signed89 t := by
  have k : pack t = 7 := by simp [pack, phase]
  have j1 : source1 t = 5 := by simp [source1, phase]
  have j2 : source2 t = 3 := by simp [source2, phase]
  have j3 : source3 t = 3 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed89_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed89_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed89_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed89_sourceCap3 h src n⟩

theorem pairedCaps181Last (t : Nat) (phase : t % 5 = 3) : PairedCaps212 signed181 t := by
  have k : pack t = 9 := by simp [pack, phase]
  have j1 : source1 t = 7 := by simp [source1, phase]
  have j2 : source2 t = 5 := by simp [source2, phase]
  have j3 : source3 t = 4 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed181_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed181_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed181_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed181_sourceCap3 h src n⟩

theorem pairedCaps181Final (t : Nat) (phase : t % 5 = 4) : PairedCaps212 signed181 t := by
  have k : pack t = 9 := by simp [pack, phase]
  have j1 : source1 t = 7 := by simp [source1, phase]
  have j2 : source2 t = 5 := by simp [source2, phase]
  have j3 : source3 t = 4 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed181_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed181_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed181_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed181_sourceCap3 h src n⟩

end Lean2144209.Concrete212

-- Source module: Reindex
namespace Lean2144209

/- Change the coordinate type of a Boolean function by an equivalence. -/
def reindex {I J : Type} (e : I ≃ J) (f : (I → Bool) → Bool) : (J → Bool) → Bool :=
  fun y => f (y ∘ e)

theorem flip_map {I J : Type} [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (y : J → Bool) (A : Finset I) :
    flip y (A.map e.toEmbedding) ∘ e = flip (y ∘ e) A := by
  funext i
  simp [flip, Function.comp_def]

theorem sensitivityAt_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (f : (I → Bool) → Bool) (y : J → Bool) :
    sensitivityAt (reindex e f) y = sensitivityAt f (y ∘ e) := by
  classical
  have hf : ∀ i, reindex e f (flip y {e i}) = f (flip (y ∘ e) {i}) := by
    intro i
    simpa [reindex] using congrArg f (flip_map e y {i})
  unfold sensitivityAt
  rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.toEmbedding_apply]
  rw [hf]
  rfl

theorem sensitivity_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (f : (I → Bool) → Bool) :
    sensitivity (reindex e f) = sensitivity f := by
  classical
  unfold sensitivity
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun y _ => ?_
    rw [sensitivityAt_reindex]
    exact Finset.le_sup (Finset.mem_univ (y ∘ e))
  · refine Finset.sup_le_iff.mpr fun x _ => ?_
    have h := Finset.le_sup
      (s := Finset.univ) (f := sensitivityAt (reindex e f))
      (Finset.mem_univ (x ∘ e.symm))
    rw [sensitivityAt_reindex] at h
    simpa [Function.comp_def] using h

theorem blockSensitivity_reindex_ge {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ blockSensitivity (reindex e f) := by
  classical
  unfold blockSensitivity
  refine Finset.sup_le_iff.mpr fun x _ => ?_
  let y : J → Bool := x ∘ e.symm
  have hxy : y ∘ e = x := by funext i; simp [y]
  have h : blockSensitivityAt (reindex e f) y ≤
      Finset.univ.sup (blockSensitivityAt (reindex e f)) :=
    Finset.le_sup (Finset.mem_univ y)
  apply le_trans _ h
  unfold blockSensitivityAt
  refine Finset.sup_le_iff.mpr fun blocks _ => ?_
  split
  next good =>
    let em : Finset I ↪ Finset J :=
      ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩
    let mapped := blocks.map em
    have hmapped : (∀ A ∈ mapped, ∀ B ∈ mapped, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ mapped, B.Nonempty ∧ reindex e f (flip y B) ≠ reindex e f y) := by
      constructor
      · intro A hA B hB hne
        obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        apply (Finset.disjoint_map e.toEmbedding).mpr
        exact good.1 A' hA' B' hB' (fun h => hne (congrArg em h))
      · intro B hB
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        obtain ⟨ne, diff⟩ := good.2 B' hB'
        refine ⟨ne.map, ?_⟩
        simpa [em, reindex, flip_map, hxy] using diff
    have hcount := Finset.le_sup
      (s := (Finset.univ : Finset (Finset (Finset J))))
      (f := fun sets => if (∀ A ∈ sets, ∀ B ∈ sets, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ sets, B.Nonempty ∧ reindex e f (flip y B) ≠ reindex e f y)
        then sets.card else 0) (Finset.mem_univ mapped)
    simpa only [if_pos hmapped, mapped, Finset.card_map] using hcount
  next => exact Nat.zero_le _

end Lean2144209

-- Source module: Growth212
namespace Lean2144209

open scoped Classical
noncomputable section

/- A ranked gate has finitely many rows, each with the same finitely many sockets.
The isolated-row condition identifies the restriction to a single row as an AND. -/
structure Gate212 (k : ℕ) where
  Row : Type
  Socket : Type
  [rowFintype : Fintype Row]
  [socketFintype : Fintype Socket]
  [rowNonempty : Nonempty Row]
  [socketNonempty : Nonempty Socket]
  rank : (Row → Socket → ℕ) → ℕ
  rank_le : ∀ r, rank r ≤ k
  rank_zero : rank (fun _ _ => 0) = 0
  rank_isolated : ∀ (v : Row) (r : Socket → ℕ),
    (∀ s, r s = 0 ∨ r s = k) →
    rank (fun w s => if w = v then r s else 0) = if ∀ s, r s = k then k else 0

attribute [instance] Gate212.rowFintype Gate212.socketFintype
  Gate212.rowNonempty Gate212.socketNonempty

def Gate212.compose {k : ℕ} (g : Gate212 k) {I : Type}
    (child : (I → Bool) → ℕ) (x : (g.Row × g.Socket) × I → Bool) : ℕ :=
  g.rank (fun v s => child (fun i => x ((v,s),i)))

/- Transport a rank profile across a change of coordinate names. -/
theorem BoundsProfile.reindex_rank {I J : Type} [Fintype I] [Fintype J]
    {k : ℕ} {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (e : I ≃ J) :
    BoundsProfile k (fun y => rank (y ∘ e)) up down := by
  classical
  have hf (y : J → Bool) (i : I) : flip y {e i} ∘ e = flip (y ∘ e) {i} := by
    simpa using flip_map e y {i}
  have hRise (y : J → Bool) (j : ℕ) :
      (rising (fun y => rank (y ∘ e)) y j).card = (rising rank (y ∘ e) j).card := by
    unfold rising
    rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
    congr 1
    ext i
    simp [hf]
  have hFall (y : J → Bool) (i : ℕ) :
      (falling (fun y => rank (y ∘ e)) y i).card = (falling rank (y ∘ e) i).card := by
    unfold falling
    rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp [hf]
  exact ⟨fun y i j hij hj hy => (hRise y j).le.trans (H.1 (y ∘ e) i j hij hj hy),
    fun y i j hij hj hy => (hFall y i).le.trans (H.2 (y ∘ e) i j hij hj hy)⟩

/- The directional-profile transfer may be applied to any ranked child. -/
def Gate212.StageTransfer {k : ℕ} (g : Gate212 k)
    (up down up' down' : ℕ → ℕ → ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (child : (I → Bool) → ℕ) (C : ℕ),
    (∀ x, child x ≤ k) →
    BoundsProfile k child (fun i j => C * up i j) (fun i j => C * down i j) →
    BoundsProfile k (g.compose child) (fun i j => C * up' i j) (fun i j => C * down' i j)

namespace Mixed212

variable {k : ℕ} (gates : ℕ → Gate212 k)

abbrev Coord : ℕ → Type
  | 0 => Unit
  | d+1 => ((gates d).Row × (gates d).Socket) × Coord d

abbrev RowPath : ℕ → Type
  | 0 => Unit
  | d+1 => (gates d).Row × RowPath d

abbrev SocketPath : ℕ → Type
  | 0 => Unit
  | d+1 => (gates d).Socket × SocketPath d

instance coordFintype : (d : ℕ) → Fintype (Coord gates d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := coordFintype d
           inferInstanceAs (Fintype (((gates d).Row × (gates d).Socket) × Coord gates d))

instance rowPathFintype : (d : ℕ) → Fintype (RowPath gates d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := rowPathFintype d
           inferInstanceAs (Fintype ((gates d).Row × RowPath gates d))

instance socketPathFintype : (d : ℕ) → Fintype (SocketPath gates d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := socketPathFintype d
           inferInstanceAs (Fintype ((gates d).Socket × SocketPath gates d))

instance rowPathNonempty : (d : ℕ) → Nonempty (RowPath gates d)
  | 0 => inferInstanceAs (Nonempty Unit)
  | d+1 => letI := rowPathNonempty d
           inferInstanceAs (Nonempty ((gates d).Row × RowPath gates d))

instance socketPathNonempty : (d : ℕ) → Nonempty (SocketPath gates d)
  | 0 => inferInstanceAs (Nonempty Unit)
  | d+1 => letI := socketPathNonempty d
           inferInstanceAs (Nonempty ((gates d).Socket × SocketPath gates d))

def coordEquiv : (d : ℕ) → Coord gates d ≃ RowPath gates d × SocketPath gates d
  | 0 => { toFun := fun _ => ((), ()), invFun := fun _ => (),
           left_inv := by rintro ⟨⟩; rfl, right_inv := by rintro ⟨⟨⟩,⟨⟩⟩; rfl }
  | d+1 =>
    { toFun := fun ((v,s),p) =>
        ((v, (coordEquiv d p).1), (s, (coordEquiv d p).2))
      invFun := fun ((v,w),s,t) =>
        ((v,s), (coordEquiv d).symm (w,t))
      left_inv := by rintro ⟨⟨v,s⟩,p⟩; simp
      right_inv := by
        rintro ⟨⟨v,w⟩,s,t⟩
        have h := (coordEquiv d).apply_symm_apply (w,t)
        simp [h] }

def rowCount : ℕ → ℕ
  | 0 => 1
  | d+1 => Fintype.card (gates d).Row * rowCount d

def socketCount : ℕ → ℕ
  | 0 => 1
  | d+1 => Fintype.card (gates d).Socket * socketCount d

theorem card_rowPath (d : ℕ) : Fintype.card (RowPath gates d) = rowCount gates d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card ((gates d).Row × RowPath gates d) = _
    rw [Fintype.card_prod, ih, rowCount]

theorem card_socketPath (d : ℕ) : Fintype.card (SocketPath gates d) = socketCount gates d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card ((gates d).Socket × SocketPath gates d) = _
    rw [Fintype.card_prod, ih, socketCount]

def rankAt : (d : ℕ) → (Coord gates d → Bool) → ℕ
  | 0, x => if x () then k else 0
  | d+1, x => (gates d).compose (rankAt d) x

theorem rankAt_le (d : ℕ) (x : Coord gates d → Bool) : rankAt gates d x ≤ k := by
  cases d with
  | zero => simp [rankAt]; split <;> omega
  | succ d => exact (gates d).rank_le _

theorem rankAt_zero (d : ℕ) : rankAt gates d (fun _ => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [rankAt, Gate212.compose, ih] using (gates d).rank_zero

def slice {d : ℕ} (w : RowPath gates d) (z : SocketPath gates d → Bool)
    (p : Coord gates d) : Bool :=
  if (coordEquiv gates d p).1 = w then z (coordEquiv gates d p).2 else false

theorem rankAt_slice (hk : 0 < k) (d : ℕ) (w : RowPath gates d)
    (z : SocketPath gates d → Bool) :
    rankAt gates d (slice gates w z) = if ∀ s, z s = true then k else 0 := by
  induction d with
  | zero =>
    have h : (∀ s, z s = true) ↔ z () = true := ⟨fun f => f (), fun f s => by cases s; exact f⟩
    cases w
    simp [rankAt, slice, coordEquiv, h]
  | succ d ih =>
    change (gates d).Row × RowPath gates d at w
    obtain ⟨v,w⟩ := w
    let t : (gates d).Socket → ℕ := fun b => if ∀ s : SocketPath gates d, z (b,s) = true then k else 0
    have htable : (fun u b => rankAt gates d (fun p => slice gates (d := d+1) (v,w) z ((u,b),p))) =
        fun u b => if u = v then t b else 0 := by
      funext u b
      by_cases hu : u = v
      · subst u
        simp only [if_true, t]
        have hchild :
            (fun p => slice gates (d := d+1) (v,w) z ((v,b),p)) =
              slice gates w (fun s => z (b,s)) := by
          funext p
          simp [slice, coordEquiv, Prod.mk.injEq]
        rw [hchild, ih]
      · have hchild :
            (fun p => slice gates (d := d+1) (v,w) z ((u,b),p)) =
              fun _ => false := by
          funext p
          simp [slice, coordEquiv, Prod.mk.injEq, hu]
        simp [hchild, hu, rankAt_zero]
    have h01 (b : (gates d).Socket) : t b = 0 ∨ t b = k := by
      dsimp [t]
      split <;> simp
    have hiff : (∀ b, t b = k) ↔ ∀ s, z s = true := by
      have hb (b : (gates d).Socket) : t b = k ↔ ∀ s : SocketPath gates d, z (b,s) = true := by
        simp [t, Ne.symm (Nat.ne_of_gt hk)]
      simp_rw [hb]
      exact ⟨fun h ⟨b,s⟩ => h b s, fun h b s => h (b,s)⟩
    rw [rankAt]
    unfold Gate212.compose
    rw [htable, (gates d).rank_isolated _ _ h01]
    simp only [hiff]

def func (d : ℕ) (x : Coord gates d → Bool) : Bool :=
  decide (0 < rankAt gates d x)

theorem func_zero (d : ℕ) : func gates d (fun _ => false) = false := by
  simp [func, rankAt_zero]

def rowBlock {d : ℕ} (w : RowPath gates d) : Finset (Coord gates d) :=
  Finset.univ.map
    ⟨fun b => (coordEquiv gates d).symm (w,b),
      fun _ _ h => congrArg Prod.snd ((coordEquiv gates d).symm.injective h)⟩

@[simp] theorem mem_rowBlock {d : ℕ} (w : RowPath gates d) (p : Coord gates d) :
    p ∈ rowBlock gates w ↔ (coordEquiv gates d p).1 = w := by
  unfold rowBlock
  constructor
  · intro hp
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hp
    change (coordEquiv gates d).symm (w,b) = p at hb
    simpa using (congrArg (fun q => (coordEquiv gates d q).1) hb).symm
  · intro hp
    apply Finset.mem_map.mpr
    refine ⟨(coordEquiv gates d p).2, Finset.mem_univ _, ?_⟩
    change (coordEquiv gates d).symm (w, (coordEquiv gates d p).2) = p
    rw [← hp, Prod.eta, (coordEquiv gates d).symm_apply_apply]

theorem card_rowBlock {d : ℕ} (w : RowPath gates d) :
    (rowBlock gates w).card = socketCount gates d := by
  simp [rowBlock, card_socketPath]

theorem rowBlock_nonempty {d : ℕ} (w : RowPath gates d) : (rowBlock gates w).Nonempty := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (SocketPath gates d))
  refine ⟨(coordEquiv gates d).symm (w,s), (mem_rowBlock _ _ _).2 ?_⟩
  simp

theorem rowBlock_ne {d : ℕ} {v w : RowPath gates d} (hne : v ≠ w) :
    Disjoint (rowBlock gates v) (rowBlock gates w) := by
  exact Finset.disjoint_left.mpr fun p hv hw =>
    hne (((mem_rowBlock gates v p).mp hv).symm.trans ((mem_rowBlock gates w p).mp hw))

theorem rowBlock_injective (d : ℕ) : Function.Injective (@rowBlock k gates d) := by
  intro v w h
  obtain ⟨p,hp⟩ := rowBlock_nonempty gates v
  exact ((mem_rowBlock _ _ _).mp hp).symm.trans ((mem_rowBlock _ _ _).mp (h ▸ hp))

theorem flip_zero_rowBlock {d : ℕ} (w : RowPath gates d) :
    flip (fun _ => false) (rowBlock gates w) = slice gates w (fun _ => true) := by
  funext p
  simp [flip, slice]

theorem func_blockSensitivityAt (hk : 0 < k) (d : ℕ) :
    rowCount gates d ≤ blockSensitivityAt (func gates d) (fun _ => false) := by
  classical
  let blocks := (Finset.univ : Finset (RowPath gates d)).image (rowBlock gates)
  have hcard : blocks.card = rowCount gates d := by
    simp [blocks, Finset.card_image_of_injective _ (rowBlock_injective gates d), card_rowPath]
  have disj : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B := by
    rintro A hA B hB hab
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    exact rowBlock_ne gates fun e => hab (congrArg _ e)
  have sensitive : ∀ B ∈ blocks, B.Nonempty ∧
      func gates d (flip (fun _ => false) B) ≠ func gates d (fun _ => false) := by
    intro B hB
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨rowBlock_nonempty _ _, ?_⟩
    simp [flip_zero_rowBlock, func, rankAt_slice gates hk, rankAt_zero, hk]
  let score (S : Finset (Finset (Coord gates d))) := if
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ func gates d (flip (fun _ => false) B) ≠
          func gates d (fun _ => false)) then S.card else 0
  have hscore : score blocks = blocks.card := if_pos ⟨disj,sensitive⟩
  calc
    rowCount gates d = blocks.card := hcard.symm
    _ = score blocks := hscore.symm
    _ ≤ Finset.univ.sup score := Finset.le_sup (f := score) (Finset.mem_univ blocks)
    _ ≤ blockSensitivityAt (func gates d) (fun _ => false) := by
      unfold blockSensitivityAt
      apply Finset.sup_mono_fun
      intro S _
      dsimp only [score]
      split_ifs <;> simp_all

theorem func_blockSensitivity (hk : 0 < k) (d : ℕ) :
    rowCount gates d ≤ blockSensitivity (func gates d) :=
  (func_blockSensitivityAt gates hk d).trans
    (Finset.le_sup (s := Finset.univ) (Finset.mem_univ (fun _ => false)))

theorem flip_on_slice {d : ℕ} (w : RowPath gates d) (b : SocketPath gates d) :
    flip (slice gates w (fun _ => true)) {(coordEquiv gates d).symm (w,b)} =
      slice gates w (fun c => decide (c ≠ b)) := by
  funext p
  cases hp : coordEquiv gates d p with
  | mk v c =>
    have he : p = (coordEquiv gates d).symm (v,c) := by
      rw [← hp, (coordEquiv gates d).symm_apply_apply]
    rw [he]
    by_cases hv : v = w <;> by_cases hc : c = b <;> simp [flip, slice, hv, hc]

theorem func_sensitivity (hk : 0 < k) (d : ℕ) :
    socketCount gates d ≤ sensitivity (func gates d) := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (RowPath gates d))
  let x := slice gates w (fun _ => true)
  have hacc : func gates d x = true := by
    simp [x, func, rankAt_slice gates hk, hk]
  have hsub : rowBlock gates w ⊆ Finset.univ.filter
      (fun i => func gates d (flip x {i}) ≠ func gates d x) := by
    intro p hp
    let b := (coordEquiv gates d p).2
    have hph := (mem_rowBlock _ _ _).mp hp
    have hpb : p = (coordEquiv gates d).symm (w,b) := by
      rw [← hph]
      simp [b]
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hacc, hpb]
    change func gates d (flip (slice gates w (fun _ => true)) { _ }) ≠ true
    rw [flip_on_slice]
    simp [func, rankAt_slice gates hk]
  calc
    socketCount gates d = (rowBlock gates w).card := (card_rowBlock gates w).symm
    _ ≤ sensitivityAt (func gates d) x := Finset.card_le_card hsub
    _ ≤ sensitivity (func gates d) :=
      Finset.le_sup (s := Finset.univ) (Finset.mem_univ x)

theorem bounds_base {up down : ℕ → ℕ → ℕ}
    (hu : ∀ i j, i ≤ j → j < k → 1 ≤ up i j)
    (hd : ∀ i, i < k → 1 ≤ down i (k - 1)) :
    BoundsProfile k (rankAt gates 0) up down := by
  have hcard (s : Finset (Coord gates 0)) : s.card ≤ 1 := by
    exact (Finset.card_le_univ _).trans (by simp)
  constructor
  · intro x i j hij hj _
    exact (hcard _).trans (hu i j hij hj)
  · intro x i j hij hj hr
    simp only [rankAt] at hr
    split at hr
    · have heq : j = k - 1 := by omega
      exact (hcard _).trans (by simpa [heq] using hd i (hij.trans_lt hj))
    · omega

end Mixed212

end

end Lean2144209

-- Source module: Exponent
namespace Lean2144209

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/- The integer comparison witnessing the strict rate gap. -/
theorem strict_power_gap :
    11582027 ^ (764 : ℕ) < (6015 ^ (4 : ℕ)) ^ (357 : ℕ) := by
  decide +kernel

/- The constant in the sensitivity estimate is absorbed at a sufficiently
large depth. This statement also records divergence of sensitivity explicitly. -/
theorem gap_from_periodic_bounds (s bs : ℕ → ℕ) (C : ℕ)
    (hlower : ∀ m, 16 ^ m ≤ s m)
    (hupper : ∀ m, s m ≤ C * 11582027 ^ m)
    (hblock : ∀ m, (6015 ^ 4) ^ m ≤ bs m)
    (S : ℕ) (hS : 2 ≤ S) :
    ∃ m, S ≤ s m ∧ (s m : ℝ) ^ (2.14001 : ℝ) ≤ (bs m : ℝ) := by
  let r : ℝ := (11582027 : ℝ) ^ (764 : ℕ)
  let b : ℝ := ((6015 : ℝ) ^ (4 : ℕ)) ^ (357 : ℕ)
  have rpos : 0 < r := by positivity
  have hrb : r < b := by
    change (11582027 : ℝ) ^ (764 : ℕ) < ((6015 : ℝ) ^ (4 : ℕ)) ^ (357 : ℕ)
    exact_mod_cast strict_power_gap
  have hratio : 1 < b / r := (one_lt_div rpos).mpr hrb
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((C : ℝ) ^ (764 : ℕ)) hratio
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (S : ℝ) (show 1 < (16 : ℝ) by norm_num)
  let m := max M N
  have habsorb : (C : ℝ) ^ (764 : ℕ) ≤ (b / r) ^ m :=
    hM.le.trans (pow_le_pow_right₀ hratio.le (le_max_left _ _))
  have hv : (C : ℝ) ^ (764 : ℕ) * r ^ m ≤ b ^ m := by
    exact (le_div_iff₀ (pow_pos rpos m)).mp (by simpa only [div_pow] using habsorb)
  have hm : S ≤ s m := by
    have L : (S : ℝ) ≤ (16 : ℝ) ^ m :=
      hN.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    exact le_trans (by exact_mod_cast L) (hlower m)
  have hs1 : 1 ≤ (s m : ℝ) :=
    le_trans (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) (by exact_mod_cast hS.trans hm)
  have hs : (s m : ℝ) ≤ (C : ℝ) * (11582027 : ℝ) ^ m := by exact_mod_cast hupper m
  have hb : ((6015 : ℝ) ^ (4 : ℕ)) ^ m ≤ (bs m : ℝ) := by exact_mod_cast hblock m
  have hp : (s m : ℝ) ^ (764 : ℕ) ≤ (bs m : ℝ) ^ (357 : ℕ) := by
    calc
      (s m : ℝ) ^ (764 : ℕ) ≤ ((C : ℝ) * (11582027 : ℝ) ^ m) ^ (764 : ℕ) := by
        gcongr
      _ = (C : ℝ) ^ (764 : ℕ) * r ^ m := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 764, pow_mul]
      _ ≤ b ^ m := hv
      _ = (((6015 : ℝ) ^ (4 : ℕ)) ^ m) ^ (357 : ℕ) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm 357 m, pow_mul]
      _ ≤ (bs m : ℝ) ^ (357 : ℕ) := by gcongr
  have hx : (s m : ℝ) ^ ((764 : ℝ) / 357) ≤ (bs m : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (s m : ℝ) ^ (764 : ℕ))
      hp (by positivity : 0 ≤ ((357 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide : (357 : ℕ) ≠ 0)] at h
    simpa only [← Real.rpow_natCast_mul (by positivity : 0 ≤ (s m : ℝ)),
      div_eq_mul_inv, Nat.cast_ofNat] using h
  exact ⟨m, hm, (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)).trans hx⟩

end Lean2144209

-- Source module: CampaignBridge
namespace Lean2144209

theorem flip_campaign {I : Type} [DecidableEq I] (x : I → Bool) (A : Finset I) :
    OAI.Paper320.flip x A = flip x A := by
  funext i
  by_cases h : i ∈ A <;> simp [OAI.Paper320.flip, flip, h]

theorem sensitivity_campaign {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) :
    OAI.Paper320.sensitivity f = sensitivity f := by
  classical
  unfold OAI.Paper320.sensitivity sensitivity
  refine Finset.sup_congr (by ext; simp) ?_
  intro x _
  unfold OAI.Paper320.sensitivityAt sensitivityAt
  simp only [flip_campaign]

theorem blockSensitivity_campaign {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : OAI.Paper320.blockSensitivity f = blockSensitivity f := by
  classical
  unfold OAI.Paper320.blockSensitivity blockSensitivity
  refine Finset.sup_congr (by ext; simp) ?_
  intro x _
  unfold OAI.Paper320.blockSensitivityAt blockSensitivityAt
  refine Finset.sup_congr (by ext; simp) ?_
  intro C _
  simp only [flip_campaign]

end Lean2144209

-- Source module: Numeric144Reset
namespace Lean2144209.Numeric212

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem resetChecked : ∀ i j : Fin 12, i ≤ j →
    1 ≤ up 0 i j ∧ (if j.val = 11 then 1 else 0) ≤ down 0 i j ∧
    up 5 i j ≤ resetFactor * up 0 i j ∧ down 5 i j ≤ resetFactor * down 0 i j := by
  decide +kernel

theorem reset_entries {i j : Nat} (hij : i ≤ j) (hj : j < 12) :
    1 ≤ up 0 i j ∧ (if j = 11 then 1 else 0) ≤ down 0 i j ∧
    up 5 i j ≤ resetFactor * up 0 i j ∧ down 5 i j ≤ resetFactor * down 0 i j :=
  resetChecked ⟨i, hij.trans_lt hj⟩ ⟨j, hj⟩ hij

theorem reset_positive : 1 < resetFactor := by decide +kernel

set_option exponentiation.threshold 3000000 in
theorem power_comparison : resetFactor ^ 134013 < blockFactor ^ 62500 := by decide +kernel

end Lean2144209.Numeric212

-- Source module: Endpoint212
namespace Lean2144209

open scoped Classical
noncomputable section

namespace Mixed212

/- Extending a prefix by a shifted repetition multiplies the number of rows. -/
theorem rowCount_shift {k : ℕ} (gates : ℕ → Gate212 k) (p d : ℕ)
    (shift : ∀ i, gates (p+i) = gates i) :
    rowCount gates (p+d) = rowCount gates d * rowCount gates p := by
  induction d with
  | zero => simp [rowCount]
  | succ d ih =>
    have hcard : Fintype.card (gates (p+d)).Row = Fintype.card (gates d).Row :=
      congrArg (fun g : Gate212 k => Fintype.card g.Row) (shift d)
    rw [← Nat.add_assoc, rowCount, rowCount, hcard, ih, Nat.mul_assoc]

/- Extending a prefix by a shifted repetition multiplies the number of sockets. -/
theorem socketCount_shift {k : ℕ} (gates : ℕ → Gate212 k) (p d : ℕ)
    (shift : ∀ i, gates (p+i) = gates i) :
    socketCount gates (p+d) = socketCount gates d * socketCount gates p := by
  induction d with
  | zero => simp [socketCount]
  | succ d ih =>
    have hcard : Fintype.card (gates (p+d)).Socket = Fintype.card (gates d).Socket :=
      congrArg (fun g : Gate212 k => Fintype.card g.Socket) (shift d)
    rw [← Nat.add_assoc, socketCount, socketCount, hcard, ih, Nat.mul_assoc]

end Mixed212

/- Number of block choices in two periods. -/
abbrev blockFactor212 : ℕ := Numeric212.blockFactor

/- Integer envelope of the profile scaling after two periods. -/
abbrev sensitivityFactor212 : ℕ := Numeric212.resetFactor

open Mixed212 in
/- Sound profile transitions for one five-gate period. -/
structure Certificate212 where
  stages : Fin 5 → Gate212 12
  up : ℕ → ℕ → ℕ → ℕ
  down : ℕ → ℕ → ℕ → ℕ
  seedUp : ∀ i j, i ≤ j → j < 12 → 1 ≤ up 0 i j
  seedDown : ∀ i, i < 12 → 1 ≤ down 0 i 11
  transfers : ∀ t : Fin 5,
    (stages t).StageTransfer
      (up t.val) (down t.val) (up (t.val+1)) (down (t.val+1))
  resetUp : ∀ i j, i ≤ j → j < 12 → up 5 i j ≤ sensitivityFactor212 * up 0 i j
  resetDown : ∀ i j, i ≤ j → j < 12 → down 5 i j ≤ sensitivityFactor212 * down 0 i j
  rows : blockFactor212 ≤ rowCount (fun d => stages ⟨d % 5, Nat.mod_lt _ (by decide)⟩) 5
  sockets : 2 ≤ socketCount (fun d => stages ⟨d % 5, Nat.mod_lt _ (by decide)⟩) 5

namespace Certificate212

open Mixed212

def gates (cert : Certificate212) (d : ℕ) : Gate212 12 :=
  cert.stages ⟨d % 5, Nat.mod_lt d (by decide)⟩

theorem gates_periodic (cert : Certificate212) (m d : ℕ) :
    cert.gates (5*m+d) = cert.gates d := by
  unfold gates
  congr 1
  apply Fin.ext
  change (5*m+d) % 5 = d % 5
  omega

theorem step (cert : Certificate212) (d C : ℕ)
    (before : BoundsProfile 12 (Mixed212.rankAt cert.gates d)
      (fun i j => C * cert.up (d%5) i j) (fun i j => C * cert.down (d%5) i j)) :
    BoundsProfile 12 (Mixed212.rankAt cert.gates (d+1))
      (fun i j => C * cert.up (d%5+1) i j) (fun i j => C * cert.down (d%5+1) i j) := by
  let t : Fin 5 := ⟨d % 5, Nat.mod_lt d (by decide)⟩
  have T : (cert.gates d).StageTransfer
      (cert.up (d%5)) (cert.down (d%5)) (cert.up (d%5+1)) (cert.down (d%5+1)) :=
    cert.transfers t
  exact T (Mixed212.rankAt cert.gates d) C (Mixed212.rankAt_le cert.gates d) before

theorem bounds_at_period (cert : Certificate212) (m : ℕ) :
    BoundsProfile 12 (Mixed212.rankAt cert.gates (5*m))
      (fun i j => sensitivityFactor212 ^ m * cert.up 0 i j)
      (fun i j => sensitivityFactor212 ^ m * cert.down 0 i j) := by
  induction m with
  | zero => simpa using bounds_base cert.gates cert.seedUp (by simpa using cert.seedDown)
  | succ m ih =>
    let C := sensitivityFactor212 ^ m
    have iterate (t : ℕ) (ht : t ≤ 5) :
        BoundsProfile 12 (Mixed212.rankAt cert.gates (5*m+t))
          (fun i j => C * cert.up t i j) (fun i j => C * cert.down t i j) := by
      induction t with
      | zero => simpa [C] using ih
      | succ t iH =>
        have hm : (5*m+t) % 5 = t := by omega
        have st := cert.step (5*m+t) C
        rw [hm] at st
        exact st (iH (by omega))
    have h := iterate 5 (by decide)
    rw [show 5*m+5 = 5*(m+1) by omega] at h
    apply h.mono
    · intro i j hij hj
      simpa [C, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left C (cert.resetUp i j hij hj)
    · intro i j hij hj
      simpa [C, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left C (cert.resetDown i j hij hj)

def prefactor (cert : Certificate212) : ℕ :=
  max (cert.up 0 0 0) ((Finset.range 12).sup (cert.down 0 0))

theorem sensitivity_upper (cert : Certificate212) (m : ℕ) :
    sensitivity (func cert.gates (5*m)) ≤ cert.prefactor * sensitivityFactor212 ^ m := by
  have hu : sensitivityFactor212 ^ m * cert.up 0 0 0 ≤ cert.prefactor * sensitivityFactor212 ^ m := by
    rw [Nat.mul_comm cert.prefactor]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  have hd : ∀ j < 12, sensitivityFactor212 ^ m * cert.down 0 0 j ≤
      cert.prefactor * sensitivityFactor212 ^ m := by
    intro j hj
    have hb : cert.down 0 0 j ≤ (Finset.range 12).sup (cert.down 0 0) :=
      Finset.le_sup (f := cert.down 0 0) (Finset.mem_range.mpr hj)
    rw [Nat.mul_comm cert.prefactor]
    exact Nat.mul_le_mul_left _ (hb.trans (le_max_right _ _))
  exact BoundsProfile.sensitivity_le (cert.bounds_at_period m) (by decide)
    (Mixed212.rankAt_le cert.gates _) hu hd

theorem rows_at_period (cert : Certificate212) (m : ℕ) :
    blockFactor212 ^ m ≤ rowCount cert.gates (5*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 5*(m+1) = 5*m+5 by omega, rowCount_shift _ _ _ (cert.gates_periodic m), pow_succ']
    exact Nat.mul_le_mul cert.rows ih

theorem sockets_at_period (cert : Certificate212) (m : ℕ) :
    2 ^ m ≤ socketCount cert.gates (5*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 5*(m+1) = 5*m+5 by omega, socketCount_shift _ _ _ (cert.gates_periodic m), pow_succ']
    exact Nat.mul_le_mul cert.sockets ih

end Certificate212

set_option exponentiation.threshold 3000000 in
theorem strict_power_gap212 : sensitivityFactor212 ^ (134013 : ℕ) < blockFactor212 ^ (62500 : ℕ) :=
  Numeric212.power_comparison

theorem gap_from_periodic_bounds212 (s bs : ℕ → ℕ) (C : ℕ)
    (hlower : ∀ m, 2 ^ m ≤ s m)
    (hupper : ∀ m, s m ≤ C * sensitivityFactor212 ^ m)
    (hblock : ∀ m, blockFactor212 ^ m ≤ bs m)
    (S : ℕ) :
    ∃ m, S ≤ s m ∧ (s m : ℝ) ^ (2.144208 : ℝ) ≤ (bs m : ℝ) := by
  let r : ℝ := (sensitivityFactor212 : ℝ) ^ (134013 : ℕ)
  let b : ℝ := (blockFactor212 : ℝ) ^ (62500 : ℕ)
  have rpos : 0 < r := by dsimp [r, sensitivityFactor212, Numeric212.resetFactor]; positivity
  have hrb : r < b := by
    change (sensitivityFactor212 : ℝ) ^ (134013 : ℕ) < (blockFactor212 : ℝ) ^ (62500 : ℕ)
    exact_mod_cast strict_power_gap212
  have hratio : 1 < b / r := (one_lt_div rpos).mpr hrb
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((C : ℝ) ^ (134013 : ℕ)) hratio
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (S : ℝ) (show 1 < (2 : ℝ) by norm_num)
  let m := max M N
  have habsorb : (C : ℝ) ^ (134013 : ℕ) ≤ (b / r) ^ m :=
    hM.le.trans (pow_le_pow_right₀ hratio.le (le_max_left _ _))
  have hv : (C : ℝ) ^ (134013 : ℕ) * r ^ m ≤ b ^ m :=
    (le_div_iff₀ (pow_pos rpos m)).mp (by simpa only [div_pow] using habsorb)
  have hm : S ≤ s m := by
    have L : (S : ℝ) ≤ (2 : ℝ) ^ m :=
      hN.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    exact le_trans (by exact_mod_cast L) (hlower m)
  have hs : (s m : ℝ) ≤ (C : ℝ) * (sensitivityFactor212 : ℝ) ^ m := by
    exact_mod_cast hupper m
  have hb : (blockFactor212 : ℝ) ^ m ≤ (bs m : ℝ) := by exact_mod_cast hblock m
  have hp : (s m : ℝ) ^ (134013 : ℕ) ≤ (bs m : ℝ) ^ (62500 : ℕ) := by
    calc
      (s m : ℝ) ^ (134013 : ℕ) ≤ ((C : ℝ) * (sensitivityFactor212 : ℝ) ^ m) ^ (134013 : ℕ) := by
        gcongr
      _ = (C : ℝ) ^ (134013 : ℕ) * r ^ m := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 134013, pow_mul]
      _ ≤ b ^ m := hv
      _ = ((blockFactor212 : ℝ) ^ m) ^ (62500 : ℕ) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm 62500 m, pow_mul]
      _ ≤ (bs m : ℝ) ^ (62500 : ℕ) := by gcongr
  refine ⟨m, hm, ?_⟩
  have hsn : 0 ≤ (s m : ℝ) := Nat.cast_nonneg _
  have hbs : 0 ≤ (bs m : ℝ) := Nat.cast_nonneg _
  have h := Real.rpow_le_rpow (pow_nonneg hsn 134013) hp
    (by norm_num : 0 ≤ ((62500 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast hbs (by decide : (62500 : ℕ) ≠ 0)] at h
  have expEq : (2.144208 : ℝ) = (134013 : ℝ) * (62500 : ℝ)⁻¹ := by norm_num
  rw [expEq]
  simpa only [← Real.rpow_natCast_mul hsn, Nat.cast_ofNat] using h

theorem achieve_of_certificate212 (cert : Certificate212) :
    SensitivityCampaign.AchievesExponent (2.144208 : ℝ) := by
  intro ε εpos S hS
  let s := fun m => sensitivity (Mixed212.func cert.gates (5*m))
  let bs := fun m => blockSensitivity (Mixed212.func cert.gates (5*m))
  have sl : ∀ m, 2 ^ m ≤ s m := fun m =>
    (cert.sockets_at_period m).trans (Mixed212.func_sensitivity cert.gates (by decide) _)
  have bl : ∀ m, blockFactor212 ^ m ≤ bs m := fun m =>
    (cert.rows_at_period m).trans (Mixed212.func_blockSensitivity cert.gates (by decide) _)
  obtain ⟨m, hm, hx⟩ := gap_from_periodic_bounds212 s bs cert.prefactor sl cert.sensitivity_upper bl S
  let e := Fintype.equivFin (Mixed212.Coord cert.gates (5*m))
  let f := reindex e (Mixed212.func cert.gates (5*m))
  have hs_eq : sensitivity f = s m := sensitivity_reindex _ _
  have hb_ge : bs m ≤ blockSensitivity f := blockSensitivity_reindex_ge _ _
  have hs_ge : S ≤ OAI.Paper320.sensitivity f := by
    rw [sensitivity_campaign, hs_eq]
    exact hm
  have hs1 : (1 : ℝ) ≤ (OAI.Paper320.sensitivity f : ℝ) := by
    exact_mod_cast (show 1 ≤ OAI.Paper320.sensitivity f by omega)
  have hpow : (OAI.Paper320.sensitivity f : ℝ) ^ ((2.144208 : ℝ) - ε) ≤
      (OAI.Paper320.sensitivity f : ℝ) ^ (2.144208 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have hmain : (OAI.Paper320.sensitivity f : ℝ) ^ (2.144208 : ℝ) ≤
      (OAI.Paper320.blockSensitivity f : ℝ) := by
    rw [sensitivity_campaign, hs_eq, blockSensitivity_campaign]
    exact hx.trans (by exact_mod_cast hb_ge)
  exact ⟨Fintype.card (Mixed212.Coord cert.gates (5*m)), f, hs_ge, hpow.trans hmain⟩

end

end Lean2144209

-- Source module: ProfileCount
namespace Lean2144209

open scoped BigOperators

noncomputable def childRanks {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) (v : Fin N) (b : Bool) : ℕ :=
  rankAt a recipes d (childInput x v b)

theorem rankAt_succ_eq {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) :
    rankAt a recipes (d + 1) x = gateRank a (recipes d) (childRanks a recipes x) := rfl

/- Flipping a tree coordinate affects exactly one child input. -/
theorem childRanks_flip {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) (w v : Fin N) (c b : Bool) (p : Coord N d) :
    childRanks a recipes (flip x {(coordSuccEquiv (N := N) (d := d)).symm ((w,c),p)}) v b =
      if v = w ∧ b = c then rankAt a recipes d (flip (childInput x v b) {p})
      else childRanks a recipes x v b := by
  unfold childRanks
  change rankAt a recipes d (childInput (flip x {(Fin.cons w p.1, Fin.cons c p.2)}) v b) = _
  rw [childInput_flip_singleton]
  split <;> rfl

/- Charge the coordinates of an event through a finite collection of local
event sets. Several charges may cover the same coordinate. -/
theorem card_le_sum_of_cover {I L : Type*} [DecidableEq I] (events : Finset I)
    (labels : Finset L) (charge : L → Finset I)
    (cover : ∀ p ∈ events, ∃ l ∈ labels, p ∈ charge l) :
    events.card ≤ ∑ l ∈ labels, (charge l).card := by
  have h : events ⊆ labels.biUnion charge := fun p hp => Finset.mem_biUnion.mpr (cover p hp)
  exact (Finset.card_le_card h).trans Finset.card_biUnion_le

/- Counting an event after assigning a cost set of leaf flips to each socket. -/
theorem card_le_socket_sum {N d : ℕ} (events : Finset (Coord N (d + 1)))
    (charge : (Fin N × Bool) → Finset (Coord N d))
    (cover : ∀ v b p, (coordSuccEquiv (N := N) (d := d)).symm ((v,b),p) ∈ events →
      p ∈ charge (v,b)) :
    events.card ≤ ∑ s : Fin N × Bool, (charge s).card := by
  let e := coordSuccEquiv (N := N) (d := d)
  let embed (s : Fin N × Bool) : Coord N d ↪ Coord N (d + 1) :=
    ⟨fun p => e.symm (s,p), fun p q h => congrArg Prod.snd (e.symm.injective h)⟩
  have h := card_le_sum_of_cover events Finset.univ (fun s => (charge s).map (embed s)) ?_
  · simpa only [Finset.card_map] using h
  · intro p hp
    rcases hEq : e p with ⟨⟨v,b⟩,q⟩
    have hp' : e.symm ((v,b),q) = p := by rw [← hEq]; exact e.symm_apply_apply _
    refine ⟨(v,b), Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
    exact ⟨q, cover v b q (hp' ▸ hp), hp'⟩

end Lean2144209

-- Source module: Unary212
namespace Lean2144209.Unary212

open scoped Classical BigOperators

/- Unary predicates use positive thresholds, with the inactive input at rank zero. -/
structure Graph (V : Type) where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v

def countAt {V : Type} (g : Graph V) (t : Nat) (r : V → Nat) (v : V) : Nat :=
  Transfer.failures (g.out v) t r

abbrev softCount {V : Type} (g : Graph V) (s : Spec) := countAt g s.soft

abbrev hardCount {V : Type} (g : Graph V) (s : Spec) := countAt g s.hard

def rowWins {V : Type} (g : Graph V) (s : Spec) (r : V → Nat) (v : V) : Prop :=
  hardCount g s r v = 0 ∧ softCount g s r v ≤ s.quota ∧
    s.target (softCount g s r v) ≤ r v

def levelWins {V : Type} (g : Graph V) (s : Spec) (r : V → Nat) : Prop :=
  ∃ v, rowWins g s r v

noncomputable def rank {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) : Nat :=
  ((Finset.univ : Finset (Fin ko)).filter (fun j => levelWins g (recipe j) r)).sup
    fun j => j.val + 1

structure Valid (ki : Nat) (s : Spec) : Prop where
  soft_pos : 0 < s.soft
  soft_le_hard : s.soft ≤ s.hard
  target_pos : ∀ d, d ≤ s.quota → 0 < s.target d
  target_le : ∀ d, d ≤ s.quota → s.target d ≤ ki
  target_mono : ∀ d e, d ≤ e → e ≤ s.quota → s.target d ≤ s.target e

structure Ordered (weak strong : Spec) : Prop where
  soft_anti : strong.soft ≤ weak.soft
  hard_anti : strong.hard ≤ weak.hard
  quota_anti : strong.quota ≤ weak.quota
  target : ∀ b m, b ≤ (if weak.soft < strong.hard then m else 0) → m ≤ strong.quota →
    weak.target b ≤ strong.target m

def Nested {V : Type} {ko : Nat} (g : Graph V) (recipe : Fin ko → Spec) : Prop :=
  ∀ (r : V → Nat) (i j : Fin ko), i ≤ j → levelWins g (recipe j) r → levelWins g (recipe i) r

theorem countAt_antitone {V : Type} (g : Graph V) {s t : Nat} (h : s ≤ t)
    (r : V → Nat) (v : V) : countAt g t r v ≤ countAt g s r v :=
  Transfer.failures_antitone_cutoff h

theorem countAt_eq_zero {V : Type} (g : Graph V) {t : Nat} {r : V → Nat} {v : V} :
    countAt g t r v = 0 ↔ ∀ w ∈ g.out v, r w < t := by
  unfold countAt Transfer.failures
  simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem countAt_congr {V : Type} (g : Graph V) (t : Nat) {x y : V → Nat} (v : V)
    (h : ∀ w ∈ g.out v, x w = y w) :
    countAt g t x v = countAt g t y v :=
  Transfer.failures_congr h

theorem countAt_update_self {V : Type} [DecidableEq V] (g : Graph V) (t : Nat)
    (r : V → Nat) (v : V) (a : Nat) :
    countAt g t (Function.update r v a) v = countAt g t r v := by
  apply countAt_congr
  intro w hw
  have hn : w ≠ v := by rintro rfl; exact g.loopless _ hw
  simp [Function.update_of_ne hn]

theorem rowWins_congr {V : Type} (g : Graph V) (s : Spec) {x y : V → Nat} (v : V)
    (hv : x v = y v) (h : ∀ w ∈ g.out v, x w = y w) :
    rowWins g s x v ↔ rowWins g s y v := by
  simp only [rowWins, countAt_congr g s.soft v h, countAt_congr g s.hard v h, hv]

theorem rowWins_update_self {V : Type} [DecidableEq V] (g : Graph V) (s : Spec)
    (r : V → Nat) (v : V) (a : Nat) :
    rowWins g s (Function.update r v a) v ↔
      hardCount g s r v = 0 ∧ softCount g s r v ≤ s.quota ∧
        s.target (softCount g s r v) ≤ a := by
  simp [rowWins, countAt_update_self]

theorem rowWins_update_of_no_arc {V : Type} [DecidableEq V] (g : Graph V) (s : Spec)
    (r : V → Nat) {v w : V} (a : Nat) (hne : v ≠ w) (h : w ∉ g.out v) :
    rowWins g s (Function.update r w a) v ↔ rowWins g s r v := by
  refine rowWins_congr g s v (Function.update_of_ne hne _ _) ?_
  intro u hu
  have hne' : u ≠ w := by rintro rfl; exact h hu
  exact Function.update_of_ne hne' _ _

theorem rowWins_of_ordered {V : Type} (g : Graph V) {weak strong : Spec}
    (h : Ordered weak strong) {r : V → Nat} {v : V}
    (win : rowWins g strong r v) : rowWins g weak r v := by
  obtain ⟨hard, count, target⟩ := win
  have hb : softCount g weak r v ≤ softCount g strong r v :=
    countAt_antitone g h.soft_anti r v
  have hc : softCount g weak r v ≤ (if weak.soft < strong.hard then softCount g strong r v else 0) := by
    split
    · exact hb
    · exact (countAt_antitone g (by omega) r v).trans hard.le
  exact ⟨Nat.eq_zero_of_le_zero ((countAt_antitone g h.hard_anti r v).trans hard.le),
    hb.trans (count.trans h.quota_anti), (h.target _ _ hc count).trans target⟩

theorem nested_of_ordered {V : Type} {ko : Nat} (g : Graph V) (recipe : Fin ko → Spec)
    (ordered : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j)) : Nested g recipe :=
  fun _ i j h ⟨v, win⟩ => ⟨v, rowWins_of_ordered g (ordered i j h) win⟩

theorem rank_le {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) : rank g recipe r ≤ ko :=
  Finset.sup_le fun j _ => j.isLt

theorem le_rank_of_wins {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) (j : Fin ko) (h : levelWins g (recipe j) r) :
    j.val + 1 ≤ rank g recipe r :=
  Finset.le_sup (f := fun i : Fin ko => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem rank_eq_zero_of_no_wins {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) (h : ∀ j, ¬ levelWins g (recipe j) r) :
    rank g recipe r = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).elim)

theorem levelWins_iff_le_rank {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (hn : Nested g recipe) (r : V → Nat) (j : Fin ko) :
    levelWins g (recipe j) r ↔ j.val + 1 ≤ rank g recipe r := by
  refine ⟨le_rank_of_wins g recipe r j, fun high => ?_⟩
  by_contra low
  have bound : rank g recipe r ≤ j.val := by
    apply Finset.sup_le
    intro i hi
    exact lt_of_not_ge fun h => low (hn r j i h (Finset.mem_filter.mp hi).2)
  omega

theorem rank_zero {V : Type} [Fintype V] {ki ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (ok : ∀ j, Valid ki (recipe j)) :
    rank g recipe (fun _ => 0) = 0 := by
  apply rank_eq_zero_of_no_wins
  rintro j ⟨v, _, hq, ht⟩
  exact (Nat.not_le_of_lt ((ok j).target_pos _ hq)) ht

theorem rank_isolated {V : Type} [Fintype V] {ki ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (ok : ∀ j, Valid ki (recipe j)) (hk : 0 < ko)
    (v : V) (t : Nat) (ht : t = 0 ∨ t = ki) :
    rank g recipe (fun w => if w = v then t else 0) = if t = ki ∧ 0 < ki then ko else 0 := by
  classical
  by_cases h : t = ki ∧ 0 < ki
  · rw [if_pos h]
    refine le_antisymm (rank_le _ _ _) ?_
    let j : Fin ko := ⟨ko-1, by omega⟩
    have hj : j.val + 1 = ko := by dsimp [j]; omega
    apply hj.ge.trans (le_rank_of_wins _ _ _ j ?_)
    have hc (n : Nat) (hn : 0 < n) :
        countAt g n (fun w => if w = v then t else 0) v = 0 := by
      apply (countAt_eq_zero g).mpr
      intro w hw
      have ne : w ≠ v := by rintro rfl; exact g.loopless _ hw
      simp [ne, hn]
    refine ⟨v, ?_⟩
    have hs := hc (recipe j).soft (ok j).soft_pos
    have hh := hc (recipe j).hard ((ok j).soft_pos.trans_le (ok j).soft_le_hard)
    change countAt g (recipe j).hard _ v = 0 ∧ countAt g (recipe j).soft _ v ≤ _ ∧
      (recipe j).target (countAt g (recipe j).soft _ v) ≤ _
    rw [hh, hs]
    exact ⟨rfl, Nat.zero_le _, by simpa [h.1] using (ok j).target_le 0 (Nat.zero_le _)⟩
  · rw [if_neg h]
    have hz : t = 0 := by rcases ht with h0 | h0 <;> omega
    simp [hz, rank_zero g recipe ok]

def socketInput {V I : Type} (x : V × I → Bool) (v : V) (p : I) : Bool := x (v,p)

def socketRanks {V I : Type} (child : (I → Bool) → Nat) (x : V × I → Bool) (v : V) : Nat :=
  child (socketInput x v)

noncomputable def compose {V I : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (child : (I → Bool) → Nat) (x : V × I → Bool) : Nat :=
  rank g recipe (socketRanks child x)

theorem socketRanks_flip {V I : Type} [DecidableEq V] (child : (I → Bool) → Nat)
    (x : V × I → Bool) (v : V) (p : I) :
    socketRanks child (flip x {(v,p)}) =
      Function.update (socketRanks child x) v (child (flip (socketInput x v) {p})) := by
  funext w
  by_cases h : w = v
  · subst w
    rw [Function.update_self]
    unfold socketRanks
    congr 1
    funext q
    simp [flip, socketInput]
  · rw [Function.update_of_ne h]
    unfold socketRanks
    congr 1
    funext q
    simp [flip, socketInput, h]

theorem card_le_socket_sum {V I : Type} [Fintype V] (events : Finset (V × I))
    (charge : V → Finset I) (cover : ∀ v p, (v,p) ∈ events → p ∈ charge v) :
    events.card ≤ ∑ v : V, (charge v).card := by
  let embed (v : V) : I ↪ V × I := ⟨fun p => (v,p), fun p q h => congrArg Prod.snd h⟩
  have h := Lean2144209.card_le_sum_of_cover events Finset.univ (fun v => (charge v).map (embed v)) ?_
  · simpa only [Finset.card_map] using h
  · rintro ⟨v,p⟩ hp
    exact ⟨v, Finset.mem_univ _, Finset.mem_map.mpr ⟨p, cover v p hp, rfl⟩⟩

theorem profile_of_local {V I : Type} [Fintype V] [Fintype I] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (child : (I → Bool) → Nat) (up down : Nat → Nat → Nat)
    (hUp : ∀ (x : V × I → Bool) (i j : Fin ko), i ≤ j → ¬ levelWins g (recipe i) (socketRanks child x) →
      (rising (compose g recipe child) x j).card ≤ up i j)
    (hDown : ∀ (x : V × I → Bool) (i j : Fin ko), i ≤ j → rank g recipe (socketRanks child x) = j.val + 1 →
      (falling (compose g recipe child) x i).card ≤ down i j)
    : BoundsProfile ko (compose g recipe child) up down := by
  constructor
  · intro x i j hij hj hx
    exact hUp x ⟨i, hij.trans_lt hj⟩ ⟨j, hj⟩ hij
      (fun h => (Nat.not_le_of_lt hx) (le_rank_of_wins _ _ _ _ h))
  · intro x i j hij hj hx
    exact hDown x ⟨i, hij.trans_lt hj⟩ ⟨j, hj⟩ hij hx

end Lean2144209.Unary212

-- Source module: Growth144Unary
namespace Lean2144209

open scoped Classical

namespace Gate212

/- Treat a unary row as a row with one socket. -/
noncomputable def ofUnary {V : Type} [Fintype V] [Nonempty V] {k : ℕ}
    (g : Unary212.Graph V) (recipe : Fin k → Unary212.Spec)
    (hk : 0 < k) (valid : ∀ j, Unary212.Valid k (recipe j)) : Gate212 k where
  Row := V
  Socket := Unit
  rank := fun r => Unary212.rank g recipe (fun v => r v ())
  rank_le := fun r => Unary212.rank_le g recipe _
  rank_zero := Unary212.rank_zero g recipe valid
  rank_isolated := by
    intro v r h
    have hUnit : (∀ s : Unit, r s = k) ↔ r () = k :=
      ⟨fun f => f (), fun f s => by cases s; exact f⟩
    simpa [hk, hUnit] using Unary212.rank_isolated g recipe valid hk v (r ()) (h ())

theorem stageTransfer_ofUnary {V : Type} [Fintype V] [Nonempty V] {k : ℕ}
    (g : Unary212.Graph V) (recipe : Fin k → Unary212.Spec)
    (hk : 0 < k) (valid : ∀ j, Unary212.Valid k (recipe j))
    {up down up' down' : ℕ → ℕ → ℕ}
    (transfer : ∀ {I : Type} [Fintype I] (child : (I → Bool) → ℕ) (C : ℕ),
      (∀ x, child x ≤ k) →
      BoundsProfile k child (fun i j => C * up i j) (fun i j => C * down i j) →
      BoundsProfile k (Unary212.compose g recipe child)
        (fun i j => C * up' i j) (fun i j => C * down' i j)) :
    (ofUnary g recipe hk valid).StageTransfer up down up' down' := by
  intro I _ child C hchild before
  let e : V × I ≃ (V × Unit) × I :=
    { toFun := fun (v,i) => ((v,()),i)
      invFun := fun ((v,_),i) => (v,i)
      left_inv := by rintro ⟨v,i⟩; rfl
      right_inv := by rintro ⟨⟨v,⟨⟩⟩,i⟩; rfl }
  exact (transfer child C hchild before).reindex_rank e

end Gate212

end Lean2144209

-- Source module: Growth144Paired
namespace Lean2144209.Gate212

open scoped Classical

/- A paired gate has one socket selected by each Boolean value. -/
noncomputable def ofPaired {N k : ℕ} [Nonempty (Fin N)]
    (a : Paired212.Arena N) (recipe : Fin k → RowSpec)
    (hk : 0 < k) (valid : ∀ j, BlockValid (k := k) (recipe j)) : Gate212 k where
  Row := Fin N
  Socket := Bool
  rank := Paired212.gateRank a recipe
  rank_le := Paired212.gateRank_le a recipe
  rank_zero := Paired212.gateRank_zero a recipe valid
  rank_isolated := by
    intro v r h
    have hBool : (∀ b : Bool, r b = k) ↔ r false = k ∧ r true = k :=
      ⟨fun f => ⟨f _, f _⟩, fun f b => by cases b; exact f.1; exact f.2⟩
    simp only [hBool]
    have he : (fun (w : Fin N) s => if w = v then r s else 0) =
        (fun w s => @ite ℕ (w = v) (Classical.propDecidable _) (r s) 0) := by
      funext w s
      by_cases hw : w = v <;> simp [hw]
    rw [← he]
    exact Paired212.gateRank_isolated a recipe valid hk v r h

end Lean2144209.Gate212

-- Source module: Graph144PaleyBase
/-! The order-2699 graph and the properties used by the unary stage. -/
namespace Lean2144209.Graph212

abbrev Paley := ZMod 2699

def squareMask : Nat := 0x23b4358ff5c82b4155890b6ff6619fb988c86a38bf35925511c786ac284420382f3a1b3e9667a07e3445a1d97ca2d88da9bc4a943e92731ea26adadaa7ffb56be705a076a835f1572dc2d6d137fe8417e0ca8b8922bc587c850a66a6082e6e592329254eda636dceb40369a3c0f5e91723a7c62619764d7222d5011431cd82204791fadc73ef81c3367bf0cc41ac9985a30c1ee359c359a8b08141136bcbb88442ba5f623e607f39a3a6301f983b905a2bddee22c29377d7ef2ea653c653887cf3a5e66ca7dccf021933c7e0831c4a0761dfbbe4c73d77f54bbb14d91679b9c1a3b176850fc3a693fd28c4939a48d5b6b3b65898bef9a99af5ec1e5c2bb6e2eacf817de80137494bc4b157053ea91fa5f182952001aa4a4a9ba8731b683d6adc26a4ee4bac1647a5dd381fa19968327a30be3fbddebca9e1c7755b65302e3a9ecee62067990092f6e557d2bec500e53d23a

def paleyEdge (x y : Paley) : Prop := squareMask.testBit (y-x).val = true

instance : DecidableRel paleyEdge :=
  fun x y => inferInstanceAs (Decidable (squareMask.testBit (y-x).val = true))

def paleyOut (x : Paley) : Finset Paley := Finset.univ.filter (paleyEdge x)

theorem paleyGiven (x y : Paley) :
    y ∈ paleyOut x ↔ squareMask.testBit (y-x).val = true := by
  simp [paleyOut,paleyEdge]

theorem paleyOut_loopless (x : Paley) : x ∉ paleyOut x :=
  (SensitivityCampaign.paleyBounds2699 paleyOut paleyGiven).1 x

theorem paleyOut_card (x : Paley) : (paleyOut x).card = 1349 :=
  (SensitivityCampaign.paleyBounds2699 paleyOut paleyGiven).2.1 x

theorem paleyTournament (x y : Paley) (h : x ≠ y) :
    y ∈ paleyOut x ↔ x ∉ paleyOut y :=
  (SensitivityCampaign.paleyBounds2699 paleyOut paleyGiven).2.2.1 x y h

theorem paleyRemoteMoments (H : Finset Paley) (h : H.card ≤ 3) :
    (Finset.univ.filter (fun v => ∀ w ∈ H, v ∈ paleyOut w)).card ≤
      (match H.card with | 0 => 2699 | 1 => 1349 | 2 => 674 | _ => 349) :=
  (SensitivityCampaign.paleyBounds2699 paleyOut paleyGiven).2.2.2.1 H h

theorem paleyRemoteTriangle (H : Finset Paley) (h : H.card = 3)
    (hout : ∀ v ∈ H, (paleyOut v ∩ H).card ≤ 1) :
    (Finset.univ.filter (fun v => v ∉ H ∧ (paleyOut v ∩ H).card ≤ 1)).card ≤ 1372 :=
  (SensitivityCampaign.paleyBounds2699 paleyOut paleyGiven).2.2.2.2 H h hout

end Lean2144209.Graph212

-- Source module: Packing
/-
The fixed-coordinate equivalence and the arc-cardinality argument below adapt
code copyright (c) 2026 OpenAI and Samuel Schlesinger, licensed under the
Apache License, Version 2.0. The source modules are FixedCoordinates.lean and
TournamentCounts.lean in CslibFrontier.Computability.QueryComplexity.
SensitivitySeparation.Internal, derived from OpenAI revision
adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

/-! A first-moment packing bound on 401 groups and its directed-graph lift.
The fixed-coordinate equivalence and arc-counting calculation adapt the OpenAI /
cslib sensitivity-separation development (Apache 2.0). -/

set_option maxRecDepth 8192

namespace Lean2144209

open scoped BigOperators

section ArcCount
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def internalArcs (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => R p.1 p.2)

theorem card_arcs (S : Finset V)
    (hasym : ∀ ⦃v w⦄, R v w → ¬ R w v)
    (htotal : ∀ ⦃v w⦄, v ≠ w → R v w ∨ R w v) :
    (internalArcs R S).card = S.card.choose 2 := by
  classical
  let U := internalArcs R S
  let W := (S ×ˢ S).filter fun p => R p.2 p.1
  have hd : Disjoint U W := Finset.disjoint_left.mpr fun _ hp hq =>
    hasym (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hu : U.disjUnion W hd = S.offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_disjUnion, U, W, internalArcs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hi,hj⟩,h⟩ | ⟨⟨hi,hj⟩,h⟩)
      · exact ⟨hi,hj,fun he => by subst j; exact hasym h h⟩
      · exact ⟨hi,hj,fun he => by subst j; exact hasym h h⟩
    · exact fun ⟨hi,hj,hne⟩ => (htotal hne).imp (⟨⟨hi,hj⟩, ·⟩) (⟨⟨hi,hj⟩, ·⟩)
  have hs : U.card = W.card := Finset.card_equiv (Equiv.prodComm V V) fun p => by
    simp only [U, W, internalArcs, Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply]
    tauto
  have hc := congrArg Finset.card hu
  rw [Finset.card_disjUnion, ← hs, Finset.offDiag_card] at hc
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  change U.card = _
  omega

theorem sum_outdegree (S : Finset V) :
    ∑ v ∈ S, (S.filter (R v)).card = (internalArcs R S).card := by
  simp only [internalArcs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

end ArcCount

noncomputable def fixedEquiv {α β : Type*} [DecidableEq α] (s : Finset α)
    (v : α → β) : {f : α → β // ∀ i ∈ s, f i = v i} ≃ ({i : α // i ∉ s} → β) where
  toFun f i := f.val i.val
  invFun f := ⟨fun i => if h : i ∈ s then v i else f ⟨i,h⟩, by
    intro i hi; simp [hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi, f.property i hi]
    · simp [hi]
  right_inv f := by funext i; simp [i.property]

theorem card_fixed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (s : Finset α) (v : α → β) [DecidablePred (fun f : α → β => ∀ i ∈ s, f i = v i)] :
    (Finset.univ.filter fun f : α → β => ∀ i ∈ s, f i = v i).card =
      Fintype.card β ^ (Fintype.card α - s.card) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fixedEquiv s v),
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]

abbrev Macro := Fin 401

/- A color is independently chosen for each unordered pair. For every 15 groups
and every assignment of target socket identities, some edge disagrees at its head. -/
theorem head_label_exists {X : Type*} [Fintype X] [DecidableEq X] (cardX : Fintype.card X = 401) (head : Finset X → X)
    (head_mem : ∀ e : Finset X, e.card = 2 → head e ∈ e) :
    ∃ L : Finset X → Bool, ∀ (S : Finset X) (c : X → Bool),
      (∀ e ∈ S.powersetCard 2, L e = c (head e)) → S.card ≤ 14 := by
  classical
  letI : DecidableEq (Finset X → Bool) := Classical.decEq _
  let I := (Finset.univ : Finset X).powersetCard 15
  let E := Fintype.card (Finset X)
  let allLabels : Finset (Finset X → Bool) := Finset.univ
  let event (s : Finset X) (c : s → Bool) :=
    allLabels.filter fun L : Finset X → Bool =>
      ∀ e ∈ s.powersetCard 2, L e = (if h : head e ∈ s then c ⟨head e,h⟩ else false)
  let bad := I.biUnion fun s => Finset.univ.biUnion (event s)
  have hcount (s : Finset X) (hs : s ∈ I) (c : s → Bool) :
      (event s c).card = 2 ^ (E-105) := by
    have h15 := (Finset.mem_powersetCard.mp hs).2
    change (Finset.univ.filter _).card = _
    rw [card_fixed]
    simp only [Fintype.card_bool, Finset.card_powersetCard, h15]
    rfl
  have hbad : bad.card ≤ (Nat.choose 401) 15 * 2^15 * 2^(E-105) := by
    calc
      bad.card ≤ ∑ s ∈ I, (Finset.univ.biUnion (event s)).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ I, ∑ _c : s → Bool, 2^(E-105) := by
        apply Finset.sum_le_sum; intro s hs
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => (hcount s hs c).le)
      _ = ∑ _s ∈ I, 2^15 * 2^(E-105) := by
        apply Finset.sum_congr rfl; intro s hs
        simp [Fintype.card_fun, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp [I, cardX, Nat.mul_assoc]
  have hbase : (Nat.choose 401) 15 * 2^15 < 2^105 := by
    have hb := Nat.descFactorial_le_pow 401 15
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hb
    have hfac : (Nat.factorial 15) = 1307674368000 := by decide
    rw [hfac] at hb
    norm_num1 at hb ⊢
    omega
  have hE : 105 ≤ E := by
    change 105 ≤ Fintype.card (Finset X)
    rw [Fintype.card_finset, cardX]; decide
  have htotal : bad.card < allLabels.card := by
    apply hbad.trans_lt
    calc
      (Nat.choose 401) 15 * 2^15 * 2^(E-105) < 2^105 * 2^(E-105) :=
        Nat.mul_lt_mul_of_pos_right hbase (by positivity)
      _ = 2^E := by rw [← pow_add]; exact congrArg (fun e : Nat => 2^e) (show 105+(E-105)=E by omega)
      _ = _ := by simp [allLabels, E]
  obtain ⟨L,hLuniv,hL⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨L,?_⟩
  intro S c hc
  by_contra! hlarge
  obtain ⟨s,hsub,h15⟩ := Finset.exists_subset_card_eq (show 15 ≤ S.card by omega)
  apply hL
  have hsI : s ∈ I := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h15⟩
  unfold bad
  rw [Finset.mem_biUnion]
  refine ⟨s, hsI, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨fun x : s => c x,Finset.mem_univ _,?_⟩
  unfold event
  rw [Finset.mem_filter]
  refine And.intro hLuniv ?_
  intro e he
  obtain ⟨hes,he2⟩ := Finset.mem_powersetCard.mp he
  have hh := hes (head_mem e he2)
  simpa [hh] using hc e (Finset.mem_powersetCard.mpr ⟨hes.trans hsub,he2⟩)


theorem macro_label_exists (head : Finset Macro → Macro)
    (head_mem : ∀ e : Finset Macro, e.card = 2 → head e ∈ e) :
    ∃ L : Finset Macro → Bool, ∀ (S : Finset Macro) (c : Macro → Bool),
      (∀ e ∈ S.powersetCard 2, L e = c (head e)) → S.card ≤ 14 :=
  head_label_exists (Fintype.card_fin 401) head head_mem

/- A subset of at most b outgoing failures per vertex has a (2b+1)-fold
packing loss. The argument greedily takes a vertex with at most b incoming
failures on the current subset and discards its immediate neighborhood. -/
theorem directed_packing {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (K b : Nat) (S : Finset V)
    (out : ∀ v ∈ S, (S.filter (R v)).card ≤ b)
    (ind : ∀ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) → I.card ≤ K) :
    S.card ≤ K * (2*b+1) := by
  classical
  induction K generalizing S with
  | zero =>
    by_contra! h
    have hpos : 0 < S.card := by simpa using h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    have H := ind {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
    simp at H
  | succ K ih =>
    by_cases hn : S.Nonempty
    · have transposed :
          ∑ v ∈ S, (S.filter fun x => R x v).card = ∑ v ∈ S, (S.filter (R v)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      have hinc : ∃ v ∈ S, (S.filter fun x => R x v).card ≤ b := by
        by_contra! hh
        have hl := Finset.sum_lt_sum_of_nonempty hn hh
        have hu := Finset.sum_le_sum out
        omega
      obtain ⟨v,hv,hin⟩ := hinc
      let D := insert v (S.filter (R v) ∪ S.filter (fun u => R u v))
      let T := S \ D
      have hTS : T ⊆ S := Finset.sdiff_subset
      have quiet {x : V} (hx : x ∈ T) : x ≠ v ∧ ¬ R v x ∧ ¬ R x v := by
        have h := (Finset.mem_sdiff.mp hx).2
        have hxS := hTS hx
        simpa [D, hxS] using h
      have hnot : v ∉ T := fun hvT => (quiet hvT).1 rfl
      have hTI (I : Finset V) (hi : I ⊆ T) (indI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) :
          I.card ≤ K := by
        have hI : v ∉ I := fun hvI => hnot (hi hvI)
        have hcap := ind (insert v I) (Finset.insert_subset hv (hi.trans hTS)) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hxx|hxi <;> rcases Finset.mem_insert.mp hy with hyy|hyi
          · exact (hxy (hxx.trans hyy.symm)).elim
          · subst x; exact (quiet (hi hyi)).2.1
          · subst y; exact (quiet (hi hxi)).2.2
          · exact indI _ hxi _ hyi hxy)
        rw [Finset.card_insert_of_notMem hI] at hcap
        omega
      have ht := ih T (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans
        (out x (hTS hx))) hTI
      have hD : D.card ≤ 2*b+1 :=
        (Finset.card_insert_le _ _).trans (by
          have hU := Finset.card_union_le (S.filter (R v)) (S.filter fun x => R x v)
          have ho := out v hv
          omega)
      have htotal : S.card ≤ T.card+D.card := Finset.card_le_card_sdiff_add_card
      rw [Nat.succ_mul]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


abbrev Physical := Fin 6015
abbrev Fiber := Fin 15

/- Half-circle tournament in the natural ordering of an odd-sized fiber. -/
def halfArc {n : Nat} (d : Nat) (x y : Fin n) : Prop :=
  (x.val < y.val ∧ y.val-x.val ≤ d) ∨ (y.val < x.val ∧ d < x.val-y.val)

instance {n d} (x y : Fin n) : Decidable (halfArc d x y) := by unfold halfArc; infer_instance

theorem halfArc_asymm {n d} {x y : Fin n} (h : halfArc d x y) : ¬halfArc d y x := by
  unfold halfArc at *; omega

theorem halfArc_total {n d} {x y : Fin n} (h : x ≠ y) : halfArc d x y ∨ halfArc d y x := by
  have hne : x.val ≠ y.val := fun hx => h (Fin.ext hx)
  unfold halfArc; omega

theorem halfArc_irrefl {n d} (x : Fin n) : ¬halfArc d x x := by simp [halfArc]

noncomputable def macroHead (e : Finset Macro) : Macro := by
  classical
  exact if h : ∃ z ∈ e, ∀ u ∈ e, u ≠ z → halfArc 200 u z then h.choose else 0

theorem macroHead_pair {x y : Macro} (h : halfArc 200 x y) : macroHead {x,y} = y := by
  classical
  have hx : x ≠ y := by rintro rfl; exact halfArc_irrefl _ h
  have H : ∃ z ∈ ({x,y} : Finset Macro), ∀ u ∈ ({x,y} : Finset Macro), u ≠ z → halfArc 200 u z := by
    refine ⟨y,by simp,?_⟩
    intro z hz hn; simp at hz; rcases hz with rfl|rfl
    · exact h
    · contradiction
  rw [macroHead, dif_pos H]
  rcases Finset.mem_insert.mp H.choose_spec.1 with he | he
  · have ht := H.choose_spec.2 y (by simp) (fun k => hx.symm (k.trans he))
    rw [he] at ht; exact (halfArc_asymm h ht).elim
  · exact Finset.mem_singleton.mp he

theorem macroHead_mem (e : Finset Macro) (he : e.card = 2) : macroHead e ∈ e := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp he
  rcases halfArc_total (d:=200) hxy with h|h
  · rw [macroHead_pair h]; simp
  · rw [Finset.pair_comm x y,macroHead_pair h]; simp

noncomputable def packingLabel : Finset Macro → Bool :=
  Classical.choose (macro_label_exists macroHead macroHead_mem)

theorem packingLabel_bound (S : Finset Macro) (c : Macro → Bool)
    (quiet : ∀ x ∈ S, ∀ y ∈ S, halfArc 200 x y → packingLabel {x,y} = c y) : S.card ≤ 14 := by
  apply (Classical.choose_spec (macro_label_exists macroHead macroHead_mem)) S c
  intro e he
  obtain ⟨hes,hecard⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hecard
  have hx : x ∈ S := hes (by simp)
  have hy : y ∈ S := hes (by simp)
  rcases halfArc_total (d:=200) hxy with h|h
  · rw [macroHead_pair h]; exact quiet x hx y hy h
  · rw [Finset.pair_comm x y, macroHead_pair h]; exact quiet y hy x hx h

def rowEquiv : Macro × Fiber ≃ Physical := finProdFinEquiv
def rowMacro (v : Physical) : Macro := (rowEquiv.symm v).1
def rowFiber (v : Physical) : Fiber := (rowEquiv.symm v).2
def outerNeighbors (v : Physical) : Finset (Macro × Fiber) :=
  (Finset.univ.filter (halfArc 200 (rowMacro v))) ×ˢ Finset.univ
def innerNeighbors (v : Physical) : Finset (Macro × Fiber) :=
  {rowMacro v} ×ˢ (Finset.univ.filter (halfArc 7 (rowFiber v)))
noncomputable def arena401 : Arena 6015 where
  arrows v := (outerNeighbors v ∪ innerNeighbors v).map rowEquiv.toEmbedding
  selector v w := if rowMacro v = rowMacro w then none else some (packingLabel {rowMacro v,rowMacro w})
  loopless v := by
    intro h
    rcases Finset.mem_union.mp (Finset.mem_map_equiv.mp h) with ho|hi
    · exact halfArc_irrefl _ (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    · exact halfArc_irrefl _ (Finset.mem_filter.mp (Finset.mem_product.mp hi).2).2

theorem arena401_arc (v w : Physical) : w ∈ arena401.arrows v ↔
    halfArc 200 (rowMacro v) (rowMacro w) ∨
      rowMacro w = rowMacro v ∧ halfArc 7 (rowFiber v) (rowFiber w) := by
  constructor
  · intro hm
    rcases Finset.mem_union.mp (Finset.mem_map_equiv.mp hm) with ho|hi
    · exact Or.inl (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    · obtain ⟨he,hf⟩ := Finset.mem_product.mp hi
      exact Or.inr ⟨Finset.mem_singleton.mp he,(Finset.mem_filter.mp hf).2⟩
  · intro h
    apply Finset.mem_map_equiv.mpr
    apply Finset.mem_union.mpr
    rcases h with ho|⟨he,hf⟩
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,Finset.mem_univ _⟩)
    · exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩)

theorem arena401_asymm {v w : Physical} (h : w ∈ arena401.arrows v) : v ∉ arena401.arrows w := by
  rw [arena401_arc] at *
  rintro (hra | ⟨he,hr⟩) <;> rcases h with h | ⟨he',h'⟩
  · exact halfArc_asymm h hra
  · rw [he'] at hra; exact halfArc_irrefl _ hra
  · rw [he] at h; exact halfArc_irrefl _ h
  · exact halfArc_asymm h' hr

theorem arena401_total {v w : Physical} (h : v ≠ w) :
    w ∈ arena401.arrows v ∨ v ∈ arena401.arrows w := by
  rw [arena401_arc, arena401_arc]
  by_cases hm : rowMacro v = rowMacro w
  · have hf : rowFiber v ≠ rowFiber w := by
      intro he; apply h; apply rowEquiv.symm.injective; exact Prod.ext hm he
    rcases halfArc_total (d:=7) hf with h|h
    · exact Or.inl (Or.inr ⟨hm.symm,h⟩)
    · exact Or.inr (Or.inr ⟨hm,h⟩)
  · rcases halfArc_total (d:=200) hm with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem halfArc_card {d : Nat} (v : Fin (2*d+1)) :
    (Finset.univ.filter (halfArc d v)).card = d := by
  let f : Fin d → Fin (2*d+1) := fun t => ⟨(v.val+t.val+1) % (2*d+1), Nat.mod_lt _ (by omega)⟩
  have hval (x : Nat) (hx : x < 2*(2*d+1)) :
      x % (2*d+1) = (if x < 2*d+1 then x else x-(2*d+1)) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : 2*d+1 ≤ x), Nat.mod_eq_of_lt (by omega)]
  have hf (t : Fin d) : (f t).val =
      if v.val+t.val+1 < 2*d+1 then v.val+t.val+1 else v.val+t.val+1-(2*d+1) :=
    hval _ (by omega)
  have finj : Function.Injective f := by
    intro t u he
    have hv := congrArg Fin.val he
    rw [hf,hf] at hv
    split_ifs at hv <;> apply Fin.ext <;> omega
  have hr : (Finset.univ.filter (halfArc d v)) = Finset.univ.image f := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,exists_true_left]
    constructor
    · rintro (⟨hu,hb⟩|⟨hu,hb⟩)
      · refine ⟨⟨u.val-v.val-1,by omega⟩,?_⟩
        apply Fin.ext; rw [hf]; split_ifs <;> simp_all <;> omega
      · refine ⟨⟨2*d+u.val-v.val,by omega⟩,?_⟩
        apply Fin.ext; rw [hf]; split_ifs <;> simp_all <;> omega
    · rintro ⟨t,rfl⟩; unfold halfArc; rw [hf]; split_ifs <;> omega
  rw [hr, Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin]

theorem arena401_slots (v : Physical) :
    (arena401.arrows v).card + ((arena401.arrows v).filter fun w => arena401.selector v w = none).card ≤ 3014 := by
  classical
  have ho : (outerNeighbors v).card = 3000 := by
    simp [outerNeighbors, halfArc_card (d:=200), Fiber]
  have hi : (innerNeighbors v).card = 7 := by
    simp [innerNeighbors, halfArc_card (d:=7)]
  have hd : (arena401.arrows v).card ≤ 3007 := by
    change ((outerNeighbors v ∪ innerNeighbors v).map _).card ≤ 3007
    rw [Finset.card_map]; have H := Finset.card_union_le (outerNeighbors v) (innerNeighbors v); omega
  have hm : ((arena401.arrows v).filter fun w => arena401.selector v w = none) ⊆
      (innerNeighbors v).map rowEquiv.toEmbedding := by
    intro w hw
    obtain ⟨hmem,hsel⟩ := Finset.mem_filter.mp hw
    have hsame : rowMacro v = rowMacro w := by
      by_contra hn
      simp [arena401, hn] at hsel
    rw [arena401_arc] at hmem
    rcases hmem with h | ⟨_,h⟩
    · rw [hsame] at h; exact (halfArc_irrefl _ h).elim
    · exact Finset.mem_map_equiv.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr hsame.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have hb := Finset.card_le_card hm
  rw [Finset.card_map,hi] at hb
  omega


theorem chosen_quiet {r : Bool → Nat} {g : Nat} (hi : g ≤ max (r false) (r true))
    {a : Bool} (ha : r a < g) : a = (if g ≤ r false then true else false) := by
  cases a <;> split_ifs <;> simp_all <;> omega

/- Every active row on a low-failure prefix can contribute at most once to a
coherent class. The OR on internal arrows prevents two representatives in one
group; the one selected socket on a cross arrow fixes the quiet sign. -/
theorem arena401_pack (s : RowSpec) (r : Physical → Bool → Nat) (S : Finset Physical) (b : Nat)
    (active : ∀ x ∈ S, s.guard ≤ max (r x false) (r x true))
    (low : ∀ x ∈ S, failCount arena401 s r x ≤ b) :
    S.card ≤ 14 * (2*b+1) := by
  classical
  let R (v w : Physical) := w ∈ arena401.arrows v ∧ s.guard ≤ readGuard (arena401.selector v w) (r w)
  apply directed_packing R 14 b S
  · intro v hv
    apply (Finset.card_le_card ?_).trans (low v hv)
    intro w hw
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hw).2
  intro I hI nonconflict
  have hinj : Set.InjOn rowMacro (I : Set Physical) := by
    intro x hx y hy he
    by_contra hn
    rcases arena401_total hn with h|h
    · apply nonconflict x hx y hy hn
      exact ⟨h,by simpa [arena401,he,readGuard] using active y (hI hy)⟩
    · apply nonconflict y hy x hx (Ne.symm hn)
      exact ⟨h,by simpa [arena401,he,readGuard] using active x (hI hx)⟩
  let G := I.image rowMacro
  let rep (g : Macro) := if hg : g ∈ G then (Finset.mem_image.mp hg).choose else (0 : Physical)
  have rep_val {g : Macro} (hg : g ∈ G) : rep g ∈ I ∧ rowMacro (rep g) = g := by
    simp only [rep,dif_pos hg]; exact (Finset.mem_image.mp hg).choose_spec
  let c (g : Macro) := if s.guard ≤ r (rep g) false then true else false
  have bound := packingLabel_bound G c (by
    intro x hx y hy hxy
    have rx := rep_val hx
    have ry := rep_val hy
    have ne : x ≠ y := by rintro rfl; exact halfArc_irrefl _ hxy
    have rne : rep x ≠ rep y := by intro eq; exact ne (rx.2.symm.trans ((congrArg rowMacro eq).trans ry.2))
    have har : rep y ∈ arena401.arrows (rep x) :=
      (arena401_arc _ _).mpr (Or.inl (by simpa [rx.2,ry.2] using hxy))
    have no := nonconflict (rep x) rx.1 (rep y) ry.1 rne
    have hquiet : r (rep y) (packingLabel {x,y}) < s.guard := by
      by_contra! hf
      apply no
      refine ⟨har,?_⟩
      simpa [arena401,rx.2,ry.2,ne,readGuard] using hf
    exact chosen_quiet (active (rep y) (hI ry.1)) hquiet)
  simpa only [G, Finset.card_image_of_injOn hinj] using bound

end Lean2144209

-- Source module: Paired144Arena
namespace Lean2144209.Paired212

open Graph212

section Physical
variable {G d : Nat} [NeZero G]

abbrev Rows (G d : Nat) := Fin (G * (2*d+1))

def rowEquiv : (ZMod G × Fin (2*d+1)) ≃ Rows G d :=
  (Equiv.prodCongr (ZMod.finEquiv G).toEquiv.symm (Equiv.refl _)).trans finProdFinEquiv

def rowGroup (v : Rows G d) : ZMod G := ((rowEquiv (G:=G) (d:=d)).symm v).1

def fiber (v : Rows G d) : Fin (2*d+1) := ((rowEquiv (G:=G) (d:=d)).symm v).2

def inner (v : Rows G d) : Finset (Rows G d × Bool) :=
  (({rowGroup v} ×ˢ Finset.univ.filter (halfArc d (fiber v))).map
    (rowEquiv (G:=G) (d:=d)).toEmbedding) ×ˢ Finset.univ

/- The external guard reads the socket indexed by the edge label. -/
def outer (g : Signed G) (v : Rows G d) : Finset (Rows G d × Bool) :=
  ((g.arrows (rowGroup v)) ×ˢ (Finset.univ : Finset (Fin (2*d+1)))).map
    ⟨fun w => (rowEquiv w, (g.label (w.1 - rowGroup v)).getD false),
      fun _ _ h => rowEquiv.injective (congrArg Prod.fst h)⟩

@[simp] theorem mem_inner {v w : Rows G d} {b : Bool} :
    (w,b) ∈ inner v ↔ rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
  simp only [inner, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_map_equiv,
    Finset.mem_singleton, rowGroup, fiber]
  exact and_congr_right fun _ => ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

@[simp] theorem mem_outer {g : Signed G} {v w : Rows G d} {b : Bool} :
    (w,b) ∈ outer g v ↔ g.label (rowGroup w - rowGroup v) = some b := by
  let p := (rowEquiv (G:=G) (d:=d)).symm w
  have hrow : rowEquiv p = w := Equiv.apply_symm_apply _ _
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
    have hp : u = p := rowEquiv.injective ((congrArg Prod.fst he).trans hrow.symm)
    subst u
    have hb : (g.label (p.1 - rowGroup v)).getD false = b := congrArg Prod.snd he
    have hs : (g.label (p.1 - rowGroup v)).isSome = true := g.mem_arrows.mp (Finset.mem_product.mp hu).1
    cases h : g.label (p.1 - rowGroup v) with
    | none => simp [h] at hs
    | some t =>
      change g.label (p.1 - rowGroup v) = _
      rw [h]
      simp only [h, Option.getD_some] at hb
      cases t <;> cases b <;> simp_all
  · intro h
    change g.label (p.1 - rowGroup v) = some b at h
    apply Finset.mem_map.mpr
    refine ⟨p, Finset.mem_product.mpr ⟨g.mem_arrows.mpr (by simp [h]), Finset.mem_univ _⟩, ?_⟩
    exact Prod.ext hrow (by
      change (g.label (p.1 - rowGroup v)).getD false = b
      simp [h])

def arena (g : Signed G) : Arena (G*(2*d+1)) where
  slots v := outer g v ∪ inner v
  loopless v b := by simp [g.label_zero, halfArc_irrefl]

@[simp] theorem mem_slots {g : Signed G} {v w : Rows G d} {b : Bool} :
    (w,b) ∈ (arena g).slots v ↔
      g.label (rowGroup w - rowGroup v) = some b ∨
        rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
  simp [arena]

theorem mem_arena_arrows {g : Signed G} {v w : Rows G d} :
    w ∈ arrows (arena g) v ↔
      rowGroup w ∈ g.arrows (rowGroup v) ∨
        rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
  rw [mem_arrows]
  simp only [mem_slots, Signed.mem_arrows]
  constructor
  · rintro ⟨b,h|h⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr h
  · rintro (h|h)
    · cases h : g.label (rowGroup w - rowGroup v) with
      | none => simp_all
      | some b => exact ⟨b,Or.inl rfl⟩
    · exact ⟨false,Or.inr h⟩

theorem arena_arrows_total {g : Signed G} {v w : Rows G d} (h : v ≠ w) :
    w ∈ arrows (arena g) v ∨ v ∈ arrows (arena g) w := by
  rw [mem_arena_arrows, mem_arena_arrows]
  by_cases eq : rowGroup v = rowGroup w
  · have hf : fiber v ≠ fiber w := by
      intro hf; exact h (rowEquiv.symm.injective (Prod.ext eq hf))
    rcases halfArc_total (d:=d) hf with ha|ha
    · exact Or.inl (Or.inr ⟨eq.symm, ha⟩)
    · exact Or.inr (Or.inr ⟨eq, ha⟩)
  · rcases g.arrows_total eq with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem arena_arrows_asymm {g : Signed G} {v w : Rows G d}
    (h : w ∈ arrows (arena g) v) : v ∉ arrows (arena g) w := by
  rw [mem_arena_arrows] at h ⊢
  rintro (h'|⟨h',a'⟩)
  · rcases h with h | ⟨he,_⟩
    · exact g.arrows_asymm h h'
    · rw [he] at h'; exact g.arrows_irrefl _ h'
  · rcases h with h | ⟨_,a⟩
    · rw [h'] at h; exact g.arrows_irrefl _ h
    · exact halfArc_asymm a a'

theorem arena_slots_card (g : Signed G) (v : Rows G d) :
    ((arena g).slots v).card = (G-1)/2 * (2*d+1) + 2*d := by
  change (outer g v ∪ inner v).card = _
  have dis : Disjoint (outer g v) (inner v) := by
    rw [Finset.disjoint_left]
    rintro ⟨w,b⟩ hw hi
    have he := (mem_inner.mp hi).1
    have hz := mem_outer.mp hw
    simp [he,g.label_zero] at hz
  rw [Finset.card_union_of_disjoint dis]
  simp [outer, inner, g.degree, halfArc_card, Nat.mul_comm]

end Physical

end Lean2144209.Paired212

-- Source module: Paired144Recipes
namespace Lean2144209.Paired212

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev ent (t : Fin 5) (i : Fin 12) := Numeric212.entries t.val i

def recipe (t : Nat) (i : Fin 12) : RowSpec := (Numeric212.entries t i).toRowSpec

theorem recipe_mod (t : Nat) : recipe (t % 5) = recipe t := by
  funext i
  simp only [recipe, Numeric212.entries, Nat.mod_mod]

theorem sizes : ∀ t : Fin 5, t.val ≠ 0 → ∀ i : Fin 12,
    (ent t i).lower.size ≤ 5 ∧ (ent t i).upper.size ≤ 5 ∧
    (ent t i).lo 0 < 12 ∧ (ent t i).hi 0 < 12 := by decide +kernel

theorem rowFacts : ∀ t : Fin 5, t.val ≠ 0 → ∀ (i : Fin 12) (d : Fin 5),
    let e := ent t i
    e.lo d ≤ e.lo (d.val+1) ∧ e.hi d ≤ e.hi (d.val+1) ∧
      e.guard ≤ e.lo d ∧ e.lo d ≤ e.hi d := by decide +kernel

theorem stepFacts : ∀ t : Fin 5, t.val ≠ 0 → ∀ i : Fin 11,
    let a := ent t i.castSucc
    let c := ent t i.succ
    c.guard ≤ a.guard ∧ c.quota ≤ a.quota ∧
    ∀ d : Fin 5, a.lo d ≤ c.lo d ∧ a.hi d ≤ c.hi d := by decide +kernel

theorem lo_after (e : Numeric.Entry) {d : Nat} (h : e.lower.size ≤ d) :
    e.lo d = 22 := dif_neg (Nat.not_lt.mpr h)

theorem hi_after (e : Numeric.Entry) {d : Nat} (h : e.upper.size ≤ d) :
    e.hi d = 22 := dif_neg (Nat.not_lt.mpr h)

theorem quota_lt (t : Fin 5) (ht : t.val ≠ 0) (i : Fin 12) : (ent t i).quota < 5 := by
  have hh := (sizes t ht i).1
  change (ent t i).lower.size - 1 < 5
  omega

theorem grade_mono (t : Fin 5) (ht : t.val ≠ 0) (i : Fin 12) :
    Monotone (ent t i).lo ∧ Monotone (ent t i).hi := by
  have along (d : Nat) : (ent t i).lo d ≤ (ent t i).lo (d+1) ∧
      (ent t i).hi d ≤ (ent t i).hi (d+1) := by
    by_cases h : d < 5
    · exact ⟨(rowFacts t ht i ⟨d,h⟩).1,(rowFacts t ht i ⟨d,h⟩).2.1⟩
    · have h1 : (ent t i).lower.size ≤ d := (sizes t ht i).1.trans (by omega)
      have h2 : (ent t i).upper.size ≤ d := (sizes t ht i).2.1.trans (by omega)
      rw [lo_after _ h1, lo_after _ (h1.trans (Nat.le_succ _)),
        hi_after _ h2, hi_after _ (h2.trans (Nat.le_succ _))]
      exact ⟨le_rfl,le_rfl⟩
  exact ⟨monotone_nat_of_le_succ fun d => (along d).1,
         monotone_nat_of_le_succ fun d => (along d).2⟩

theorem recipe_valid (d : Nat) (hd : d % 5 ≠ 0) (i : Fin 12) :
    BlockValid (k := 12) (recipe d i) := by
  let t : Fin 5 := ⟨d%5, Nat.mod_lt _ (by decide)⟩
  rw [← recipe_mod d]
  exact ⟨Nat.zero_lt_succ _, fun _ _ => Nat.zero_lt_succ _,
    (sizes t hd i).2.2.1, (sizes t hd i).2.2.2⟩

theorem recipe_regular (d : Nat) (hd : d % 5 ≠ 0) (i : Fin 12) :
    Transfer.Regular (recipe d i) := by
  let t : Fin 5 := ⟨d%5,Nat.mod_lt _ (by decide)⟩
  rw [← recipe_mod d]
  refine ⟨fun x y h => Nat.succ_le_succ ((grade_mono t hd i).1 h),
    fun x y h => Nat.succ_le_succ ((grade_mono t hd i).2 h),?_,?_⟩
  · intro e he
    exact Nat.succ_le_succ (rowFacts t hd i ⟨e,he.trans_lt (quota_lt t hd i)⟩).2.2.2
  · intro e he
    exact Nat.succ_le_succ (rowFacts t hd i ⟨e,he.trans_lt (quota_lt t hd i)⟩).2.2.1

theorem recipe_ordered (d : Nat) (hd : d % 5 ≠ 0) : RecipeOrdered (recipe d) := by
  let t : Fin 5 := ⟨d%5,Nat.mod_lt _ (by decide)⟩
  rw [← recipe_mod d]
  have mg : Antitone (fun i => (ent t i).guard) :=
    Fin.antitone_iff_succ_le.mpr fun i => (stepFacts t hd i).1
  have mq : Antitone (fun i => (ent t i).quota) :=
    Fin.antitone_iff_succ_le.mpr fun i => (stepFacts t hd i).2.1
  have ml (e : Fin 5) : Monotone (fun i => (ent t i).lo e) :=
    Fin.monotone_iff_le_succ.mpr fun i => ((stepFacts t hd i).2.2 e).1
  have mu (e : Fin 5) : Monotone (fun i => (ent t i).hi e) :=
    Fin.monotone_iff_le_succ.mpr fun i => ((stepFacts t hd i).2.2 e).2
  refine ⟨fun i j h => Nat.succ_le_succ (mg h), fun i j h => mq h, ?_, ?_⟩
  · intro i j hij x y hxy hy
    exact Nat.succ_le_succ (((grade_mono t hd i).1 hxy).trans
      (ml ⟨y,hy.trans_lt (quota_lt t hd j)⟩ hij))
  · intro i j hij x y hxy hy
    exact Nat.succ_le_succ (((grade_mono t hd i).2 hxy).trans
      (mu ⟨y,hy.trans_lt (quota_lt t hd j)⟩ hij))

theorem recipe_nested {N : Nat} (a : Arena N) (d : Nat) (hd : d % 5 ≠ 0) :
    LevelsNested a (recipe d) := levelsNested_of_ordered a _ (recipe_ordered d hd)

theorem recipe_entries (d : Nat) (hd : d % 5 ≠ 0) (i j : Fin 12) (hij : i ≤ j) :
    Transfer.OrderedEntries (recipe d i) (recipe d j) := by
  let h := recipe_ordered d hd
  exact ⟨h.guard_anti _ _ hij,h.quota_anti _ _ hij,
    fun e he => h.lower_mono _ _ hij e e le_rfl he,
    fun e he => h.upper_mono _ _ hij e e le_rfl he⟩

end Lean2144209.Paired212

-- Source module: Unary144LossData
namespace Lean2144209.Unary212

/- Look up a crossing bound at positive physical thresholds. An out-of-range
threshold yields no crossing. -/
theorem lossIntervals_nonempty {ko : Nat} {i j : Fin ko} (h : i ≤ j) :
    (lossIntervals i j).Nonempty :=
  ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, h, le_rfl⟩⟩

/- Minimize over rank intervals contained in the outer interval. -/
def loss {ko : Nat} (k D : Nat) (up down : Nat → Nat → Nat)
    (recipe : Fin ko → Spec) (i j : Fin ko) : Nat :=
  if h : i ≤ j then (lossIntervals i j).inf' (lossIntervals_nonempty h)
    (fun (a,b) => lossRaw k D up down (recipe a) (recipe b))
  else 0

end Lean2144209.Unary212

-- Source module: Graph144Caps
/-! Explicit numerical bounds for outneighborhood moments in the Paley tournament. -/
namespace Lean2144209.Graph212

end Lean2144209.Graph212

-- Source module: Numeric144Unary
namespace Lean2144209.Numeric212

open Numeric (maxN le_maxN)

/- Unary gate recipe with positive target ranks. -/
/- Promotion from exact old rank `r` to at least physical rank `target`. -/
/- Loss below a positive physical threshold from a fixed physical rank. -/
/- Loss below a physical threshold from any rank at least `base`. -/
theorem unaryDrop_le_tail {t threshold base r : Nat} (hb : base ≤ r) (hr : r ≤ 12) :
    unaryDrop t threshold r ≤ unaryTail t threshold base := by
  unfold unaryTail
  have h := le_maxN (fun off => unaryDrop t threshold (base + off)) (i := r-base) (by omega : r-base < 13-base)
  simpa only [show base+(r-base)=r by omega] using h

/- All own repairs below the strong soft cutoff. -/
/- All own repairs at or above the strong soft cutoff. -/
/- High own repairs that can be charged for one incoming soft failure. -/
theorem ordinaryLow_le {t : Nat} {a c : Unary212.Spec} {r : Nat}
    (hr : r < min (a.target 0) (c.target 0)) (hs : r < c.soft) :
    unaryRise t r (c.target 0) ≤ ordinaryLow t a c := by
  unfold ordinaryLow
  simpa only [if_pos hs] using
    (le_maxN (fun r => if r < c.soft then unaryRise t r (c.target 0) else 0) hr)

theorem ordinaryHigh_le {t : Nat} {a c : Unary212.Spec} {r : Nat}
    (hr : r < min (a.target 0) (c.target 0)) (hs : c.soft ≤ r) :
    unaryRise t r (c.target 0) ≤ ordinaryHigh t a c := by
  unfold ordinaryHigh
  simpa only [if_pos hs] using
    (le_maxN (fun r => if c.soft ≤ r then unaryRise t r (c.target 0) else 0) hr)

theorem ordinaryMarked_le {t : Nat} {a c : Unary212.Spec} {r : Nat}
    (hr : r < min (a.target 0) (c.target 0)) (hs : c.soft ≤ r)
    (hn : unaryRise t r (c.target 0) ≠ 0) :
    unaryRise t r (c.target 0) + (if a.soft ≤ r then unaryDrop t c.soft r else 0) ≤
      ordinaryMarked t a c := by
  unfold ordinaryMarked
  have h := le_maxN (fun r =>
    let fee := unaryRise t r (c.target 0)
    if c.soft ≤ r ∧ fee ≠ 0 then fee + (if a.soft ≤ r then unaryDrop t c.soft r else 0) else 0) hr
  simpa only [if_pos (show c.soft ≤ r ∧ unaryRise t r (c.target 0) ≠ 0 from ⟨hs,hn⟩)] using h

/- Normalized low-head cap with the special directed-triangle majority case. -/
/- Fee in a feasible ordinary state after charging each head and each donor. -/
/- Maximize the fee over the small integer parameters of the counting bound. -/
theorem ordinaryState_le_ordinaryRaw {t m u e : Nat} {a c : Unary212.Spec}
    (h : OrdinaryFeasible a.quota c.quota (ordinaryHigh t a c) m u e) :
    ordinaryState t a c m u e ≤ ordinaryRaw t a c := by
  have hm : m < 2*c.quota+4 := by have hh := h.1; omega
  have hu : u < 2*c.quota+2 := by have hh := h.2.2.1; omega
  have he : e < m*(c.quota+1)-m.choose 2+1 := by have hh := h.2.2.2.2.2.2.1; omega
  unfold ordinaryRaw
  dsimp only
  apply le_trans _ (le_maxN _ hm)
  apply le_trans _ (le_maxN _ hu)
  simpa only [if_pos h] using
    (le_maxN (fun e => if OrdinaryFeasible a.quota c.quota (ordinaryHigh t a c) m u e
                        then ordinaryState t a c m u e else 0) he)

end Lean2144209.Numeric212

-- Source module: Assemble212
namespace Lean2144209.Concrete212

open Graph212
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/- The unary graph used in phases zero and five. -/
def unaryGraph : Unary212.Graph Paley := ⟨paleyOut, paleyOut_loopless⟩

theorem unary_facts : ∀ (i : Fin 12),
    let s := Numeric212.unarySpecs i
    0 < s.soft ∧ s.soft ≤ s.hard ∧ s.quota < 5 ∧
    ∀ d e : Fin 5, d ≤ e → e.val ≤ s.quota →
      0 < s.target e.val ∧ s.target e.val ≤ 12 ∧ s.target d.val ≤ s.target e.val := by
  decide +kernel

theorem unary_valid (i : Fin 12) : Unary212.Valid 12 (Numeric212.unarySpecs i) := by
  have h := unary_facts i
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · intro d hd
    exact (h.2.2.2 ⟨d,hd.trans_lt h.2.2.1⟩ ⟨d,hd.trans_lt h.2.2.1⟩ le_rfl hd).1
  · intro d hd
    exact (h.2.2.2 ⟨d,hd.trans_lt h.2.2.1⟩ ⟨d,hd.trans_lt h.2.2.1⟩ le_rfl hd).2.1
  · intro d e hde he
    exact (h.2.2.2 ⟨d,(hde.trans he).trans_lt h.2.2.1⟩
      ⟨e,he.trans_lt h.2.2.1⟩ hde he).2.2

noncomputable def unaryGate : Gate212 12 :=
  Gate212.ofUnary unaryGraph Numeric212.unarySpecs (by decide) unary_valid

noncomputable def pairedGate {G : ℕ} [NeZero G] (g : Signed G)
    (d t : ℕ) (ht : t % 5 ≠ 0) : Gate212 12 :=
  letI : NeZero (G*(2*d+1)) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne G)) (by omega))⟩
  Gate212.ofPaired (Paired212.arena (d := d) g) (Paired212.recipe t)
    (by decide) (Paired212.recipe_valid t ht)

/- The two signed cyclic tournaments used by the four paired stages. -/
structure SignedStages where
  g181 : Signed 181
  g89 : Signed 89

def signedStages : SignedStages := ⟨signed181,signed89⟩

noncomputable def stages (gs : SignedStages) (t : Fin 5) : Gate212 12 :=
  match t.val with
  | 0 => unaryGate
  | 1 => pairedGate gs.g89 15 1 (by decide)
  | 2 => pairedGate gs.g89 29 2 (by decide)
  | 3 => pairedGate gs.g181 14 3 (by decide)
  | _ => pairedGate gs.g181 15 4 (by decide)

/- The directional profiles for a single transition in the ten-stage certificate. -/
def StageBounds (g : Gate212 12) (t : ℕ) : Prop :=
  g.StageTransfer (Numeric212.up t) (Numeric212.down t)
    (Numeric212.up (t+1)) (Numeric212.down (t+1))

theorem block_factor (gs : SignedStages) :
    blockFactor212 ≤ Mixed212.rowCount
      (fun d => stages gs ⟨d % 5, Nat.mod_lt _ (by decide)⟩) 5 := by
  norm_num [Mixed212.rowCount, stages, unaryGate, pairedGate, Gate212.ofUnary,
    Gate212.ofPaired, ZMod.card, Numeric212.blockFactor]

noncomputable def certificate (gs : SignedStages)
    (transfer : ∀ t : Fin 5,
      StageBounds (stages gs t) t.val) : Certificate212 where
  stages := stages gs
  up := Numeric212.up
  down := Numeric212.down
  transfers := transfer
  seedUp _ _ hij hj := (Numeric212.reset_entries hij hj).1
  seedDown i hi := by
    have h := (Numeric212.reset_entries (i := i) (j := 11) (by omega) (by decide)).2.1
    simpa using h
  resetUp _ _ hij hj := (Numeric212.reset_entries hij hj).2.2.1
  resetDown _ _ hij hj := (Numeric212.reset_entries hij hj).2.2.2
  rows := block_factor gs
  sockets := by
    norm_num [Mixed212.socketCount, stages, unaryGate, pairedGate, Gate212.ofUnary,
      Gate212.ofPaired]

theorem achieve (gs : SignedStages)
    (transfer : ∀ t : Fin 5,
      StageBounds (stages gs t) t.val) :
    SensitivityCampaign.AchievesExponent (2.144208 : ℝ) :=
  achieve_of_certificate212 (certificate gs transfer)

end Lean2144209.Concrete212

-- Source module: Unary144Loss
namespace Lean2144209.Unary212

open scoped Classical BigOperators

theorem card_rising_le_entry {I : Type} [Fintype I] {k : Nat} {child : (I → Bool) → Nat}
    {up down : Nat → Nat → Nat} (P : BoundsProfile k child up down) (K : ∀ z, child z ≤ k)
    (x : I → Bool) {i j : Nat} (ipos : 0 < i) (ij : i ≤ j) (hx : child x < i) :
    (rising child x (j-1)).card ≤ intervalEntry k up i j := by
  by_cases hj : j ≤ k
  · have h := P.1 x (i-1) (j-1) (by omega) (by omega) (by omega)
    simpa [intervalEntry, ipos, ij, hj] using h
  · have hz : rising child x (j-1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have pK := K (flip x {p})
      omega
    simp [hz]

theorem card_falling_le_entry {I : Type} [Fintype I] {k : Nat} {child : (I → Bool) → Nat}
    {up down : Nat → Nat → Nat} (P : BoundsProfile k child up down) (K : ∀ z, child z ≤ k)
    (x : I → Bool) {i : Nat} (ipos : 0 < i) (hx : i ≤ child x) :
    (falling child x (i-1)).card ≤ intervalEntry k down i (child x) := by
  have hj := K x
  have h := P.2 x (i-1) (child x-1) (by omega) (by omega) (by omega)
  simpa [intervalEntry, ipos, hx, hj] using h

theorem countAt_update_split {V : Type} [DecidableEq V] (g : Graph V)
    {v w : V} (hw : w ∈ g.out v) (t : Nat) (r : V → Nat) (a : Nat) :
    countAt g t (Function.update r w a) v =
      Transfer.failures ((g.out v).erase w) t r + (if t ≤ a then 1 else 0) := by
  unfold countAt
  rw [Transfer.failures_split hw, Function.update_self]
  congr 1
  apply Transfer.failures_congr
  intro u hu
  exact Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _

theorem weak_update_wins {V : Type} [DecidableEq V] {k : Nat} (g : Graph V) (weak : Spec)
    (ok : Valid k weak) {r : V → Nat} {v w : V} {a : Nat} (hw : w ∈ g.out v)
    (win : rowWins g weak r v)
    (ha : a < if weak.soft ≤ r w then weak.hard
      else lossCutoff weak (r v) (softCount g weak r v)) :
    rowWins g weak (Function.update r w a) v := by
  obtain ⟨oldHard, oldQuota, oldTarget⟩ := win
  have hn : v ≠ w := by rintro rfl; exact g.loopless _ hw
  have hr : Function.update r w a v = r v := Function.update_of_ne hn _ _
  have haHard : a < weak.hard := by
    by_cases hs : weak.soft ≤ r w
    · simpa [hs] using ha
    · simp only [hs, if_false, lossCutoff] at ha
      split at ha
      · exact ha.trans_le ok.soft_le_hard
      · exact ha
  have hard : hardCount g weak (Function.update r w a) v = 0 := by
    apply (countAt_eq_zero g).mpr
    intro u hu
    by_cases h : u = w
    · simpa [h] using haHard
    · rw [Function.update_of_ne h]
      exact (countAt_eq_zero g).mp oldHard _ hu
  have oldSoft := Transfer.failures_split hw weak.soft r
  change softCount g weak r v = _ at oldSoft
  have newSoft := countAt_update_split g hw weak.soft r a
  change softCount g weak (Function.update r w a) v = _ at newSoft
  refine ⟨hard, ?_⟩
  rw [hr]
  by_cases hs : weak.soft ≤ r w
  · simp only [hs, if_true] at oldSoft
    have hle : softCount g weak (Function.update r w a) v ≤ softCount g weak r v := by
      split at newSoft <;> omega
    exact ⟨hle.trans oldQuota, (ok.target_mono _ _ hle oldQuota).trans oldTarget⟩
  · simp only [hs, if_false] at oldSoft ha
    by_cases haSoft : weak.soft ≤ a
    · simp only [haSoft, if_true] at newSoft
      have hStep : softCount g weak (Function.update r w a) v = softCount g weak r v + 1 := by omega
      rw [hStep]
      have htight : ¬ (softCount g weak r v = weak.quota ∨
          r v < weak.target (softCount g weak r v + 1)) := by
        intro h
        rw [lossCutoff, if_pos h] at ha
        omega
      exact ⟨by omega, by omega⟩
    · simp only [haSoft, if_false] at newSoft
      have hEq : softCount g weak (Function.update r w a) v = softCount g weak r v := by omega
      rw [hEq]
      exact ⟨oldQuota, oldTarget⟩

theorem lossState_of_win {V : Type} (g : Graph V) {weak strong : Spec}
    (o : Ordered weak strong) {r : V → Nat} {v : V}
    (win : rowWins g strong r v) :
    lossState weak strong (r v) (softCount g strong r v) (softCount g weak r v) := by
  obtain ⟨_, _, weakTarget⟩ := rowWins_of_ordered g o win
  obtain ⟨hard, _, target⟩ := win
  refine ⟨target, ?_, weakTarget, countAt_antitone g o.soft_anti r v, ?_, ?_⟩
  · intro h
    change countAt g strong.soft r v = 0
    rw [h]
    exact hard
  · intro h
    change countAt g weak.soft r v = countAt g strong.soft r v
    rw [h]
  · intro h
    exact Nat.eq_zero_of_le_zero ((countAt_antitone g h r v).trans hard.le)

theorem guard_sum {V : Type} (g : Graph V) (weak strong : Spec)
    (o : Ordered weak strong) (r : V → Nat) (v : V) {D : Nat}
    (Dg : (g.out v).card = D) (A B C : Nat) :
    (∑ w ∈ g.out v, if r w < strong.soft then A else if r w < weak.soft then B else C) =
      (D - softCount g strong r v) * A +
      (softCount g strong r v - softCount g weak r v) * B +
      softCount g weak r v * C := by
  let soft := (g.out v).filter fun w => strong.soft ≤ r w
  let low := (g.out v).filter fun w => r w < strong.soft
  let mid := soft.filter fun w => r w < weak.soft
  let high := (g.out v).filter fun w => weak.soft ≤ r w
  have hlow : low.card = D - soft.card := by
    have h := Finset.card_filter_add_card_filter_not (s := g.out v) (fun w => strong.soft ≤ r w)
    simp only [not_le] at h
    change soft.card + low.card = (g.out v).card at h
    omega
  have hhigh : soft.filter (fun w => ¬ r w < weak.soft) = high := by
    ext w
    simp only [soft, high, Finset.mem_filter, not_lt]
    exact ⟨fun ⟨⟨hw,_⟩,hs⟩ => ⟨hw,hs⟩,
      fun ⟨hw,hs⟩ => ⟨⟨hw,o.soft_anti.trans hs⟩,hs⟩⟩
  have hmid : mid.card = soft.card - high.card := by
    have h := Finset.card_filter_add_card_filter_not (s := soft) (fun w => r w < weak.soft)
    rw [hhigh] at h
    change mid.card + high.card = soft.card at h
    omega
  calc
    _ = low.card * A + (mid.card * B + high.card * C) := by
      rw [Finset.sum_ite, Finset.sum_const]
      simp only [not_lt, Nat.nsmul_eq_mul]
      change low.card * A + (∑ w ∈ soft, if r w < weak.soft then B else C) = _
      rw [Finset.sum_ite, hhigh]
      simp [mid, Nat.nsmul_eq_mul]
    _ = _ := by
      rw [hlow, hmid, ← Nat.add_assoc]
      rfl

/- A single row that wins the upper level accounts for every loss of the lower
level. Other winning rows can only reduce the cost of losing that level. -/
theorem falling_le_lossRaw {V I : Type} [Fintype V] [Fintype I] {ki ko D : Nat}
    (g : Graph V) (reg : ∀ v, (g.out v).card = D) (recipe : Fin ko → Spec)
    {child : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (P : BoundsProfile ki child up down) (K : ∀ z, child z ≤ ki)
    (ok : ∀ i, Valid ki (recipe i)) (o : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j))
    (x : V × I → Bool) {i j : Fin ko} (ij : i ≤ j)
    (wins : levelWins g (recipe j) (socketRanks child x)) :
    (falling (compose g recipe child) x i).card ≤ lossRaw ki D up down (recipe i) (recipe j) := by
  classical
  let weak := recipe i
  let strong := recipe j
  let r := socketRanks child x
  obtain ⟨v, wStrong⟩ := wins
  have oWS : Ordered weak strong := o i j ij
  have okW : Valid ki weak := ok i
  have okS : Valid ki strong := ok j
  have wWeak : rowWins g weak r v := rowWins_of_ordered g oWS wStrong
  let m := softCount g strong r v
  let b := softCount g weak r v
  let cutoff := lossCutoff weak (r v) b
  have cutoff_ge : weak.soft ≤ cutoff := by
    unfold cutoff lossCutoff
    split
    · exact le_rfl
    · exact okW.soft_le_hard
  let charge (w : V) : Finset I :=
    if w = v then falling child (socketInput x v) (weak.target b-1)
    else if w ∈ g.out v then
      rising child (socketInput x w) ((if weak.soft ≤ r w then weak.hard else cutoff)-1)
    else ∅
  have chargeCover : ∀ w p, (w,p) ∈ falling (compose g recipe child) x i → p ∈ charge w := by
    intro w p hp
    have hDrop := (Finset.mem_filter.mp hp).2
    change rank g recipe (socketRanks child _) < i.val + 1 at hDrop
    have hDrop' : rank g recipe (socketRanks child (flip x {(w,p)})) < i.val + 1 := by
      convert hDrop using 2
      congr 1
      exact congrArg (fun inst => @flip (V × I) inst x {(w,p)}) (Subsingleton.elim _ _)
    rw [socketRanks_flip] at hDrop'
    let a := child (flip (socketInput x w) {p})
    have noWin : ¬ rowWins g weak (Function.update r w a) v :=
      fun h => (Nat.not_le_of_lt hDrop') (le_rank_of_wins g recipe _ i ⟨v,h⟩)
    by_cases heq : w = v
    · subst w
      have ha : a < weak.target b := by
        by_contra! h
        exact noWin ((rowWins_update_self g weak r v a).mpr ⟨wWeak.1,wWeak.2.1,h⟩)
      have ht := okW.target_pos b wWeak.2.1
      simp only [charge, if_pos rfl, falling, Finset.mem_filter, Finset.mem_univ, true_and]
      change a < weak.target b - 1 + 1
      omega
    · by_cases hw : w ∈ g.out v
      · have ha : (if weak.soft ≤ r w then weak.hard else cutoff) ≤ a := by
          by_contra! h
          exact noWin (weak_update_wins g weak okW hw wWeak h)
        have ht : 0 < if weak.soft ≤ r w then weak.hard else cutoff := by
          split
          · exact okW.soft_pos.trans_le okW.soft_le_hard
          · exact okW.soft_pos.trans_le cutoff_ge
        simp only [charge, if_neg heq, if_pos hw, rising, Finset.mem_filter, Finset.mem_univ, true_and]
        change _ ≤ a
        omega
      · exact (noWin ((rowWins_update_of_no_arc g weak r a (Ne.symm heq) hw).mpr wWeak)).elim
  have hOwn : (falling child (socketInput x v) (weak.target b-1)).card ≤
      intervalEntry ki down (weak.target b) (r v) :=
    card_falling_le_entry P K _ (okW.target_pos b wWeak.2.1) wWeak.2.2
  let A := intervalEntry ki up strong.soft cutoff
  let B := intervalEntry ki up (min weak.soft strong.hard) cutoff
  let C := intervalEntry ki up strong.hard weak.hard
  let fee (w : V) :=
    if w = v then intervalEntry ki down (weak.target b) (r v)
    else if w ∈ g.out v then
      if r w < strong.soft then A else if r w < weak.soft then B else C
    else 0
  have hpoint : ∀ w : V, (charge w).card ≤ fee w := by
    intro w
    by_cases heq : w = v
    · subst w
      simpa [charge, fee] using hOwn
    by_cases hw : w ∈ g.out v
    · have hwH : r w < strong.hard := (countAt_eq_zero g).mp wStrong.1 w hw
      simp only [charge, fee, if_neg heq, if_pos hw]
      by_cases hA : r w < strong.soft
      · have hCut : ¬ weak.soft ≤ r w := by have := oWS.soft_anti; omega
        simp only [if_pos hA, if_neg hCut, A]
        exact card_rising_le_entry P K _ okS.soft_pos (oWS.soft_anti.trans cutoff_ge) hA
      · by_cases hB : r w < weak.soft
        · have hCut : ¬ weak.soft ≤ r w := Nat.not_le_of_lt hB
          have hMin : r w < min weak.soft strong.hard := lt_min hB hwH
          have hPos : 0 < min weak.soft strong.hard :=
            lt_min okW.soft_pos (okS.soft_pos.trans_le okS.soft_le_hard)
          simp only [if_neg hA, if_pos hB, if_neg hCut, B]
          exact card_rising_le_entry P K _ hPos ((min_le_left _ _).trans cutoff_ge) hMin
        · have hCut : weak.soft ≤ r w := Nat.le_of_not_gt hB
          simp only [if_neg hA, if_neg hB, if_pos hCut, C]
          exact card_rising_le_entry P K _
            (okS.soft_pos.trans_le okS.soft_le_hard) oWS.hard_anti hwH
    · simp [charge, fee, heq, hw]
  have hsum : (∑ w : V, fee w) = lossFee ki D up down weak strong (r v) m b := by
    have hU : ∑ w : V, fee w = ∑ w ∈ insert v (g.out v), fee w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have h : w ≠ v ∧ w ∉ g.out v := by simpa only [Finset.mem_insert, not_or] using hw
      simp [fee, h.1, h.2]
    rw [hU, Finset.sum_insert (g.loopless v)]
    have he : ∑ w ∈ g.out v, fee w =
        ∑ w ∈ g.out v, if r w < strong.soft then A else if r w < weak.soft then B else C := by
      apply Finset.sum_congr rfl
      intro w hw
      have hne : w ≠ v := by rintro rfl; exact g.loopless _ hw
      simp [fee, hne, hw]
    rw [he, guard_sum g weak strong oWS r v (reg v)]
    simp only [fee, if_true, lossFee, A, B, C, m, b, cutoff]
    omega
  refine (card_le_socket_sum _ charge chargeCover).trans
    ((Finset.sum_le_sum fun w _ => hpoint w).trans (hsum.le.trans ?_))
  have hPos : 0 < r v := (okS.target_pos m wStrong.2.1).trans_le wStrong.2.2
  have hLe : r v ≤ ki := K (socketInput x v)
  let R : Fin ki := ⟨r v - 1, by omega⟩
  let M : Fin (strong.quota+1) := ⟨m, Nat.lt_succ_of_le wStrong.2.1⟩
  let F : Fin (weak.quota+1) := ⟨b, Nat.lt_succ_of_le wWeak.2.1⟩
  have hR : R.val + 1 = r v := by dsimp [R]; omega
  have state : lossState weak strong (r v) m b := lossState_of_win g oWS wStrong
  unfold lossRaw
  change lossFee ki D up down weak strong (r v) m b ≤
    (Finset.univ : Finset (Fin ki)).sup _
  apply le_trans _ (Finset.le_sup (b := R) (Finset.mem_univ _))
  apply le_trans _ (Finset.le_sup (b := M) (Finset.mem_univ _))
  apply le_trans _ (Finset.le_sup (b := F) (Finset.mem_univ _))
  rw [hR]
  change lossFee ki D up down weak strong (r v) m b ≤
    if lossState weak strong (r v) m b then _ else 0
  rw [if_pos state]

theorem falling_le_loss {V I : Type} [Fintype V] [Fintype I] {ki ko D : Nat}
    (g : Graph V) (reg : ∀ v, (g.out v).card = D) (recipe : Fin ko → Spec)
    {child : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (P : BoundsProfile ki child up down) (K : ∀ z, child z ≤ ki)
    (ok : ∀ i, Valid ki (recipe i)) (o : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j))
    (x : V × I → Bool) {i j : Fin ko} (ij : i ≤ j)
    (wins : levelWins g (recipe j) (socketRanks child x)) :
    (falling (compose g recipe child) x i).card ≤ loss ki D up down recipe i j := by
  rw [loss, dif_pos ij, Finset.le_inf'_iff]
  rintro ⟨a,b⟩ hb
  obtain ⟨_, hia, hab, hbj⟩ := Finset.mem_filter.mp hb
  have hw : levelWins g (recipe b) (socketRanks child x) := (nested_of_ordered g recipe o) _ _ _ hbj wins
  exact (Finset.card_le_card (falling_monotone _ _ hia)).trans
    (falling_le_lossRaw g reg recipe P K ok o x hab hw)

end Lean2144209.Unary212

-- Source module: Numeric144Warm
namespace Lean2144209.Numeric212

open Numeric (allN maxN of_allN le_maxN)

/- The number of hard blockers in a list of at most two relevant ranks. -/
/- The promotion target of a possible own-rank repair, or zero if absent. -/
/- The threshold below which a blocker must fall to repair the candidate. -/
/- Local data at an old head and its `d` strong soft blockers.
The unused blocker fields are set to zero for a unique encoding. -/
/- Local price summaries for a fixed pair of unary levels.
Each claimed price is validated at every concrete head and blocker rank. -/
/- Separate bounds for each possible head type and the thresholds for donors. -/
/- Validate the summary at all head ranks and at all possible blocker ranks. -/
theorem warmState_sound {t r d b0 b1 : Nat} {a c : Unary212.Spec} {w : WarmSummary}
    (hok : warmOK t a c w = true) (hr : r ≤ 12) (hd : d ≤ 2) (hb0 : b0 ≤ 12) (hb1 : b1 ≤ 12)
    (hl : (warmState t a c r d b0 b1).live = true) :
    w.Bounds t c r b0 b1 (warmState t a c r d b0 b1) := by
  unfold warmOK at hok
  simp only [Bool.and_eq_true] at hok
  have check := hok.2
  have h := of_allN (of_allN (of_allN (of_allN check (by omega : r < 13)) (by omega : d < 3))
    (by omega : b0 < 13)) (by omega : b1 < 13)
  simpa only [hl, Bool.not_true, Bool.false_or, decide_eq_true_eq] using h

theorem warmDonor_le_rank {t r : Nat} {a c : Unary212.Spec} {w : WarmSummary}
    (hok : warmOK t a c w = true) (hr : r ≤ 12) : w.donorCutoff r ≤ r := by
  unfold warmOK at hok
  simp only [Bool.and_eq_true] at hok
  exact of_decide_eq_true (of_allN hok.1 (by omega : r < 13))

theorem le_warmMidCap {Q heads n : Nat} (hn : n ≤ 2*Q+1)
    (h : (n+heads).choose 2 ≤ Q*n+(Q+1)*heads) : n ≤ warmMidCap Q heads := by
  unfold warmMidCap
  simpa only [if_pos h] using (le_maxN (fun n =>
     if (n+heads).choose 2 ≤ Q*n+(Q+1)*heads then n else 0) (by omega : n < 2*Q+2))

/- The six possible hard-donor arrangements. -/
end Lean2144209.Numeric212

-- Source module: Numeric144UnaryWitnessData
namespace Lean2144209.Numeric212

end Lean2144209.Numeric212

-- Source module: Numeric144UnaryVerify
namespace Lean2144209.Numeric212

-- Elab.async enabled for parallel elaboration
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gainChecked0 (code : Nat) (h : code ∈ gainCodes 0) :
    unaryGainCert 0 code := SensitivityCampaign.unaryNumerics2144209_0.1 code h

theorem gainChecked (t code : Nat) (ht : t = 0)
    (hs : code ∈ gainCodes t) : unaryGainCert t code := by
  subst ht; exact gainChecked0 code hs

theorem lossChecked0 (code : Nat) (h : code ∈ lossCodes 0) :
    unaryLossCert 0 code := SensitivityCampaign.unaryNumerics2144209_0.2.1 code h

theorem lossChecked (t code : Nat) (ht : t = 0)
    (hs : code ∈ lossCodes t) : unaryLossCert t code := by
  subst ht; exact lossChecked0 code hs

theorem witness0 : ∀ i j : Fin 12, i ≤ j → unaryWitnessOK 0 i j := SensitivityCampaign.unaryNumerics2144209_0.2.2

theorem witnessChecked {t : Nat} (ht : t = 0) {i j : Fin 12} (hij : i ≤ j) :
    unaryWitnessOK t i j := by
  subst ht; exact witness0 i j hij

/- One checked subinterval suffices for each upward profile coordinate. -/
theorem unary_gain_witness {t : Nat} (ht : t = 0) {i j : Fin 12} (hij : i ≤ j) :
    ∃ a c : Fin 12, i ≤ a ∧ a ≤ c ∧ c ≤ j ∧
      if (unarySpecs c).hard = 13 then
        ordinaryRaw t (unarySpecs a) (unarySpecs c) ≤ up (t+1) i j
      else
        warmOK t (unarySpecs a) (unarySpecs c) (warmSummary t a c) = true ∧
          warmRaw t (unarySpecs c).quota (warmSummary t a c) ≤ up (t+1) i j := by
  let code := gainWitness t i j
  let a := unaryWeak code
  let c := unaryStrong code
  have W := witnessChecked ht hij
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ code ∈ gainCodes t ∧ _ at W
  obtain ⟨hia,hac,hcj,hm,hb,_⟩ := W
  have raw := gainChecked t code ht hm
  change (if (unarySpecs c).hard = 13 then
      ordinaryRaw t (unarySpecs a) (unarySpecs c) ≤ unaryGainBound t a c
    else warmOK t (unarySpecs a) (unarySpecs c) (warmSummary t a c) = true ∧
      warmRaw t (unarySpecs c).quota (warmSummary t a c) ≤ unaryGainBound t a c) at raw
  refine ⟨a,c,hia,hac,hcj,?_⟩
  split_ifs at raw ⊢
  · exact raw.trans hb
  · exact ⟨raw.1, raw.2.trans hb⟩

/- The computed lower-envelope loss is within the next profile. -/
theorem unary_loss_le {t : Nat} (ht : t = 0) {i j : Fin 12} (hij : i ≤ j) :
    Unary212.loss 12 paleyDegree (up t) (down t) unarySpecs i j ≤ down (t+1) i j := by
  let code := lossWitness t i j
  let a := unaryWeak code
  let c := unaryStrong code
  have W := (witnessChecked ht hij).2.2.2.2.2
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ code ∈ lossCodes t ∧ _ at W
  obtain ⟨hia,hac,hcj,hm,hb⟩ := W
  have hmem : (a,c) ∈ Unary212.lossIntervals i j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia,hac,hcj⟩
  have raw := lossChecked t code ht hm
  rw [Unary212.loss, dif_pos hij]
  exact (Finset.inf'_le _ hmem).trans (raw.trans hb)

end Lean2144209.Numeric212

-- Source module: Unary144ConcreteLoss
namespace Lean2144209.Concrete212

open Lean2144209.Unary212 Lean2144209.Graph212 Lean2144209.Numeric212
open scoped Classical

theorem orderedData : ∀ a c : Fin 12, a ≤ c →
    let w := unarySpecs a
    let s := unarySpecs c
    s.soft ≤ w.soft ∧ s.hard ≤ w.hard ∧ s.quota ≤ w.quota ∧ s.quota < 5 ∧
      ∀ b m : Fin 5,
        b.val ≤ (if w.soft < s.hard then m.val else 0) → m.val ≤ s.quota →
        w.target b.val ≤ s.target m.val := by decide +kernel

theorem unaryOrdered (a c : Fin 12) (ac : a ≤ c) :
    Ordered (unarySpecs a) (unarySpecs c) := by
  obtain ⟨ss,sh,sq,k,t⟩ := orderedData a c ac
  refine ⟨ss,sh,sq,?_⟩
  intro b m hb hm
  have mb : m < 5 := hm.trans_lt k
  have bb : b < 5 := by split at hb <;> omega
  exact t ⟨b,bb⟩ ⟨m,mb⟩ hb hm

theorem unaryNested : Nested unaryGraph unarySpecs :=
  nested_of_ordered unaryGraph unarySpecs unaryOrdered

theorem interval_scale (C k : Nat) (table : Nat → Nat → Nat) (i j : Nat) :
    intervalEntry k (fun i j => C*table i j) i j = C * intervalEntry k table i j := by
  unfold intervalEntry
  split <;> simp_all

theorem fee_scale (C k D : Nat) (U E : Nat → Nat → Nat) (a c : Spec) (r m b : Nat) :
    lossFee k D (fun i j => C*U i j) (fun i j => C*E i j) a c r m b =
      C*lossFee k D U E a c r m b := by
  simp only [lossFee,interval_scale]
  ring

theorem lossRaw_scaled_le (C k D : Nat) (U E : Nat → Nat → Nat) (a c : Spec) :
    lossRaw k D (fun i j => C*U i j) (fun i j => C*E i j) a c ≤ C * lossRaw k D U E a c := by
  unfold lossRaw
  apply Finset.sup_le
  intro r _
  apply Finset.sup_le
  intro m _
  apply Finset.sup_le
  intro b _
  split
  · rename_i h
    rw [fee_scale]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Finset.le_sup (b := r) (Finset.mem_univ _))
    apply le_trans _ (Finset.le_sup (b := m) (Finset.mem_univ _))
    apply le_trans _ (Finset.le_sup (b := b) (Finset.mem_univ _))
    rw [if_pos h]
  · exact Nat.zero_le _

theorem loss_scale (C k D : Nat) (U E : Nat → Nat → Nat) (recipe : Fin 12 → Spec)
    (i j : Fin 12) (ij : i ≤ j) :
    loss k D (fun i j => C*U i j) (fun i j => C*E i j) recipe i j ≤
      C * loss k D U E recipe i j := by
  simp only [loss,dif_pos ij]
  obtain ⟨v,hv,eq⟩ := Finset.exists_mem_eq_inf' (lossIntervals_nonempty ij)
    (fun p : Fin 12 × Fin 12 => lossRaw k D U E (recipe p.1) (recipe p.2))
  rw [eq]
  exact (Finset.inf'_le _ hv).trans (lossRaw_scaled_le C k D U E _ _)

theorem unaryConcreteLoss {I : Type} [Fintype I] (child : (I → Bool) → Nat)
    (child_le : ∀ x, child x ≤ 12) (C t : Nat) (ht : t = 0)
    (P : BoundsProfile 12 child (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : Paley × I → Bool) (i j : Fin 12) (ij : i ≤ j)
    (rj : rank unaryGraph unarySpecs (socketRanks child x) = j.val+1) :
    (falling (compose unaryGraph unarySpecs child) x i.val).card ≤ C*down (t+1) i j := by
  have w : Unary212.levelWins unaryGraph (unarySpecs j) (socketRanks child x) :=
    (levelWins_iff_le_rank unaryGraph unarySpecs unaryNested (socketRanks child x) j).mpr (by omega)
  have degree : ∀ v, (unaryGraph.out v).card = paleyDegree := paleyOut_card
  exact (falling_le_loss unaryGraph degree unarySpecs P child_le unary_valid unaryOrdered x ij w).trans
    ((loss_scale C 12 paleyDegree (up t) (down t) unarySpecs i j ij).trans
      (Nat.mul_le_mul_left C (Lean2144209.Numeric212.unary_loss_le ht ij)))

end Lean2144209.Concrete212

-- Source module: Graph144PaleyMoments
/-! Double counting bounds the rows that point at few elements of a fixed set. -/
namespace Lean2144209.Graph212

open scoped BigOperators

def commonOut (H : Finset Paley) : Finset Paley :=
  Finset.univ.filter fun v => ∀ w ∈ H, v ∈ paleyOut w

@[simp] theorem mem_commonOut (v : Paley) (H : Finset Paley) :
    v ∈ commonOut H ↔ ∀ w ∈ H, v ∈ paleyOut w := by
  simp [commonOut]

def prefixRows (H : Finset Paley) (q : Nat) : Finset Paley :=
  Finset.univ.filter fun v => v ∉ H ∧ (paleyOut v ∩ H).card ≤ q

@[simp] theorem mem_prefixRows (v : Paley) (H : Finset Paley) (q : Nat) :
    v ∈ prefixRows H q ↔ v ∉ H ∧ (paleyOut v ∩ H).card ≤ q := by
  simp [prefixRows]

def inFrom (H : Finset Paley) (v : Paley) : Finset Paley :=
  H.filter fun w => v ∈ paleyOut w

theorem inFrom_count (H : Finset Paley) {v : Paley} (hv : v ∉ H) :
    (inFrom H v).card + (paleyOut v ∩ H).card = H.card := by
  have he : (H.filter fun w => ¬v ∈ paleyOut w) = paleyOut v ∩ H := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · intro h
      have hn : v ≠ w := fun he => hv (he ▸ h.1)
      exact ⟨(paleyTournament v w hn).mpr h.2,h.1⟩
    · intro h
      have hn : v ≠ w := fun he => hv (he ▸ h.2)
      exact ⟨h.2,(paleyTournament v w hn).mp h.1⟩
  rw [inFrom, ← he, Finset.card_filter_add_card_filter_not]

theorem prefixRows_moment (H : Finset Paley) (q k : Nat)
    (hm : ∀ U : Finset Paley, U.card = k → (commonOut U).card ≤ paleyMoment k) :
    (prefixRows H q).card * (H.card-q).choose k ≤ H.card.choose k * paleyMoment k := by
  let V := prefixRows H q
  let T := H.powersetCard k
  have hsets (v : Paley) :
      (inFrom H v).powersetCard k = T.filter (fun U => ∀ w ∈ U, v ∈ paleyOut w) := by
    ext U
    simp only [T, Finset.mem_powersetCard, Finset.mem_filter, inFrom]
    constructor
    · rintro ⟨hs,hk⟩
      exact ⟨⟨fun w hw => (Finset.mem_filter.mp (hs hw)).1,hk⟩,
        fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩
    · rintro ⟨⟨hs,hk⟩, hv⟩
      exact ⟨fun w hw => Finset.mem_filter.mpr ⟨hs hw,hv w hw⟩,hk⟩
  calc
    (prefixRows H q).card * (H.card-q).choose k =
      ∑ _ ∈ V, (H.card-q).choose k := by simp [V]
    _ ≤ ∑ v ∈ V, (inFrom H v).card.choose k := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨ho,hq⟩ := (mem_prefixRows v H q).mp hv
      have hc := inFrom_count H ho
      exact Nat.choose_le_choose k (by omega)
    _ ≤ ∑ v : Paley, (inFrom H v).card.choose k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ v : Paley, ∑ U ∈ T, if ∀ w ∈ U, v ∈ paleyOut w then 1 else 0 := by
      simp_rw [← Finset.card_powersetCard, hsets, Finset.card_filter]
    _ = ∑ U ∈ T, (commonOut U).card := by
      rw [Finset.sum_comm]
      simp only [commonOut, Finset.card_filter]
    _ ≤ ∑ _ ∈ T, paleyMoment k :=
      Finset.sum_le_sum fun U hU => hm U (Finset.mem_powersetCard.mp hU).2
    _ = H.card.choose k * paleyMoment k := by
      simp [T, Finset.card_powersetCard]

theorem prefixRows_complement (H : Finset Paley) (q : Nat) :
    (prefixRows H q).card ≤ 2699-H.card := by
  have hs : prefixRows H q ⊆ (Finset.univ : Finset Paley) \ H := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((mem_prefixRows v H q).mp hv).1⟩
  simpa [Finset.card_sdiff_of_subset (Finset.subset_univ H), ZMod.card] using Finset.card_le_card hs

theorem prefixRows_quad (H : Finset Paley) (q a : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ quadCapAt H.card q a := by
  unfold quadCapAt
  split
  · rename_i ha
    let V := prefixRows H q
    let h := H.card
    let r := h - q
    let x (v : Paley) : Nat := (inFrom H v).card
    have hsum1 : ∑ v : Paley, x v = 1349 * h := by
      have hs : ∑ v : Paley, x v = ∑ w ∈ H, (paleyOut w).card := by
        simp only [x, inFrom, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [Finset.card_filter]
      rw [hs]
      simp [paleyOut_card, h, Nat.mul_comm]
    have h2c (n : Nat) : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hsum2 : ∑ v : Paley, x v * (x v - 1) ≤ 674 * h * (h - 1) := by
      let T := H.powersetCard 2
      have hsets (v : Paley) :
          (inFrom H v).powersetCard 2 = T.filter (fun U => ∀ w ∈ U, v ∈ paleyOut w) := by
        ext U
        simp only [T, Finset.mem_powersetCard, Finset.mem_filter, inFrom]
        constructor
        · rintro ⟨hs, hk⟩
          exact ⟨⟨fun w hw => (Finset.mem_filter.mp (hs hw)).1, hk⟩,
            fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩
        · rintro ⟨⟨hs, hk⟩, hv⟩
          exact ⟨fun w hw => Finset.mem_filter.mpr ⟨hs hw, hv w hw⟩, hk⟩
      have hch : ∑ v : Paley, (x v).choose 2 ≤ h.choose 2 * 674 := by
        calc
          ∑ v : Paley, (x v).choose 2
            = ∑ v : Paley, ∑ U ∈ T, if ∀ w ∈ U, v ∈ paleyOut w then 1 else 0 := by
              simp_rw [x, ← Finset.card_powersetCard, hsets, Finset.card_filter]
          _ = ∑ U ∈ T, (commonOut U).card := by
              rw [Finset.sum_comm]
              simp only [commonOut, Finset.card_filter]
          _ ≤ ∑ _ ∈ T, paleyMoment 2 :=
              Finset.sum_le_sum fun U hU => by
                have hc2 : U.card = 2 := (Finset.mem_powersetCard.mp hU).2
                exact hc2 ▸ hm U (by omega)
          _ = h.choose 2 * 674 := by simp [T, Finset.card_powersetCard, paleyMoment, h]
      calc
        ∑ v : Paley, x v * (x v - 1)
          = ∑ v : Paley, 2 * (x v).choose 2 := Finset.sum_congr rfl fun v _ => (h2c (x v)).symm
        _ = 2 * ∑ v : Paley, (x v).choose 2 := (Finset.mul_sum ..).symm
        _ ≤ 2 * (h.choose 2 * 674) := Nat.mul_le_mul_left 2 hch
        _ = 674 * (2 * h.choose 2) := by ring
        _ = 674 * h * (h - 1) := by rw [h2c h, Nat.mul_assoc]
    have hquad_nonneg (n : Nat) : (0 : Int) ≤ ((n : Int) - a) * ((n : Int) - a - 1) := by
      by_cases hn : n ≤ a
      · have h1 : ((n : Int) - a) ≤ 0 := by omega
        have h2 : ((n : Int) - a - 1) ≤ 0 := by omega
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have h1 : 0 ≤ ((n : Int) - a) := by omega
        have h2 : 0 ≤ ((n : Int) - a - 1) := by omega
        exact mul_nonneg h1 h2
    have hquad_id (n : Nat) :
        ((n : Int) - a) * ((n : Int) - a - 1) =
          ((n * (n - 1) : Nat) : Int) + ((a * (a + 1) : Nat) : Int) - 2 * (a : Int) * (n : Int) := by
      cases n with
      | zero => push_cast; ring
      | succ k => push_cast; ring
    have hV : (V.card : Int) * (((r : Int) - a) * ((r : Int) - a - 1)) ≤
        ∑ v : Paley, ((x v : Int) - a) * ((x v : Int) - a - 1) := by
      calc
        (V.card : Int) * (((r : Int) - a) * ((r : Int) - a - 1))
          = ∑ _ ∈ V, ((r : Int) - a) * ((r : Int) - a - 1) := by simp
        _ ≤ ∑ v ∈ V, ((x v : Int) - a) * ((x v : Int) - a - 1) := by
            refine Finset.sum_le_sum fun v hv => ?_
            obtain ⟨ho, hq⟩ := (mem_prefixRows v H q).mp hv
            have hrx : r ≤ x v := by
              have hc := inFrom_count H ho
              dsimp [r, x, h]
              omega
            have h1 : (0 : Int) ≤ (r : Int) - a := by dsimp [r, h]; omega
            have h2 : (0 : Int) ≤ (r : Int) - a - 1 := by dsimp [r, h]; omega
            exact mul_le_mul (by omega) (by omega) h2 (by omega)
        _ ≤ ∑ v : Paley, ((x v : Int) - a) * ((x v : Int) - a - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun v _ _ => hquad_nonneg (x v)
    have hRHS : ∑ v : Paley, ((x v : Int) - a) * ((x v : Int) - a - 1) ≤
        ((674 * h * (h - 1) : Nat) : Int) + ((2699 * a * (a + 1) : Nat) : Int) -
          ((2 * a * 1349 * h : Nat) : Int) := by
      have hrewrite :
          ∑ v : Paley, ((x v : Int) - a) * ((x v : Int) - a - 1) =
          ∑ v : Paley, (((x v * (x v - 1) : Nat) : Int) + ((a * (a + 1) : Nat) : Int) -
            2 * (a : Int) * (x v : Int)) :=
        Finset.sum_congr rfl fun v _ => hquad_id (x v)
      rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcP : (Finset.univ : Finset Paley).card = 2699 := by simp [ZMod.card]
      have hconst : ∑ _ : Paley, ((a * (a + 1) : Nat) : Int) = ((2699 * a * (a + 1) : Nat) : Int) := by
        simp [hcP, Nat.mul_assoc]
      have hs1' : ∑ v : Paley, (x v : Int) = ((1349 * h : Nat) : Int) := by
        exact_mod_cast hsum1
      have hs2' : ∑ v : Paley, ((x v * (x v - 1) : Nat) : Int) ≤ ((674 * h * (h - 1) : Nat) : Int) := by
        exact_mod_cast hsum2
      rw [hconst, hs1']
      have hmul : 2 * (a : Int) * ((1349 * h : Nat) : Int) = ((2 * a * 1349 * h : Nat) : Int) := by
        push_cast; ring
      rw [hmul]
      omega
    have hcomb := hV.trans hRHS
    have hpos : 0 < (r - a) * (r - a - 1) := Nat.mul_pos (by omega) (by omega)
    have hcast_lhs : (V.card : Int) * (((r : Int) - a) * ((r : Int) - a - 1)) =
        ((V.card * ((r - a) * (r - a - 1)) : Nat) : Int) := by
      have h1 : (r : Int) - a = ((r - a : Nat) : Int) := by omega
      have h2 : ((r - a : Nat) : Int) - 1 = ((r - a - 1 : Nat) : Int) := by omega
      rw [h1, h2]
      push_cast; ring
    rw [hcast_lhs] at hcomb
    have hnat : V.card * ((r - a) * (r - a - 1)) ≤ 674 * h * (h - 1) + 2699 * a * (a + 1) - 2 * a * 1349 * h := by
      omega
    exact (Nat.le_div_iff_mul_le hpos).mpr hnat
  · exact (prefixRows_complement H q).trans (Nat.sub_le _ _)

theorem prefixRows_quadMoment (H : Finset Paley) (q : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ quadMomentCap H.card q := by
  have aux (xs : List Nat) (acc : Nat)
      (hacc : (prefixRows H q).card ≤ acc)
      (hxs : ∀ a ∈ xs, (prefixRows H q).card ≤ quadCapAt H.card q a) :
      (prefixRows H q).card ≤ xs.foldl (fun b a => min b (quadCapAt H.card q a)) acc := by
    induction xs generalizing acc with
    | nil => exact hacc
    | cons a xs ih =>
      exact ih (min acc (quadCapAt H.card q a))
        (le_min hacc (hxs a (by simp))) (fun b hb => hxs b (by simp [hb]))
  exact aux (List.range (H.card - q)) 2699
    ((prefixRows_complement H q).trans (Nat.sub_le _ _))
    (fun a _ => prefixRows_quad H q a hm)

theorem prefixRows_direct (H : Finset Paley) (q : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ directCap H.card q := by
  have each (k : Nat) (hk : k ≤ 3) :
      (prefixRows H q).card ≤ momentCap H.card q k := by
    unfold momentCap
    split
    · rename_i hi
      apply (Nat.le_div_iff_mul_le (Nat.choose_pos hi)).mpr
      exact prefixRows_moment H q k (fun U e => e ▸ hm U (e.symm ▸ hk))
    · exact (prefixRows_complement H q).trans (Nat.sub_le _ _)
  exact le_min (prefixRows_complement H q)
    (le_min (each 1 (by decide)) (le_min (each 2 (by decide))
      (le_min (each 3 (by decide)) (prefixRows_quadMoment H q hm))))

theorem prefixRows_mono {S H : Finset Paley} (h : S ⊆ H) (q : Nat) :
    prefixRows H q ⊆ prefixRows S q := by
  intro v hv
  obtain ⟨ho,hq⟩ := (mem_prefixRows v H q).mp hv
  apply (mem_prefixRows v S q).mpr
  refine ⟨fun hs => ho (h hs),?_⟩
  apply le_trans (Finset.card_le_card _) hq
  intro w hw
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,h (Finset.mem_inter.mp hw).2⟩

theorem prefixRows_bound_of_moments (H : Finset Paley) (q : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ paleyCap H.card q := by
  generalize hh : H.card = n
  induction n generalizing H with
  | zero =>
    have h := prefixRows_direct H q hm
    simpa [hh,paleyCap] using h
  | succ k ih =>
    obtain ⟨S, hs, hsc⟩ := Finset.exists_subset_card_eq (show k ≤ H.card by omega)
    have h1 := prefixRows_direct H q hm
    rw [hh] at h1
    exact le_min h1 ((Finset.card_le_card (prefixRows_mono hs q)).trans (ih S hsc))

end Lean2144209.Graph212

-- Source module: Graph144Paley
/-! Recover all prefix bounds by double counting from the certified moments. -/
namespace Lean2144209.Graph212

theorem commonOut_moments (H : Finset Paley) (h : H.card ≤ 3) :
    (commonOut H).card ≤ paleyMoment H.card :=
  paleyRemoteMoments H h

theorem paleyPrefixCap_bound (H : Finset Paley) (q : Nat) :
    (prefixRows H q).card ≤ paleyCap H.card q :=
  prefixRows_bound_of_moments H q commonOut_moments

theorem paleyCycleCap_bound (H : Finset Paley) (hc : H.card = 3)
    (hout : ∀ v ∈ H, (paleyOut v ∩ H).card ≤ 1) :
    (prefixRows H 1).card ≤ paleyCycleCap :=
  paleyRemoteTriangle H hc hout

end Lean2144209.Graph212

-- Source module: Unary144Ordinary
namespace Lean2144209.Unary212

open scoped BigOperators
open Lean2144209.Transfer

variable {V : Type} [DecidableEq V]

/- The number of failed guards of a row at the specified cutoff. -/
def ordinaryCount (out : V → Finset V) (r : V → Nat) (s : Nat) (v : V) : Nat :=
  failures (out v) s r

def ordinaryWins (out : V → Finset V) (r : V → Nat) (s q t : Nat) (v : V) : Prop :=
  ordinaryCount out r s v ≤ q ∧ t ≤ r v

/- Subcounts of the failures may be computed in any subset of the active heads. -/
theorem ordinary_count_subset (out : V → Finset V) (r : V → Nat) {s : Nat}
    (A : Finset V) (hA : ∀ v ∈ A, s ≤ r v) (v : V) :
    ((out v).filter (· ∈ A)).card ≤ ordinaryCount out r s v := by
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hA _ (Finset.mem_filter.mp hw).2⟩

theorem ordinary_repair (out : V → Finset V) (loopless : ∀ v, v ∉ out v)
    {r r' : V → Nat} {z v : V} {s q t S Q T : Nat}
    (hs : S ≤ s) (hq : Q ≤ q) (ht : t ≤ T)
    (away : ∀ w, w ≠ z → r' w = r w)
    (old : ¬ ordinaryWins out r s q t v) (new : ordinaryWins out r' S Q T v) :
    (z = v ∧ r v < t ∧ T ≤ r' v ∧ ordinaryCount out r S v ≤ Q) ∨
    (z ∈ out v ∧ Q = q ∧ ordinaryCount out r S v = Q + 1 ∧
      s ≤ r z ∧ r' z < S ∧ T ≤ r v) := by
  classical
  by_cases heq : z = v
  · subst z
    have hC : ordinaryCount out r S v = ordinaryCount out r' S v := by
      apply failures_congr
      intro w hw
      exact (away w (fun e => loopless v (e ▸ hw))).symm
    have hweak : ordinaryCount out r s v ≤ ordinaryCount out r S v :=
      failures_antitone_cutoff hs
    unfold ordinaryWins at old new
    left
    exact ⟨rfl, by omega, new.2, by omega⟩
  · have hv := away v (Ne.symm heq)
    have ha : ∀ w ∈ out v, w ≠ z → r w = r' w := by
      intro w _ h
      exact (away w h).symm
    have hStrong : ordinaryCount out r' S v < ordinaryCount out r S v := by
      unfold ordinaryWins at old new
      have hweak : ordinaryCount out r s v ≤ ordinaryCount out r S v :=
        failures_antitone_cutoff hs
      omega
    have hWeak : ordinaryCount out r' s v < ordinaryCount out r s v := by
      unfold ordinaryWins at old new
      have hweak : ordinaryCount out r' s v ≤ ordinaryCount out r' S v :=
        failures_antitone_cutoff hs
      omega
    obtain ⟨hz,Hr,Hr',Hc⟩ := failures_drop ha hStrong
    obtain ⟨_,Hw,_,HcWeak⟩ := failures_drop ha hWeak
    change ordinaryCount out r S v = ordinaryCount out r' S v + 1 at Hc
    change ordinaryCount out r s v = ordinaryCount out r' s v + 1 at HcWeak
    have hweak : ordinaryCount out r s v ≤ ordinaryCount out r S v :=
      failures_antitone_cutoff hs
    unfold ordinaryWins at old new
    right
    refine ⟨hz,by omega,by omega,Hw,Hr',by omega⟩

end Lean2144209.Unary212

-- Source module: Unary144Count
namespace Lean2144209.Unary212

open scoped BigOperators

variable {V : Type} [DecidableEq V]

def Tournament (out : V → Finset V) : Prop :=
  (∀ v, v ∉ out v) ∧ (∀ u v, u ≠ v → (v ∈ out u ↔ u ∉ out v))

def inside (out : V → Finset V) (A : Finset V) (v : V) : Nat :=
  ((out v).filter (· ∈ A)).card

theorem sum_inside_insert (out : V → Finset V) (T : Tournament out) {A : Finset V}
    {z : V} (hz : z ∉ A) :
    ∑ v ∈ insert z A, inside out (insert z A) v =
      (∑ v ∈ A, inside out A v) + A.card := by
  classical
  have own : inside out (insert z A) z =
      ∑ v ∈ A, (if v ∈ out z then 1 else 0 : Nat) := by
    have equal : (out z).filter (· ∈ insert z A) = A.filter (· ∈ out z) := by
      ext v
      by_cases e : v = z
      · subst v
        simp [T.1 z]
      · simp [e, and_comm]
    unfold inside
    rw [equal, Finset.sum_boole]
    simp
  have add (v : V) (hv : v ∈ A) :
      inside out (insert z A) v =
        inside out A v + if z ∈ out v then 1 else 0 := by
    unfold inside
    by_cases h : z ∈ out v
    · rw [show (out v).filter (· ∈ insert z A) =
            insert z ((out v).filter (· ∈ A)) by
          ext x
          by_cases e : x = z <;> simp [e, h]]
      simp [hz, h]
    · rw [show (out v).filter (· ∈ insert z A) = (out v).filter (· ∈ A) by
          ext x
          by_cases e : x = z <;> simp [e, h]]
      simp [h]
  rw [Finset.sum_insert hz, own, Finset.sum_congr rfl add, Finset.sum_add_distrib]
  have pair : (∑ v ∈ A, (if v ∈ out z then 1 else 0 : Nat)) +
      (∑ v ∈ A, (if z ∈ out v then 1 else 0 : Nat)) = A.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ v ∈ A, (1 : Nat) := Finset.sum_congr rfl (by
        intro v hv
        have hneq : z ≠ v := fun h => hz (h.symm ▸ hv)
        by_cases h : v ∈ out z
        · simp [h, (T.2 z v hneq).mp h]
        · have h' : z ∈ out v := by
            by_contra hn
            exact h ((T.2 z v hneq).mpr hn)
          simp [h,h'])
      _ = _ := by simp
  omega

/- Twice the number of internal arcs in a tournament is n(n−1). -/
theorem twice_sum_inside (out : V → Finset V) (T : Tournament out) (A : Finset V) :
    2 * (∑ v ∈ A, inside out A v) + A.card = A.card * A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert z A hz ih =>
    rw [sum_inside_insert out T hz, Finset.card_insert_of_notMem hz]
    calc
      2 * ((∑ v ∈ A, inside out A v) + A.card) + (A.card + 1) =
          (2 * (∑ v ∈ A, inside out A v) + A.card) + (2 * A.card + 1) := by omega
      _ = (A.card + 1) * (A.card + 1) := by rw [ih]; ring

theorem tournament_order_le (out : V → Finset V) (T : Tournament out) (A : Finset V)
    (q : Nat) (h : ∀ v ∈ A, inside out A v ≤ q) :
    A.card ≤ 2*q+1 := by
  have hs : (∑ v ∈ A, inside out A v) ≤ A.card*q := by
    calc
      _ ≤ ∑ _v ∈ A, q := Finset.sum_le_sum h
      _ = _ := by simp [Nat.mul_comm]
  have ht := twice_sum_inside out T A
  by_contra! bad
  have positive : 0 < A.card := by omega
  have ordered : A.card*(2*q+1) < A.card*A.card :=
    Nat.mul_lt_mul_of_pos_left bad positive
  have upper : 2*(∑ v ∈ A, inside out A v)+A.card ≤ A.card*(2*q+1) := by
    calc
      _ ≤ 2*(A.card*q)+A.card := by omega
      _ = _ := by ring
  omega


theorem inside_mono (out : V → Finset V) {A B : Finset V} (h : A ⊆ B) (v : V) :
    inside out A v ≤ inside out B v := by
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,h (Finset.mem_filter.mp hw).2⟩

theorem inside_union (out : V → Finset V) {A B : Finset V} (h : Disjoint A B) (v : V) :
    inside out (A ∪ B) v = inside out A v + inside out B v := by
  classical
  unfold inside
  rw [show (out v).filter (· ∈ A ∪ B) =
      (out v).filter (· ∈ A) ∪ (out v).filter (· ∈ B) by
    ext; simp [and_or_left]]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun w hw hb =>
    (Finset.disjoint_left.mp h) (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hb).2

theorem sum_inside_le (out : V → Finset V) {A B : Finset V}
    (R : Finset V) (r : V → Nat) {S : Nat}
    (AB : Disjoint A B) (hA : ∀ v ∈ A, S ≤ r v) (hB : ∀ v ∈ B, S ≤ r v) :
    (∑ v ∈ R, inside out A v) + (∑ v ∈ R, inside out B v) ≤
      ∑ v ∈ R, ordinaryCount out r S v := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  rw [← inside_union out AB]
  apply ordinary_count_subset
  intro x hx
  exact (Finset.mem_union.mp hx).elim (hA x) (hB x)

/- Outside vertices receiving an arc from at least one member of a source cohort. -/
noncomputable def heads (out : V → Finset V) (A B : Finset V) : Finset V := by
  classical
  exact B.filter fun w => ∃ v ∈ A, w ∈ out v

theorem card_heads_le_arcs (out : V → Finset V) (A B : Finset V) :
    (heads out A B).card ≤ ∑ v ∈ A, inside out B v := by
  classical
  have := Lean2144209.card_le_sum_of_cover (heads out A B) A (fun v => (out v).filter (· ∈ B)) ?_
  · exact this
  · intro v hv
    obtain ⟨hB,w,hw,ho⟩ := Finset.mem_filter.mp hv
    exact ⟨w,hw,Finset.mem_filter.mpr ⟨ho,hB⟩⟩

theorem card_heads_out_subset (out : V → Finset V) (A B : Finset V) :
    heads out A B ⊆ B := by
  classical
  exact Finset.filter_subset _ _

theorem heads_disjoint_compl (out : V → Finset V) [Fintype V] (A H : Finset V) :
    Disjoint H (heads out A (Finset.univ \ H)) := by
  refine Finset.disjoint_left.mpr fun w hw hm => ?_
  exact (Finset.mem_sdiff.mp (card_heads_out_subset out _ _ hm)).2 hw

theorem inside_heads_compl (out : V → Finset V) [Fintype V] {A H : Finset V}
    (r : V → Nat) (S : Nat) (v : V) (hv : v ∈ A) :
    ((out v).filter (fun w => w ∉ H ∧ S ≤ r w)) =
    ((out v).filter (· ∈ heads out A ((Finset.univ \ H).filter (fun w => S ≤ r w)))) := by
  ext w
  simp only [Finset.mem_filter, heads, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨ha,⟨hb,hc⟩,v,hv,ha⟩
  · rintro ⟨ha,⟨hb,hc⟩,_⟩
    exact ⟨ha,hb,hc⟩

end Lean2144209.Unary212

-- Source module: Unary144GainSets
namespace Lean2144209.Unary212

open scoped BigOperators Classical

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

structure Ordinary (k : Nat) (w s : Spec) : Prop where
  weak_hard : k < w.hard
  strong_hard : k < s.hard
  cutoff : s.soft ≤ w.soft
  quota : s.quota ≤ w.quota
  target : w.target 0 ≤ s.target 0
  weak_constant : ∀ d, d ≤ w.quota → w.target d = w.target 0
  strong_constant : ∀ d, d ≤ s.quota → s.target d = s.target 0
  active : s.soft ≤ s.target 0

theorem rowWins_ordinary (g : Graph V) {k : Nat} {w s : Spec}
    (o : Ordinary k w s) (r : V → Nat) (hr : ∀ v, r v ≤ k) (v : V) :
    (rowWins g w r v ↔ ordinaryWins g.out r w.soft w.quota (w.target 0) v) ∧
    (rowWins g s r v ↔ ordinaryWins g.out r s.soft s.quota (s.target 0) v) := by
  have w0 : hardCount g w r v = 0 := (countAt_eq_zero g).mpr fun p _ => (hr p).trans_lt o.weak_hard
  have s0 : hardCount g s r v = 0 := (countAt_eq_zero g).mpr fun p _ => (hr p).trans_lt o.strong_hard
  constructor
  · constructor
    · rintro ⟨_,h,t⟩
      exact ⟨h,o.weak_constant _ h ▸ t⟩
    · rintro ⟨h,t⟩
      exact ⟨w0,h,(o.weak_constant _ h).symm ▸ t⟩
  · constructor
    · rintro ⟨_,h,t⟩
      exact ⟨h,o.strong_constant _ h ▸ t⟩
    · rintro ⟨h,t⟩
      exact ⟨s0,h,(o.strong_constant _ h).symm ▸ t⟩

structure Cohorts (g : Graph V) (w s : Spec) (r : V → Nat) where
  low : Finset V
  high : Finset V
  marker : Finset V
  highEnabled : V → Prop
  low_defs : ∀ v, v ∈ low ↔ r v < s.soft ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota
  high_defs : ∀ v, v ∈ high ↔ s.soft ≤ r v ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota ∧ highEnabled v
  marker_defs : ∀ v, v ∈ marker ↔ s.target 0 ≤ r v ∧
    softCount g s r v = s.quota + 1 ∧
    softCount g w r v = w.quota + 1 ∧ w.quota = s.quota

noncomputable def cohorts (g : Graph V) (w s : Spec) (r : V → Nat) (enabled : V → Prop) :
    Cohorts g w s r where
  low := Finset.univ.filter fun v => r v < s.soft ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota
  high := Finset.univ.filter fun v => s.soft ≤ r v ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota ∧ enabled v
  marker := Finset.univ.filter fun v => s.target 0 ≤ r v ∧
    softCount g s r v = s.quota + 1 ∧
    softCount g w r v = w.quota + 1 ∧ w.quota = s.quota
  highEnabled := enabled
  low_defs := by simp
  high_defs := by simp
  marker_defs := by simp

theorem Cohorts.high_marker_disjoint (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (p : Cohorts g w s r) :
    Disjoint p.high p.marker := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  have a := ((p.high_defs v).mp hv).2.1
  have b := ((p.marker_defs v).mp hw).1
  have h := o.target
  omega

theorem old_soft_count_is_exact (g : Graph V) {r r' : V → Nat} {z v : V} {s : Nat}
    (away : ∀ w, w ≠ z → r' w = r w)
    (h : softCount g ⟨s,s,0,fun _ => 0⟩ r' v <
      softCount g ⟨s,s,0,fun _ => 0⟩ r v) :
    countAt g s r v = countAt g s r' v + 1 := by
  exact (Lean2144209.Transfer.failures_drop (fun w _ h => (away w h).symm) h).2.2.2

/- Each repair either promotes one candidate's target or lowers a marker's guard. -/
theorem repair_in_cohorts (g : Graph V) {k : Nat} {w s : Spec}
    (o : Ordinary k w s) {r r' : V → Nat} (h : ∀ v, r v ≤ k) (h' : ∀ v, r' v ≤ k)
    (p : Cohorts g w s r) {v z : V}
    (away : ∀ u, u ≠ z → r' u = r u) (old : ¬ rowWins g w r v)
    (new : rowWins g s r' v)
    (includeOwn : z = v → r v < w.target 0 → s.target 0 ≤ r' z → p.highEnabled v) :
    (v = z ∧ (v ∈ p.low ∨ v ∈ p.high) ∧ s.target 0 ≤ r' z) ∨
    (v ∈ p.marker ∧ z ∈ g.out v ∧ w.soft ≤ r z ∧ r' z < s.soft) := by
  have orig := (rowWins_ordinary g o r h v).1
  have moved := (rowWins_ordinary g o r' h' v).2
  obtain self | guard := ordinary_repair g.out g.loopless o.cutoff o.quota o.target away
    (fun hx => old (orig.mpr hx)) (moved.mp new)
  · obtain ⟨rfl,small,raised,count⟩ := self
    left
    refine ⟨rfl,?_,raised⟩
    by_cases hr : r z < s.soft
    · exact .inl ((p.low_defs _).mpr ⟨hr,small,count⟩)
    · exact .inr ((p.high_defs _).mpr ⟨by omega,small,count,includeOwn rfl small raised⟩)
  · obtain ⟨hz,he,hC,oldRank,newRank,target⟩ := guard
    right
    refine ⟨(p.marker_defs _).mpr ⟨target,hC,?_,he.symm⟩,hz,oldRank,newRank⟩
    have hle : countAt g w.soft r v ≤ countAt g s.soft r v :=
      countAt_antitone g o.cutoff r v
    change countAt g s.soft r v = s.quota + 1 at hC
    have hn := away v (fun e => g.loopless z (e ▸ hz))
    have fail : w.quota < countAt g w.soft r v := by
      by_contra! hp
      exact old (orig.mpr ⟨hp,o.target.trans target⟩)
    change countAt g w.soft r v = w.quota + 1
    omega

end Lean2144209.Unary212

-- Source module: Unary144CohortCounts
namespace Lean2144209.Unary212

open scoped BigOperators Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/- Internal arrows selected for potential guard repair. -/
noncomputable def internalHeads (g : Graph V) (G : Finset V) : Finset V :=
  heads g.out G G

noncomputable def externalHeads (g : Graph V) (w s : Spec) (r : V → Nat)
    (p : Cohorts g w s r) : Finset V :=
  heads g.out p.marker ((Finset.univ \ (p.marker ∪ p.high)).filter (fun v => s.soft ≤ r v))

/- The high own-target rows seen by a marker. -/
noncomputable def simultaneousHeads (g : Graph V) (w s : Spec) (r : V → Nat)
    (p : Cohorts g w s r) : Finset V :=
  heads g.out p.marker p.high

def triangular (m : Nat) : Nat := m*(m-1)/2

theorem sum_inside_eq (out : V → Finset V) (t : Tournament out) (A : Finset V) :
    (∑ v ∈ A, inside out A v) = triangular A.card := by
  have h := twice_sum_inside out t A
  have h2 : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  unfold triangular
  omega

theorem marker_degrees (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    p.marker.card ≤ 2*s.quota+3 ∧ p.high.card ≤ 2*s.quota+1 := by
  have first : p.marker.card ≤ 2*(s.quota+1)+1 := by
    apply tournament_order_le g.out t
    intro v hv
    refine (ordinary_count_subset g.out r p.marker
      (fun w hw => o.active.trans ((p.marker_defs w).mp hw).1) v).trans ?_
    exact ((p.marker_defs v).mp hv).2.1.le
  have second : p.high.card ≤ 2*s.quota+1 := by
    apply tournament_order_le g.out t
    intro v hv
    refine (ordinary_count_subset g.out r p.high (fun w hw => ((p.high_defs w).mp hw).1) v).trans ?_
    exact ((p.high_defs v).mp hv).2.2.1
  exact ⟨by omega, second⟩

theorem sum_markers_eq (g : Graph V) {w s : Spec} {r : V → Nat}
    (p : Cohorts g w s r) :
    ∑ v ∈ p.marker, ordinaryCount g.out r s.soft v = p.marker.card*(s.quota+1) := by
  calc
    _ = ∑ v ∈ p.marker, (s.quota + 1) :=
      Finset.sum_congr rfl fun v hv => ((p.marker_defs v).mp hv).2.1
    _ = _ := by simp

theorem sum_high_le (g : Graph V) {w s : Spec} {r : V → Nat}
    (p : Cohorts g w s r) :
    ∑ v ∈ p.high, ordinaryCount g.out r s.soft v ≤ p.high.card*s.quota := by
  calc
    _ ≤ ∑ v ∈ p.high, s.quota := Finset.sum_le_sum fun v hv => ((p.high_defs v).mp hv).2.2.1
    _ = _ := by simp

theorem external_mem (g : Graph V) {w s : Spec} {r : V → Nat}
    (p : Cohorts g w s r) {v : V} (hv : v ∈ externalHeads g w s r p) :
    v ∉ p.marker ∪ p.high ∧ s.soft ≤ r v ∧ ∃ w ∈ p.marker, v ∈ g.out w := by
  unfold externalHeads heads at hv
  simpa only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,and_assoc] using hv

theorem card_internal_le (g : Graph V) (t : Tournament g.out) (G : Finset V) :
    (internalHeads g G).card ≤ min G.card (triangular G.card) := by
  apply le_min
  · exact Finset.card_le_card (card_heads_out_subset _ _ _)
  · exact (card_heads_le_arcs _ _ _).trans_eq (sum_inside_eq _ t _)

theorem count_heads_split (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (p : Cohorts g w s r) (v : V) (hv : v ∈ p.marker) :
    ordinaryCount g.out r s.soft v =
      inside g.out p.marker v + inside g.out p.high v + inside g.out (externalHeads g w s r p) v := by
  let A := p.marker
  let B := p.high
  let E := externalHeads g w s r p
  have AB : Disjoint A B := (p.high_marker_disjoint _ o).symm
  have C : Disjoint (A ∪ B) E := Finset.disjoint_left.mpr fun u hu he => (external_mem _ p he).1 hu
  have eq : (g.out v).filter (fun u => s.soft ≤ r u) =
      (g.out v).filter (· ∈ ((A ∪ B) ∪ E)) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨ho,high⟩
      by_cases hA : u ∈ A
      · exact ⟨ho,.inl (.inl hA)⟩
      by_cases hB : u ∈ B
      · exact ⟨ho,.inl (.inr hB)⟩
      refine ⟨ho,.inr ?_⟩
      unfold E externalHeads heads
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, by simpa [A,B] using And.intro hA hB⟩,high⟩,v,hv,ho⟩
    · rintro ⟨ho,(h | h) | h⟩
      · exact ⟨ho,o.active.trans ((p.marker_defs u).mp h).1⟩
      · exact ⟨ho,((p.high_defs u).mp h).1⟩
      · exact ⟨ho,(external_mem _ p h).2.1⟩
  change ((g.out v).filter (fun u => s.soft ≤ r u)).card = _
  rw [eq]
  change inside g.out ((A ∪ B) ∪ E) v = _
  rw [inside_union _ C,inside_union _ AB]

theorem marker_cross_count (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    p.marker.card * (s.quota+1) =
      triangular p.marker.card + (∑ v ∈ p.marker, inside g.out p.high v) +
      (∑ v ∈ p.marker, inside g.out (externalHeads g w s r p) v) := by
  rw [←sum_markers_eq g p]
  calc
    _ = ∑ v ∈ p.marker, (inside g.out p.marker v + inside g.out p.high v +
        inside g.out (externalHeads g w s r p) v) := Finset.sum_congr rfl (count_heads_split g o p)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_inside_eq _ t _]


theorem binom_two_eq (m : Nat) : m.choose 2 = triangular m := by
  rw [Nat.choose_two_right]
  rfl

theorem cross_spare (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    triangular (p.marker.card + p.high.card) + (externalHeads g w s r p).card
      ≤ p.marker.card*(s.quota+1) + p.high.card*s.quota := by
  let A := p.marker ∪ p.high
  let E := externalHeads g w s r p
  have hAB := (p.high_marker_disjoint g o).symm
  have hE : Disjoint A E := Finset.disjoint_left.mpr fun u hu he => (external_mem g p he).1 hu
  have hA : ∀ v ∈ A, s.soft ≤ r v := by
    intro v hv
    exact (Finset.mem_union.mp hv).elim (fun p' => o.active.trans ((p.marker_defs v).mp p').1)
      (fun p' => ((p.high_defs v).mp p').1)
  have hc := sum_inside_le g.out A r hE hA (fun v hv => (external_mem g p hv).2.1)
  have hfirst := sum_inside_eq g.out t A
  have hcard : A.card = p.marker.card+p.high.card := Finset.card_union_of_disjoint hAB
  have hhead : heads g.out p.marker E = E := by
    apply Finset.Subset.antisymm (card_heads_out_subset _ _ _)
    intro v hv
    exact Finset.mem_filter.mpr ⟨hv,(external_mem g p hv).2.2⟩
  have hins' : E.card ≤ ∑ v ∈ A, inside g.out E v := by
    have hs := card_heads_le_arcs g.out p.marker E
    rw [hhead] at hs
    refine hs.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _)
    exact Finset.subset_union_left
  have htotal := Finset.sum_union (f := fun v => ordinaryCount g.out r s.soft v) hAB
  change (∑ v ∈ A, ordinaryCount g.out r s.soft v) = _ at htotal
  rw [htotal, sum_markers_eq g p] at hc
  simpa only [←hcard] using (calc
    triangular A.card + E.card ≤ _ := Nat.add_le_add (le_of_eq hfirst.symm) hins'
    _ ≤ _ := hc
    _ ≤ _ := Nat.add_le_add_left (sum_high_le g p) _)

theorem external_number_le (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    let m := p.marker.card
    let u := p.high.card
    let e := (externalHeads g w s r p).card
    let rem := m*(s.quota+1)-triangular m
    triangular m ≤ m*(s.quota+1) ∧ e ≤ rem ∧ rem ≤ m*(u+e) ∧
      (simultaneousHeads g w s r p).card ≤ min u (rem-e) := by
  dsimp only
  let E := externalHeads g w s r p
  let M := simultaneousHeads g w s r p
  change triangular p.marker.card ≤ p.marker.card*(s.quota+1) ∧
    E.card ≤ p.marker.card*(s.quota+1)-triangular p.marker.card ∧
    p.marker.card*(s.quota+1)-triangular p.marker.card ≤ p.marker.card*(p.high.card+E.card) ∧
    M.card ≤ min p.high.card (p.marker.card*(s.quota+1)-triangular p.marker.card-E.card)
  have count := marker_cross_count g o t p
  change p.marker.card*(s.quota+1) = triangular p.marker.card +
    (∑ v ∈ p.marker, inside g.out p.high v) + (∑ v ∈ p.marker, inside g.out E v) at count
  have hE : heads g.out p.marker E = E := by
    apply Finset.Subset.antisymm (card_heads_out_subset _ _ _)
    intro v hv
    exact Finset.mem_filter.mpr ⟨hv,(external_mem g p hv).2.2⟩
  have he := card_heads_le_arcs g.out p.marker E
  rw [hE] at he
  have hm := card_heads_le_arcs g.out p.marker p.high
  have hu := Finset.card_le_card (card_heads_out_subset g.out p.marker p.high)
  have upper (A : Finset V) :
      (∑ v ∈ p.marker, inside g.out A v) ≤ p.marker.card*A.card := by
    calc
      _ ≤ ∑ _v ∈ p.marker, A.card := Finset.sum_le_sum (fun v _ =>
        Finset.card_le_card (by
          intro z hz
          exact (Finset.mem_filter.mp hz).2))
      _ = _ := by simp
  have rs := upper p.high
  have re := upper E
  change M.card ≤ p.high.card at hu
  change M.card ≤ _ at hm
  rw [Nat.mul_add p.marker.card p.high.card E.card]
  refine ⟨by omega, by omega, by omega,le_min hu (by omega)⟩

end Lean2144209.Unary212
