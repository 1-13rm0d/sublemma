module

public import Mathlib.Data.Int.Order.Basic

@[expose] public section

set_option autoImplicit false

namespace Sublemma.Data.IntervalBoxSplit

/-- Closed integer interval `[lo, hi]` representing a scaled dyadic coordinate box. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr, Inhabited

namespace IntInterval

/-- Integer membership in `[I.lo, I.hi]`. -/
def mem (x : Int) (I : IntInterval) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Left sub-interval `[I.lo, m]` produced by splitting at `m`. -/
def splitLeft (I : IntInterval) (m : Int) : IntInterval :=
  ⟨I.lo, m⟩

/-- Right sub-interval `[m, I.hi]` produced by splitting at `m`. -/
def splitRight (I : IntInterval) (m : Int) : IntInterval :=
  ⟨m, I.hi⟩

/-- Dyadic midpoint `(I.lo + I.hi) / 2` (Euclidean division). -/
def midpoint (I : IntInterval) : Int :=
  (I.lo + I.hi) / 2

/-- For a non-empty interval `I.lo ≤ I.hi`, the midpoint lies within `[I.lo, I.hi]`. -/
lemma midpoint_bounds {I : IntInterval} (h : I.lo ≤ I.hi) :
    I.lo ≤ I.midpoint ∧ I.midpoint ≤ I.hi := by
  unfold midpoint
  omega

/-- Any integer in `[I.lo, I.hi]` lies in either `[I.lo, m]` or `[m, I.hi]`. -/
lemma mem_split {x m : Int} {I : IntInterval} (hx : I.mem x) :
    (I.splitLeft m).mem x ∨ (I.splitRight m).mem x := by
  unfold mem splitLeft splitRight at *
  by_cases hxm : x ≤ m
  · exact Or.inl ⟨hx.1, hxm⟩
  · exact Or.inr ⟨le_of_not_ge hxm, hx.2⟩

end IntInterval

/-- Generic 3-axis dyadic box-splitting certificate tree parameterized by a leaf payload. -/
inductive BoxTree (Leaf : Type) where
  | leaf (payload : Leaf)
  | splitQ (m : Int) (t0 t1 : BoxTree Leaf)
  | splitR (m : Int) (t0 t1 : BoxTree Leaf)
  | splitH (m : Int) (t0 t1 : BoxTree Leaf)
  deriving Repr

/-- Executable boolean checker for a 3-axis `BoxTree` given a leaf predicate `checkLeaf`. -/
def checkBoxTree {Leaf : Type}
    (checkLeaf : Leaf → IntInterval → IntInterval → IntInterval → Bool) :
    BoxTree Leaf → IntInterval → IntInterval → IntInterval → Bool
  | .leaf p, q, r, h => checkLeaf p q r h
  | .splitQ m t0 t1, q, r, h =>
      decide (q.lo ≤ m ∧ m ≤ q.hi) &&
        checkBoxTree checkLeaf t0 (q.splitLeft m) r h &&
        checkBoxTree checkLeaf t1 (q.splitRight m) r h
  | .splitR m t0 t1, q, r, h =>
      decide (r.lo ≤ m ∧ m ≤ r.hi) &&
        checkBoxTree checkLeaf t0 q (r.splitLeft m) h &&
        checkBoxTree checkLeaf t1 q (r.splitRight m) h
  | .splitH m t0 t1, q, r, h =>
      decide (h.lo ≤ m ∧ m ≤ h.hi) &&
        checkBoxTree checkLeaf t0 q r (h.splitLeft m) &&
        checkBoxTree checkLeaf t1 q r (h.splitRight m)

/-- Existential combinator: split a certified box along the first (`q`) coordinate at `m`. -/
lemma exists_splitQ {Leaf : Type}
    {checkLeaf : Leaf → IntInterval → IntInterval → IntInterval → Bool}
    {q r h : IntInterval} (m : Int) (hm : q.lo ≤ m ∧ m ≤ q.hi)
    (h0 : ∃ t, checkBoxTree checkLeaf t (q.splitLeft m) r h = true)
    (h1 : ∃ t, checkBoxTree checkLeaf t (q.splitRight m) r h = true) :
    ∃ t, checkBoxTree checkLeaf t q r h = true := by
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨t1, ht1⟩ := h1
  refine ⟨.splitQ m t0 t1, ?_⟩
  simp only [checkBoxTree, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hm, ht0⟩, ht1⟩

/-- Existential combinator: split a certified box along the second (`r`) coordinate at `m`. -/
lemma exists_splitR {Leaf : Type}
    {checkLeaf : Leaf → IntInterval → IntInterval → IntInterval → Bool}
    {q r h : IntInterval} (m : Int) (hm : r.lo ≤ m ∧ m ≤ r.hi)
    (h0 : ∃ t, checkBoxTree checkLeaf t q (r.splitLeft m) h = true)
    (h1 : ∃ t, checkBoxTree checkLeaf t q (r.splitRight m) h = true) :
    ∃ t, checkBoxTree checkLeaf t q r h = true := by
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨t1, ht1⟩ := h1
  refine ⟨.splitR m t0 t1, ?_⟩
  simp only [checkBoxTree, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hm, ht0⟩, ht1⟩

/-- Existential combinator: split a certified box along the third (`h`) coordinate at `m`. -/
lemma exists_splitH {Leaf : Type}
    {checkLeaf : Leaf → IntInterval → IntInterval → IntInterval → Bool}
    {q r h : IntInterval} (m : Int) (hm : h.lo ≤ m ∧ m ≤ h.hi)
    (h0 : ∃ t, checkBoxTree checkLeaf t q r (h.splitLeft m) = true)
    (h1 : ∃ t, checkBoxTree checkLeaf t q r (h.splitRight m) = true) :
    ∃ t, checkBoxTree checkLeaf t q r h = true := by
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨t1, ht1⟩ := h1
  refine ⟨.splitH m t0 t1, ?_⟩
  simp only [checkBoxTree, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hm, ht0⟩, ht1⟩

/-- Generic soundness principle for `BoxTree`: any property `P` on boxes that holds on
accepted leaves and is preserved when gluing two adjacent sub-boxes along each axis
holds on the root box whenever `checkBoxTree` returns `true`. -/
lemma checkBoxTree_sound {Leaf : Type}
    {checkLeaf : Leaf → IntInterval → IntInterval → IntInterval → Bool}
    {P : IntInterval → IntInterval → IntInterval → Prop}
    (hleaf : ∀ p q r h, checkLeaf p q r h = true → P q r h)
    (hsplitQ : ∀ m q r h, q.lo ≤ m ∧ m ≤ q.hi →
      P (q.splitLeft m) r h → P (q.splitRight m) r h → P q r h)
    (hsplitR : ∀ m q r h, r.lo ≤ m ∧ m ≤ r.hi →
      P q (r.splitLeft m) h → P q (r.splitRight m) h → P q r h)
    (hsplitH : ∀ m q r h, h.lo ≤ m ∧ m ≤ h.hi →
      P q r (h.splitLeft m) → P q r (h.splitRight m) → P q r h)
    {t : BoxTree Leaf} {q r h : IntInterval}
    (ht : checkBoxTree checkLeaf t q r h = true) :
    P q r h := by
  induction t generalizing q r h with
  | leaf p =>
      exact hleaf p q r h ht
  | splitQ m t0 t1 ih0 ih1 =>
      simp only [checkBoxTree, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hsplitQ m q r h ht.1.1 (ih0 ht.1.2) (ih1 ht.2)
  | splitR m t0 t1 ih0 ih1 =>
      simp only [checkBoxTree, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hsplitR m q r h ht.1.1 (ih0 ht.1.2) (ih1 ht.2)
  | splitH m t0 t1 ih0 ih1 =>
      simp only [checkBoxTree, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hsplitH m q r h ht.1.1 (ih0 ht.1.2) (ih1 ht.2)

/-- Pointwise soundness for any enclosure relation `mem : α → IntInterval → Prop` closed
under interval splitting: a passing `BoxTree` witnesses a passing leaf enclosing `(x, y, z)`. -/
lemma checkBoxTree_pointwise {α Leaf : Type}
    {mem : α → IntInterval → Prop}
    (hmem_split : ∀ (x : α) (I : IntInterval) (m : Int),
      I.lo ≤ m ∧ m ≤ I.hi → mem x I → mem x (I.splitLeft m) ∨ mem x (I.splitRight m))
    {checkLeaf : Leaf → IntInterval → IntInterval → IntInterval → Bool}
    {t : BoxTree Leaf} {q r h : IntInterval} {x y z : α}
    (ht : checkBoxTree checkLeaf t q r h = true)
    (hx : mem x q) (hy : mem y r) (hz : mem z h) :
    ∃ p q' r' h', mem x q' ∧ mem y r' ∧ mem z h' ∧ checkLeaf p q' r' h' = true := by
  refine checkBoxTree_sound
    (P := fun q r h => mem x q → mem y r → mem z h →
      ∃ p q' r' h', mem x q' ∧ mem y r' ∧ mem z h' ∧ checkLeaf p q' r' h' = true)
    (fun p q r h hp hxq hyr hzh => ⟨p, q, r, h, hxq, hyr, hzh, hp⟩)
    (fun m q r h hm h0 h1 hxq hyr hzh => by
      rcases hmem_split x q m hm hxq with hx0 | hx1
      · exact h0 hx0 hyr hzh
      · exact h1 hx1 hyr hzh)
    (fun m q r h hm h0 h1 hxq hyr hzh => by
      rcases hmem_split y r m hm hyr with hy0 | hy1
      · exact h0 hxq hy0 hzh
      · exact h1 hxq hy1 hzh)
    (fun m q r h hm h0 h1 hxq hyr hzh => by
      rcases hmem_split z h m hm hzh with hz0 | hz1
      · exact h0 hxq hyr hz0
      · exact h1 hxq hyr hz1)
    ht hx hy hz

end Sublemma.Data.IntervalBoxSplit
