module

@[expose] public section

namespace Sublemma.Logic.CongruenceCert

inductive Node where
  | const (name : String)
  | app (fn arg : Nat)
  deriving DecidableEq

inductive Step where
  | refl (t : Nat)
  | assump (idx : Nat)
  | symm (p : Nat)
  | trans (p q : Nat)
  | cong (u v pf px : Nat)

abbrev Pair := Nat × Nat

def ordered (ns : Array Node) (i : Nat) : Bool :=
  match ns[i]? with
  | some (.app f x) => decide (f < i ∧ x < i)
  | some (.const _) => true
  | none => false

/-- Evaluate a ground term. Invalid references are unreachable on checked inputs. -/
def eval {α : Type u} (ns : Array Node) (app : α → α → α) (env : String → α)
    (i : Nat) : α :=
  match ns[i]? with
  | some (.const s) => env s
  | some (.app f x) =>
    if _h : f < i ∧ x < i then app (eval ns app env f) (eval ns app env x) else env ""
  | none => env ""
termination_by i
decreasing_by exact _h.1; exact _h.2

def inferStep (ns : Array Node) (hs prev : Array Pair) : Step → Option Pair
  | .refl t => if t < ns.size then some (t, t) else none
  | .assump i => hs[i]?
  | .symm p => (prev[p]?).map Prod.swap
  | .trans p q => do
    let a ← prev[p]?
    let b ← prev[q]?
    if a.2 = b.1 then some (a.1, b.2) else none
  | .cong u v pf px => do
    let f ← prev[pf]?
    let x ← prev[px]?
    if ns[u]? = some (.app f.1 x.1) ∧ ns[v]? = some (.app f.2 x.2)
      then some (u, v) else none

/-- Only the preceding conclusions are visible to the next step. -/
def prefixProof (ns : Array Node) (hs : Array Pair) (steps : Array Step) :
    Nat → Option (Array Pair)
  | 0 => some #[]
  | i+1 => do
    let prev ← prefixProof ns hs steps i
    let s ← steps[i]?
    let p ← inferStep ns hs prev s
    return prev.push p

def checkCert (ns : Array Node) (hs : Array Pair) (steps : Array Step)
    (root : Nat) (goal : Pair) : Bool :=
  (Array.range ns.size).all (ordered ns) &&
  hs.all (fun p => decide (p.1 < ns.size ∧ p.2 < ns.size)) &&
  decide (((prefixProof ns hs steps steps.size).bind (·[root]?)) = some goal)

variable {α : Type u} {ns : Array Node} {app : α → α → α} {env : String → α}
  {hs : Array Pair} {steps : Array Step}

def Holds (val : Nat → α) (p : Pair) : Prop := val p.1 = val p.2

def Valid (val : Nat → α) (ps : Array Pair) : Prop :=
  ∀ (i : Nat) p, ps[i]? = some p → Holds val p

theorem eval_app (ord : (Array.range ns.size).all (ordered ns) = true)
    {i f x : Nat} (e : ns[i]? = some (.app f x)) :
    eval ns app env i = app (eval ns app env f) (eval ns app env x) := by
  have hi : i < ns.size := by
    apply Nat.lt_of_not_ge
    intro h
    simp [Array.getElem?_eq_none h] at e
  have h := Array.all_eq_true.mp ord i (by simpa using hi)
  simp [ordered, e] at h
  rw [eval]
  simp [e, h]

theorem infer_sound (ord : (Array.range ns.size).all (ordered ns) = true)
    (assumptions : Valid (eval ns app env) hs) {prev : Array Pair}
    (ih : Valid (eval ns app env) prev) (s : Step) (p : Pair)
    (ok : inferStep ns hs prev s = some p) : Holds (eval ns app env) p := by
  cases s with
  | refl t =>
    simp [inferStep] at ok
    obtain ⟨_, rfl⟩ := ok
    exact Eq.refl _
  | assump i => exact assumptions i p ok
  | symm i =>
    simp [inferStep] at ok
    obtain ⟨l, r, ha, rfl⟩ := ok
    exact Eq.symm (ih i (l, r) ha)
  | trans i j =>
    simp only [inferStep, bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨a, ha, b, hb, mid, rfl⟩ := ok
    have left := ih i a ha
    unfold Holds at left
    rw [mid] at left
    exact Eq.trans left (ih j b hb)
  | cong u v i j =>
    simp only [inferStep, bind, Option.bind_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨f, hf, x, hx, ⟨hu, hv⟩, rfl⟩ := ok
    unfold Holds
    dsimp
    rw [eval_app ord hu, eval_app ord hv]
    exact congr (congr (Eq.refl app) (ih i f hf)) (ih j x hx)

theorem checkCert_sound {root : Nat} {goal : Pair}
    (ok : checkCert ns hs steps root goal = true)
    (assumptions : Valid (eval ns app env) hs) : Holds (eval ns app env) goal := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨ord, _⟩, ps, hps, hr⟩ := ok
  suffices ∀ n arr, prefixProof ns hs steps n = some arr → Valid (eval ns app env) arr from
    this steps.size ps hps root goal hr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro arr h i p hp
    cases n with
    | zero =>
      simp only [prefixProof, Option.some.injEq] at h
      subst arr
      simp at hp
    | succ k =>
      simp only [prefixProof, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨prev, hprev, s, _, q, hq, rfl⟩ := h
      have valid := ih k (Nat.lt_succ_self k) prev hprev
      rw [Array.getElem?_push] at hp
      split at hp
      · exact Option.some.inj hp ▸ infer_sound ord assumptions valid s q hq
      · exact valid i p hp

end Sublemma.Logic.CongruenceCert
