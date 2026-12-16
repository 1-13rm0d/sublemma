module

public import Mathlib

/-!
# A counterexample to the predicted codimension of a unicuspidal stratum

Source: https://arxiv.org/abs/2006.09580v4

Conjecture 3.6 is interpreted with a sum over all circuits in formula (14)
and a fixed reference decomposition at each weight. The affine cone of
coefficient frames adds one to both dimensions, preserving codimension.
-/

@[expose] public section

namespace Sublemma.Arxiv200609580

open Finset Polynomial
open scoped BigOperators

/-- A coefficient frame of (n+1) homogeneous binary forms of degree (d),
    stored in the chart in which the second source coordinate is one. -/
abbrev Frame (n d : ℕ) := Fin (n + 1) → Fin (d + 1) → ℂ

/-- The polynomial in a source chart centered at a specified point of the projective line. -/
noncomputable def localPoly {n d : ℕ} (f : Frame n d) (p : Option ℂ) (i : Fin (n + 1)) :
    ℂ[X] :=
  match p with
  | some a => ∑ j : Fin (d + 1), C (f i j) * (X + C a) ^ j.val
  | none => ∑ j : Fin (d + 1), C (f i j) * X ^ (d - j.val)

noncomputable def pointValue {n d : ℕ} (f : Frame n d) (p : Option ℂ) (i : Fin (n + 1)) : ℂ :=
  (localPoly f p i).coeff 0

/-- A base-point-free, nondegenerate degree-(d) map. -/
def ValidFrame {n d : ℕ} (f : Frame n d) : Prop :=
  (∀ p, ∃ i, pointValue f p i ≠ 0) ∧ LinearIndependent ℂ (localPoly f (some 0))

def Separates {n d : ℕ} (f : Frame n d) : Prop :=
  ∀ p q : Option ℂ, p ≠ q → ∃ i j,
    pointValue f p i * pointValue f q j ≠ pointValue f p j * pointValue f q i

def Immersed {n d : ℕ} (f : Frame n d) (p : Option ℂ) : Prop :=
  ∃ i j, pointValue f p i * (localPoly f p j).coeff 1 ≠
    pointValue f p j * (localPoly f p i).coeff 1

/-- Orders of nonzero pullbacks of homogeneous forms. In a target chart the corresponding
    affine polynomials differ by powers of a unit. Polynomial jets give all orders of germs. -/
def ValueSet {n d : ℕ} (f : Frame n d) (p : Option ℂ) : Set ℕ :=
  {s | ∃ (e : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous e ∧
    (MvPolynomial.eval₂ Polynomial.C (localPoly f p) P).trailingDegree = s}

/-- The vanishing sequence of the linear series at the designated cusp. -/
def VanishingSet {n d : ℕ} (f : Frame n d) (p : Option ℂ) : Set ℕ :=
  {s | ∃ c : Fin (n + 1) → ℂ,
    (∑ i, C (c i) * localPoly f p i).trailingDegree = s}

/-- The affine cone of the stratum with exactly one singularity, a cusp with the given data. -/
def Stratum (n d : ℕ) (S : AddSubmonoid ℕ) (k : List ℕ) : Set (Frame n d) :=
  {f | ValidFrame f ∧ Separates f ∧ ∃ p,
    ¬ Immersed f p ∧ (∀ q, q ≠ p → Immersed f q) ∧
    ValueSet f p = (S : Set ℕ) ∧ VanishingSet f p = insert 0 (↑k.toFinset : Set ℕ)}

/-- The codimension of the closure in the open space of nondegenerate frames. -/
noncomputable def codimension {n d : ℕ} (V : Set (Frame n d)) : ℕ :=
  let I := MvPolynomial.vanishingIdeal ℂ
    ((fun f (ij : Fin (n + 1) × Fin (d + 1)) => f ij.1 ij.2) '' V)
  (n + 1) * (d + 1) - ((ringKrullDim (MvPolynomial _ ℂ ⧸ I)).unbotD ⊤).toNat

/-- Multiplicity vectors for the partitions of a prescribed weighted sum. -/
def partitions : List ℕ → ℕ → List (List ℕ)
  | [], m => if m = 0 then [[]] else []
  | k :: ks, m =>
    (List.range (m / k + 1)).reverse.flatMap fun a =>
      (partitions ks (m - a * k)).map (a :: ·)

def weight (ks a : List ℕ) : ℕ := ((ks.zipWith (· * ·) a).sum)

/-- All subvectors of a multiplicity vector. -/
def subvectors : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: as => (List.range (a + 1)).flatMap fun b => (subvectors as).map (b :: ·)

def irreducibleParts (ks : List ℕ) (s : ℕ) : List (List ℕ) :=
  (partitions ks s).filter fun a => (subvectors a).all fun b =>
    b == a || (weight ks b == 0) || (partitions ks (weight ks b)).length == 1

noncomputable def gapsBelow (S : AddSubmonoid ℕ) (c : ℕ) : Finset ℕ :=
  open Classical in (range c).filter (· ∉ S)

def rho (G : Finset ℕ) (s : ℕ) : ℕ := (G.filter (s < ·)).card

/-- The column labels and exponent differences in the matroid of §3. -/
def columns (k : List ℕ) (c : ℕ) : List (ℕ × List ℤ) :=
  (List.range c).flatMap fun s =>
    if 0 < s then
      match irreducibleParts k s with
      | [] => []
      | a :: as => as.map fun b => (s, b.zipWith (fun x y => (x : ℤ) - y) a)
    else []

/-- Gram determinant over the integers detects linear independence over ℂ. -/
def gramDet (cols : List (ℕ × List ℤ)) : ℤ :=
  (Matrix.of fun (i j : Fin cols.length) =>
    ((cols[i].2.zipWith (· * ·) cols[j].2).sum)).det

def circuit (cols : List (ℕ × List ℤ)) : Bool :=
  gramDet cols == 0 && (List.range cols.length).all fun i => gramDet (cols.eraseIdx i) != 0

def circuitWeight (G : Finset ℕ) (cs : List (ℕ × List ℤ))
    (I : Finset (Fin cs.length)) : ℕ :=
  let sub := ((List.finRange cs.length).filter fun i => i ∈ I).map fun i => cs[i]
  if circuit sub then rho G ((sub.map Prod.fst).max?.getD 0) else 0

def defect (G : Finset ℕ) (k : List ℕ) (c : ℕ) : ℕ :=
  let cs := columns k c
  ∑ I ∈ (univ : Finset (Fin cs.length)).powerset, circuitWeight G cs I

noncomputable def missingGenerators (S : AddSubmonoid ℕ) (k : List ℕ) (c : ℕ) : Finset ℕ :=
  open Classical in
  (range c).filter fun s => 0 < s ∧ s ∈ S ∧ s ∉ k ∧
    ¬ ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ a + b = s

open Classical in
noncomputable def predicted (S : AddSubmonoid ℕ) (k : List ℕ) (c : ℕ) : ℤ :=
  let G := gapsBelow S c
  let ψ := fun s => (irreducibleParts k s).length - 1
  let missing := (missingGenerators S k c).sort
  let m := min missing.length (∑ᶠ s : ℕ, if s ∈ S then ψ s else 0)
  ((k.zipIdx 1).map fun (a, i) => (a : ℤ) - i).sum +
    (∑ s ∈ (range (2 * G.card + 1)).filter (· ∈ S), (ψ s * rho G s : ℕ) : ℤ) -
    (((missing.take m).map (rho G)).sum : ℤ) - (defect G k c : ℤ) - 1

namespace Disproof

def kL : List ℕ := [14, 15, 16, 17, 18, 19, 20, 42, 43]

def S0 : AddSubmonoid ℕ := AddSubmonoid.closure {14, 15, 16, 17, 18, 19, 20}

def Tsm : AddSubmonoid ℕ where
  carrier := {t | t = 0 ∨ (14 ≤ t ∧ t ≤ 20) ∨ (28 ≤ t ∧ t ≤ 40) ∨ 42 ≤ t}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    omega
  zero_mem' := by simp

lemma gen_mem {t : ℕ} (h1 : 14 ≤ t) (h2 : t ≤ 20) : t ∈ S0 :=
  AddSubmonoid.subset_closure (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)

lemma mid_mem {t : ℕ} (h1 : 28 ≤ t) (h2 : t ≤ 40) : t ∈ S0 := by
  have : t = min (t - 14) 20 + (t - min (t - 14) 20) := by omega
  rw [this]
  exact S0.add_mem (gen_mem (by omega) (by omega)) (gen_mem (by omega) (by omega))

lemma big_mem : ∀ t, 42 ≤ t → t ∈ S0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases h55 : t = 55
    · subst h55
      exact S0.add_mem (mid_mem (t := 40) (by omega) (by omega)) (gen_mem (t := 15) (by omega) (by omega))
    · have e : t = (t - 14) + 14 := by omega
      rw [e]
      refine S0.add_mem ?_ (gen_mem (by omega) (by omega))
      by_cases h : t - 14 ≤ 40
      · exact mid_mem (by omega) h
      · exact ih _ (by omega) (by omega)

lemma mem_S0 (t : ℕ) : t ∈ S0 ↔ (t = 0 ∨ (14 ≤ t ∧ t ≤ 20) ∨ (28 ≤ t ∧ t ≤ 40) ∨ 42 ≤ t) := by
  constructor
  · intro h
    have : S0 ≤ Tsm := by
      refine AddSubmonoid.closure_le.2 ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      show x = 0 ∨ (14 ≤ x ∧ x ≤ 20) ∨ (28 ≤ x ∧ x ≤ 40) ∨ 42 ≤ x
      omega
    exact this h
  · rintro (h | h | h | h)
    · subst h; exact S0.zero_mem
    · exact gen_mem h.1 h.2
    · exact mid_mem h.1 h.2
    · exact big_mem t h

def G0 : Finset ℕ :=
  (range 42).filter fun t => ¬ (t = 0 ∨ (14 ≤ t ∧ t ≤ 20) ∨ (28 ≤ t ∧ t ≤ 40) ∨ 42 ≤ t)

lemma gaps_eq : gapsBelow S0 42 = G0 := by
  ext t
  simp only [gapsBelow, G0, mem_filter, mem_range, mem_S0]

/-! The frame. -/

def ex : Fin 10 → ℕ := ![0, 14, 15, 16, 17, 18, 19, 20, 42, 43]

lemma ex_le (i : Fin 10) : ex i ≤ 43 := by fin_cases i <;> decide

lemma ex_ne_one (i : Fin 10) : ex i ≠ 1 := by fin_cases i <;> decide

lemma ex_mem (i : Fin 10) : ex i ∈ S0 := by
  rw [mem_S0]; fin_cases i <;> simp [ex]

lemma ex_inj : Function.Injective ex := by decide

noncomputable def f0 : Frame 9 43 := fun i j => if j.val = ex i then 1 else 0

lemma lp_some (a : ℂ) (i : Fin 10) : localPoly f0 (some a) i = (X + C a) ^ ex i := by
  simp only [localPoly, f0]
  rw [Finset.sum_eq_single (⟨ex i, Nat.lt_succ_of_le (ex_le i)⟩ : Fin 44)]
  · simp
  · intro j _ hj
    have : j.val ≠ ex i := fun h => hj (Fin.ext h)
    simp [this]
  · simp

lemma lp_none (i : Fin 10) : localPoly f0 none i = X ^ (43 - ex i) := by
  simp only [localPoly, f0]
  rw [Finset.sum_eq_single (⟨ex i, Nat.lt_succ_of_le (ex_le i)⟩ : Fin 44)]
  · simp
  · intro j _ hj
    have : j.val ≠ ex i := fun h => hj (Fin.ext h)
    simp [this]
  · simp

lemma lp_zero : localPoly f0 (some 0) = fun i => X ^ ex i := by
  funext i; rw [lp_some]; simp

lemma pv_some (a : ℂ) (i : Fin 10) : pointValue f0 (some a) i = a ^ ex i := by
  simp [pointValue, lp_some, coeff_X_add_C_pow]

lemma c1_some (a : ℂ) (i : Fin 10) :
    (localPoly f0 (some a) i).coeff 1 = a ^ (ex i - 1) * (ex i : ℂ) := by
  simp [lp_some, coeff_X_add_C_pow]

lemma pv_none (i : Fin 10) : pointValue f0 none i = if ex i = 43 then 1 else 0 := by
  simp only [pointValue, lp_none, coeff_X_pow]
  have := ex_le i
  split_ifs <;> first | rfl | omega

lemma c1_none (i : Fin 10) : (localPoly f0 none i).coeff 1 = if ex i = 42 then 1 else 0 := by
  simp only [lp_none, coeff_X_pow]
  have := ex_le i
  split_ifs <;> first | rfl | omega

lemma valid : ValidFrame f0 := by
  refine ⟨?_, ?_⟩
  · rintro (_ | a)
    · exact ⟨9, by rw [pv_none]; simp [ex]⟩
    · exact ⟨0, by rw [pv_some]; simp [ex]⟩
  · rw [lp_zero]
    have h := (Polynomial.basisMonomials ℂ).linearIndependent.comp ex ex_inj
    rw [coe_basisMonomials] at h
    convert h using 1
    funext i
    simp [Function.comp, X_pow_eq_monomial]

lemma separates : Separates f0 := by
  rintro (_ | a) (_ | b) hpq
  · exact absurd rfl hpq
  · refine ⟨9, 0, ?_⟩
    rw [pv_none, pv_none, pv_some, pv_some]; simp [ex]
  · refine ⟨0, 9, ?_⟩
    rw [pv_none, pv_none, pv_some, pv_some]; simp [ex]
  · by_contra h
    push Not at h
    have h1 := h 0 1
    have h2 := h 0 2
    simp only [pv_some] at h1 h2
    simp [ex] at h1 h2
    apply hpq
    congr 1
    by_cases ha : a = 0
    · subst ha
      have : b ^ 14 = 0 := by simpa using h1
      exact (pow_eq_zero_iff (by norm_num)).1 this |>.symm
    · have hb : a ^ 14 ≠ 0 := pow_ne_zero _ ha
      have e1 : a ^ 15 = a * a ^ 14 := by ring
      have e2 : b ^ 15 = b * b ^ 14 := by ring
      have : a * a ^ 14 = b * a ^ 14 := by rw [← e1, h1, ← e2] at *; linear_combination h2.symm
      exact mul_right_cancel₀ hb this

lemma c1_zero (i : Fin 10) : (localPoly f0 (some 0) i).coeff 1 = 0 := by
  rw [c1_some]
  have hi := ex_ne_one i
  rcases Nat.eq_zero_or_pos (ex i) with h0 | h0
  · simp [h0]
  · have : ex i - 1 ≠ 0 := by omega
    simp [zero_pow this]

lemma not_imm : ¬ Immersed f0 (some 0) := by
  rintro ⟨i, j, h⟩
  apply h
  rw [c1_zero, c1_zero]
  ring

lemma imm (q : Option ℂ) (hq : q ≠ some 0) : Immersed f0 q := by
  rcases q with _ | a
  · refine ⟨9, 8, ?_⟩
    rw [pv_none, pv_none, c1_none, c1_none]; simp [ex]
  · have ha : a ≠ 0 := fun h => hq (by rw [h])
    refine ⟨0, 1, ?_⟩
    rw [pv_some, pv_some, c1_some, c1_some]; simp [ex, ha]

lemma trail_mem {Q : ℂ[X]} {s : ℕ} (h : Q.trailingDegree = s) : Q.coeff s ≠ 0 := by
  have hQ : Q ≠ 0 := by
    rintro rfl; simp at h
  rw [trailingDegree_eq_natTrailingDegree hQ] at h
  have : Q.natTrailingDegree = s := by exact_mod_cast h
  rw [← this]
  exact coeff_natTrailingDegree_ne_zero.2 hQ

lemma eval_coeff (P : MvPolynomial (Fin 10) ℂ) :
    ∀ t, t ∉ S0 → (MvPolynomial.eval₂ Polynomial.C (fun i => (X : ℂ[X]) ^ ex i) P).coeff t = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro t ht
    have : t ≠ 0 := by rintro rfl; exact ht S0.zero_mem
    simp [coeff_C, this]
  | add p q hp hq =>
    intro t ht
    simp [hp t ht, hq t ht]
  | mul_X p i hp =>
    intro t ht
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, coeff_mul_X_pow']
    split_ifs with hle
    · apply hp
      intro hm
      apply ht
      have := S0.add_mem hm (ex_mem i)
      rwa [Nat.sub_add_cancel hle] at this
    · rfl

lemma valueSet_eq : ValueSet f0 (some 0) = (S0 : Set ℕ) := by
  ext s
  simp only [ValueSet, lp_zero, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨e, P, _, hP⟩
    by_contra hs
    exact trail_mem hP (eval_coeff P s hs)
  · intro hs
    suffices H : ∃ e, ∃ P : MvPolynomial (Fin 10) ℂ, P.IsHomogeneous e ∧
        MvPolynomial.eval₂ Polynomial.C (fun i => (X : ℂ[X]) ^ ex i) P = X ^ s by
      obtain ⟨e, P, hP, he⟩ := H
      exact ⟨e, P, hP, by rw [he, trailingDegree_X_pow]⟩
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi⟩ : ∃ i, ex i = x := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
      exact ⟨1, MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _, by simp [hi]⟩
    | zero => exact ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, P, hP, hPe⟩ := hx
      obtain ⟨e', P', hP', hPe'⟩ := hy
      exact ⟨e + e', P * P', hP.mul hP', by rw [MvPolynomial.eval₂_mul, hPe, hPe', pow_add]⟩

lemma ex_in_k (i : Fin 10) : ex i ∈ insert 0 (↑kL.toFinset : Set ℕ) := by
  fin_cases i <;> simp [ex, kL]

lemma vanishingSet_eq : VanishingSet f0 (some 0) = insert 0 (↑kL.toFinset : Set ℕ) := by
  ext s
  simp only [VanishingSet, lp_zero, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc⟩
    have h := trail_mem hc
    rw [finsetSum_coeff] at h
    simp only [coeff_C_mul_X_pow] at h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have : s = ex i := by by_contra hne; simp [hne] at hi
    rw [this]; exact ex_in_k i
  · intro hs
    obtain ⟨i, rfl⟩ : ∃ i, ex i = s := by
      have h' : s = 0 ∨ s ∈ kL := by simpa using hs
      simp only [kL, List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
        ⟨8, rfl⟩, ⟨9, rfl⟩]
    refine ⟨Pi.single (M := fun _ => ℂ) i 1, ?_⟩
    have : (∑ j, C (Pi.single (M := fun _ => ℂ) i 1 j) * (X : ℂ[X]) ^ ex j) = X ^ ex i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [this, trailingDegree_X_pow]

lemma stratum_nonempty : (Stratum 9 43 S0 kL).Nonempty :=
  ⟨f0, valid, separates, some 0, not_imm, imm, valueSet_eq, vanishingSet_eq⟩

def cs0 : List (ℕ × List ℤ) :=
  [(30, [-1, 2, -1, 0, 0, 0, 0, 0, 0]),
   (31, [-1, 1, 1, -1, 0, 0, 0, 0, 0]),
   (32, [-1, 1, 0, 1, -1, 0, 0, 0, 0]),
   (32, [-1, 0, 2, 0, -1, 0, 0, 0, 0]),
   (33, [-1, 1, 0, 0, 1, -1, 0, 0, 0]),
   (33, [-1, 0, 1, 1, 0, -1, 0, 0, 0]),
   (34, [-1, 1, 0, 0, 0, 1, -1, 0, 0]),
   (34, [-1, 0, 1, 0, 1, 0, -1, 0, 0]),
   (34, [-1, 0, 0, 2, 0, 0, -1, 0, 0]),
   (35, [0, -1, 1, 0, 0, 1, -1, 0, 0]),
   (35, [0, -1, 0, 1, 1, 0, -1, 0, 0]),
   (36, [0, 0, -1, 1, 0, 1, -1, 0, 0]),
   (36, [0, 0, -1, 0, 2, 0, -1, 0, 0]),
   (37, [0, 0, 0, -1, 1, 1, -1, 0, 0]),
   (38, [0, 0, 0, 0, -1, 2, -1, 0, 0])]

lemma cols_eq : columns kL 42 = cs0 := by decide +kernel

def sel (l : List ℕ) : Finset (Fin cs0.length) := univ.filter fun j => j.val ∈ l

def L0 : List (Finset (Fin cs0.length)) :=
  [sel [0, 6, 9]]


def L1 : List (Finset (Fin cs0.length)) :=
  [sel [1, 6, 11]]


def L2 : List (Finset (Fin cs0.length)) :=
  [sel [1, 7, 10]]


def L3 : List (Finset (Fin cs0.length)) :=
  [sel [2, 6, 13]]


def L4 : List (Finset (Fin cs0.length)) :=
  [sel [2, 8, 10]]


def L5 : List (Finset (Fin cs0.length)) :=
  [sel [3, 7, 12]]


def L6 : List (Finset (Fin cs0.length)) :=
  [sel [4, 6, 14]]


def L7 : List (Finset (Fin cs0.length)) :=
  [sel [4, 7, 9]]


def L8 : List (Finset (Fin cs0.length)) :=
  [sel [5, 7, 13]]


def L9 : List (Finset (Fin cs0.length)) :=
  [sel [5, 8, 11]]


def L10 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 2, 3]]


def L11 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 9, 11]]


def L12 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 4, 5]]


def L13 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 8, 12]]


def L14 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 9, 13]]


def L15 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 10, 12]]


def L16 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 6, 7]]


def L17 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 7, 14]]


def L18 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 9, 14]]


def L19 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 10, 11]]


def L20 : List (Finset (Fin cs0.length)) :=
  [sel [0, 6, 7, 14]]


def L21 : List (Finset (Fin cs0.length)) :=
  [sel [0, 7, 9, 14]]


def L22 : List (Finset (Fin cs0.length)) :=
  [sel [0, 8, 10, 12]]


def L23 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 7, 8]]


def L24 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 11, 13]]


def L25 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 4, 5]]


def L26 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 9, 13]]


def L27 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 10, 12]]


def L28 : List (Finset (Fin cs0.length)) :=
  [sel [1, 4, 9, 10]]


def L29 : List (Finset (Fin cs0.length)) :=
  [sel [1, 4, 11, 14]]


def L30 : List (Finset (Fin cs0.length)) :=
  [sel [1, 4, 12, 13]]


def L31 : List (Finset (Fin cs0.length)) :=
  [sel [1, 5, 6, 8]]


def L32 : List (Finset (Fin cs0.length)) :=
  [sel [1, 5, 10, 13]]


def L33 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 9, 11]]


def L34 : List (Finset (Fin cs0.length)) :=
  [sel [2, 4, 11, 12]]


def L35 : List (Finset (Fin cs0.length)) :=
  [sel [2, 4, 13, 14]]


def L36 : List (Finset (Fin cs0.length)) :=
  [sel [2, 5, 6, 7]]


def L37 : List (Finset (Fin cs0.length)) :=
  [sel [2, 5, 9, 14]]


def L38 : List (Finset (Fin cs0.length)) :=
  [sel [2, 5, 10, 11]]


def L39 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 9, 12]]


def L40 : List (Finset (Fin cs0.length)) :=
  [sel [3, 5, 8, 14]]


def L41 : List (Finset (Fin cs0.length)) :=
  [sel [3, 5, 9, 10]]


def L42 : List (Finset (Fin cs0.length)) :=
  [sel [3, 5, 11, 14]]


def L43 : List (Finset (Fin cs0.length)) :=
  [sel [3, 5, 12, 13]]


def L44 : List (Finset (Fin cs0.length)) :=
  [sel [3, 8, 11, 14]]


def L45 : List (Finset (Fin cs0.length)) :=
  [sel [4, 5, 9, 13]]


def L46 : List (Finset (Fin cs0.length)) :=
  [sel [4, 5, 10, 12]]


def L47 : List (Finset (Fin cs0.length)) :=
  [sel [6, 7, 9, 14]]


def L48 : List (Finset (Fin cs0.length)) :=
  [sel [6, 7, 10, 11]]


def L49 : List (Finset (Fin cs0.length)) :=
  [sel [6, 8, 10, 13]]


def L50 : List (Finset (Fin cs0.length)) :=
  [sel [7, 8, 11, 13]]


def L51 : List (Finset (Fin cs0.length)) :=
  [sel [9, 10, 11, 14]]


def L52 : List (Finset (Fin cs0.length)) :=
  [sel [9, 10, 12, 13]]


def L53 : List (Finset (Fin cs0.length)) :=
  [sel [11, 12, 13, 14]]


def L54 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 2, 7, 12]]


def L55 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 3, 6, 13]]


def L56 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 3, 7, 8]]


def L57 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 3, 8, 10]]


def L58 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 3, 8, 12]]


def L59 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 3, 11, 13]]


def L60 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 4, 6, 10]]


def L61 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 4, 7, 11]]


def L62 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 4, 10, 14]]


def L63 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 5, 8, 9]]


def L64 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 6, 10, 14]]


def L65 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 7, 8, 12]]


def L66 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 7, 11, 14]]


def L67 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 9, 10, 14]]


def L68 : List (Finset (Fin cs0.length)) :=
  [sel [0, 1, 10, 11, 14]]


def L69 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 3, 6, 11]]


def L70 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 3, 7, 8]]


def L71 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 3, 7, 10]]


def L72 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 3, 11, 13]]


def L73 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 4, 7, 13]]


def L74 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 4, 8, 11]]


def L75 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 5, 6, 14]]


def L76 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 5, 7, 9]]


def L77 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 5, 7, 14]]


def L78 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 5, 11, 12]]


def L79 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 5, 13, 14]]


def L80 : List (Finset (Fin cs0.length)) :=
  [sel [0, 2, 7, 13, 14]]


def L81 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 4, 6, 12]]


def L82 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 4, 12, 14]]


def L83 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 5, 6, 10]]


def L84 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 6, 11, 13]]


def L85 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 6, 12, 14]]


def L86 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 7, 8, 10]]


def L87 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 9, 11, 13]]


def L88 : List (Finset (Fin cs0.length)) :=
  [sel [0, 3, 9, 12, 14]]


def L89 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 5, 6, 13]]


def L90 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 5, 8, 10]]


def L91 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 5, 8, 12]]


def L92 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 5, 11, 12]]


def L93 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 5, 13, 14]]


def L94 : List (Finset (Fin cs0.length)) :=
  [sel [0, 4, 8, 11, 12]]


def L95 : List (Finset (Fin cs0.length)) :=
  [sel [0, 5, 6, 13, 14]]


def L96 : List (Finset (Fin cs0.length)) :=
  [sel [0, 5, 9, 13, 14]]


def L97 : List (Finset (Fin cs0.length)) :=
  [sel [0, 5, 10, 11, 12]]


def L98 : List (Finset (Fin cs0.length)) :=
  [sel [0, 6, 8, 12, 13]]


def L99 : List (Finset (Fin cs0.length)) :=
  [sel [0, 6, 10, 11, 14]]


def L100 : List (Finset (Fin cs0.length)) :=
  [sel [0, 6, 10, 12, 13]]


def L101 : List (Finset (Fin cs0.length)) :=
  [sel [0, 7, 9, 10, 11]]


def L102 : List (Finset (Fin cs0.length)) :=
  [sel [0, 7, 10, 11, 14]]


def L103 : List (Finset (Fin cs0.length)) :=
  [sel [0, 8, 9, 10, 13]]


def L104 : List (Finset (Fin cs0.length)) :=
  [sel [0, 8, 9, 12, 13]]


def L105 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 3, 6, 9]]


def L106 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 3, 8, 12]]


def L107 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 4, 6, 12]]


def L108 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 4, 8, 9]]


def L109 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 4, 12, 14]]


def L110 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 5, 6, 10]]


def L111 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 5, 7, 11]]


def L112 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 5, 8, 13]]


def L113 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 6, 12, 14]]


def L114 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 11, 12, 14]]


def L115 : List (Finset (Fin cs0.length)) :=
  [sel [1, 2, 12, 13, 14]]


def L116 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 4, 6, 8]]


def L117 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 4, 7, 13]]


def L118 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 4, 8, 11]]


def L119 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 4, 8, 14]]


def L120 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 4, 10, 13]]


def L121 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 5, 6, 14]]


def L122 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 5, 7, 9]]


def L123 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 5, 9, 12]]


def L124 : List (Finset (Fin cs0.length)) :=
  [sel [1, 3, 6, 8, 14]]


def L125 : List (Finset (Fin cs0.length)) :=
  [sel [1, 4, 5, 7, 12]]


def L126 : List (Finset (Fin cs0.length)) :=
  [sel [1, 4, 5, 8, 14]]


def L127 : List (Finset (Fin cs0.length)) :=
  [sel [1, 4, 5, 9, 12]]


def L128 : List (Finset (Fin cs0.length)) :=
  [sel [1, 5, 7, 9, 12]]


def L129 : List (Finset (Fin cs0.length)) :=
  [sel [1, 5, 9, 10, 12]]


def L130 : List (Finset (Fin cs0.length)) :=
  [sel [1, 5, 9, 12, 13]]


def L131 : List (Finset (Fin cs0.length)) :=
  [sel [1, 6, 7, 8, 13]]


def L132 : List (Finset (Fin cs0.length)) :=
  [sel [1, 6, 9, 10, 14]]


def L133 : List (Finset (Fin cs0.length)) :=
  [sel [1, 6, 12, 13, 14]]


def L134 : List (Finset (Fin cs0.length)) :=
  [sel [1, 7, 9, 11, 14]]


def L135 : List (Finset (Fin cs0.length)) :=
  [sel [1, 7, 9, 12, 13]]


def L136 : List (Finset (Fin cs0.length)) :=
  [sel [1, 8, 10, 11, 13]]


def L137 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 4, 7, 11]]


def L138 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 5, 6, 12]]


def L139 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 5, 8, 9]]


def L140 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 5, 10, 14]]


def L141 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 8, 9, 14]]


def L142 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 9, 10, 14]]


def L143 : List (Finset (Fin cs0.length)) :=
  [sel [2, 3, 10, 11, 14]]


def L144 : List (Finset (Fin cs0.length)) :=
  [sel [2, 4, 5, 6, 9]]


def L145 : List (Finset (Fin cs0.length)) :=
  [sel [2, 4, 5, 7, 14]]


def L146 : List (Finset (Fin cs0.length)) :=
  [sel [2, 4, 5, 8, 12]]


def L147 : List (Finset (Fin cs0.length)) :=
  [sel [2, 6, 7, 8, 11]]


def L148 : List (Finset (Fin cs0.length)) :=
  [sel [2, 6, 8, 9, 12]]


def L149 : List (Finset (Fin cs0.length)) :=
  [sel [2, 6, 9, 10, 12]]


def L150 : List (Finset (Fin cs0.length)) :=
  [sel [2, 6, 11, 12, 14]]


def L151 : List (Finset (Fin cs0.length)) :=
  [sel [2, 7, 9, 11, 12]]


def L152 : List (Finset (Fin cs0.length)) :=
  [sel [2, 7, 9, 13, 14]]


def L153 : List (Finset (Fin cs0.length)) :=
  [sel [2, 7, 10, 11, 13]]


def L154 : List (Finset (Fin cs0.length)) :=
  [sel [2, 8, 9, 11, 14]]


def L155 : List (Finset (Fin cs0.length)) :=
  [sel [2, 8, 9, 12, 13]]


def L156 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 5, 6, 8]]


def L157 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 5, 6, 11]]


def L158 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 5, 7, 10]]


def L159 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 5, 10, 13]]


def L160 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 6, 8, 11]]


def L161 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 7, 10, 13]]


def L162 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 9, 10, 13]]


def L163 : List (Finset (Fin cs0.length)) :=
  [sel [3, 4, 10, 12, 13]]


def L164 : List (Finset (Fin cs0.length)) :=
  [sel [3, 6, 9, 11, 13]]


def L165 : List (Finset (Fin cs0.length)) :=
  [sel [3, 6, 9, 12, 14]]


def L166 : List (Finset (Fin cs0.length)) :=
  [sel [3, 6, 10, 11, 12]]


def L167 : List (Finset (Fin cs0.length)) :=
  [sel [3, 7, 8, 13, 14]]


def L168 : List (Finset (Fin cs0.length)) :=
  [sel [3, 7, 9, 10, 13]]


def L169 : List (Finset (Fin cs0.length)) :=
  [sel [3, 7, 11, 13, 14]]


def L170 : List (Finset (Fin cs0.length)) :=
  [sel [3, 8, 9, 10, 11]]


def L171 : List (Finset (Fin cs0.length)) :=
  [sel [3, 8, 9, 10, 14]]


def L172 : List (Finset (Fin cs0.length)) :=
  [sel [3, 8, 11, 12, 13]]


def L173 : List (Finset (Fin cs0.length)) :=
  [sel [3, 8, 12, 13, 14]]


def L174 : List (Finset (Fin cs0.length)) :=
  [sel [4, 6, 9, 10, 11]]


def R174 : List (Finset (Fin cs0.length)) := L174

def R173 : List (Finset (Fin cs0.length)) := L173 ++ R174

def R172 : List (Finset (Fin cs0.length)) := L172 ++ R173

def R171 : List (Finset (Fin cs0.length)) := L171 ++ R172

def R170 : List (Finset (Fin cs0.length)) := L170 ++ R171

def R169 : List (Finset (Fin cs0.length)) := L169 ++ R170

def R168 : List (Finset (Fin cs0.length)) := L168 ++ R169

def R167 : List (Finset (Fin cs0.length)) := L167 ++ R168

def R166 : List (Finset (Fin cs0.length)) := L166 ++ R167

def R165 : List (Finset (Fin cs0.length)) := L165 ++ R166

def R164 : List (Finset (Fin cs0.length)) := L164 ++ R165

def R163 : List (Finset (Fin cs0.length)) := L163 ++ R164

def R162 : List (Finset (Fin cs0.length)) := L162 ++ R163

def R161 : List (Finset (Fin cs0.length)) := L161 ++ R162

def R160 : List (Finset (Fin cs0.length)) := L160 ++ R161

def R159 : List (Finset (Fin cs0.length)) := L159 ++ R160

def R158 : List (Finset (Fin cs0.length)) := L158 ++ R159

def R157 : List (Finset (Fin cs0.length)) := L157 ++ R158

def R156 : List (Finset (Fin cs0.length)) := L156 ++ R157

def R155 : List (Finset (Fin cs0.length)) := L155 ++ R156

def R154 : List (Finset (Fin cs0.length)) := L154 ++ R155

def R153 : List (Finset (Fin cs0.length)) := L153 ++ R154

def R152 : List (Finset (Fin cs0.length)) := L152 ++ R153

def R151 : List (Finset (Fin cs0.length)) := L151 ++ R152

def R150 : List (Finset (Fin cs0.length)) := L150 ++ R151

def R149 : List (Finset (Fin cs0.length)) := L149 ++ R150

def R148 : List (Finset (Fin cs0.length)) := L148 ++ R149

def R147 : List (Finset (Fin cs0.length)) := L147 ++ R148

def R146 : List (Finset (Fin cs0.length)) := L146 ++ R147

def R145 : List (Finset (Fin cs0.length)) := L145 ++ R146

def R144 : List (Finset (Fin cs0.length)) := L144 ++ R145

def R143 : List (Finset (Fin cs0.length)) := L143 ++ R144

def R142 : List (Finset (Fin cs0.length)) := L142 ++ R143

def R141 : List (Finset (Fin cs0.length)) := L141 ++ R142

def R140 : List (Finset (Fin cs0.length)) := L140 ++ R141

def R139 : List (Finset (Fin cs0.length)) := L139 ++ R140

def R138 : List (Finset (Fin cs0.length)) := L138 ++ R139

def R137 : List (Finset (Fin cs0.length)) := L137 ++ R138

def R136 : List (Finset (Fin cs0.length)) := L136 ++ R137

def R135 : List (Finset (Fin cs0.length)) := L135 ++ R136

def R134 : List (Finset (Fin cs0.length)) := L134 ++ R135

def R133 : List (Finset (Fin cs0.length)) := L133 ++ R134

def R132 : List (Finset (Fin cs0.length)) := L132 ++ R133

def R131 : List (Finset (Fin cs0.length)) := L131 ++ R132

def R130 : List (Finset (Fin cs0.length)) := L130 ++ R131

def R129 : List (Finset (Fin cs0.length)) := L129 ++ R130

def R128 : List (Finset (Fin cs0.length)) := L128 ++ R129

def R127 : List (Finset (Fin cs0.length)) := L127 ++ R128

def R126 : List (Finset (Fin cs0.length)) := L126 ++ R127

def R125 : List (Finset (Fin cs0.length)) := L125 ++ R126

def R124 : List (Finset (Fin cs0.length)) := L124 ++ R125

def R123 : List (Finset (Fin cs0.length)) := L123 ++ R124

def R122 : List (Finset (Fin cs0.length)) := L122 ++ R123

def R121 : List (Finset (Fin cs0.length)) := L121 ++ R122

def R120 : List (Finset (Fin cs0.length)) := L120 ++ R121

def R119 : List (Finset (Fin cs0.length)) := L119 ++ R120

def R118 : List (Finset (Fin cs0.length)) := L118 ++ R119

def R117 : List (Finset (Fin cs0.length)) := L117 ++ R118

def R116 : List (Finset (Fin cs0.length)) := L116 ++ R117

def R115 : List (Finset (Fin cs0.length)) := L115 ++ R116

def R114 : List (Finset (Fin cs0.length)) := L114 ++ R115

def R113 : List (Finset (Fin cs0.length)) := L113 ++ R114

def R112 : List (Finset (Fin cs0.length)) := L112 ++ R113

def R111 : List (Finset (Fin cs0.length)) := L111 ++ R112

def R110 : List (Finset (Fin cs0.length)) := L110 ++ R111

def R109 : List (Finset (Fin cs0.length)) := L109 ++ R110

def R108 : List (Finset (Fin cs0.length)) := L108 ++ R109

def R107 : List (Finset (Fin cs0.length)) := L107 ++ R108

def R106 : List (Finset (Fin cs0.length)) := L106 ++ R107

def R105 : List (Finset (Fin cs0.length)) := L105 ++ R106

def R104 : List (Finset (Fin cs0.length)) := L104 ++ R105

def R103 : List (Finset (Fin cs0.length)) := L103 ++ R104

def R102 : List (Finset (Fin cs0.length)) := L102 ++ R103

def R101 : List (Finset (Fin cs0.length)) := L101 ++ R102

def R100 : List (Finset (Fin cs0.length)) := L100 ++ R101

def R99 : List (Finset (Fin cs0.length)) := L99 ++ R100

def R98 : List (Finset (Fin cs0.length)) := L98 ++ R99

def R97 : List (Finset (Fin cs0.length)) := L97 ++ R98

def R96 : List (Finset (Fin cs0.length)) := L96 ++ R97

def R95 : List (Finset (Fin cs0.length)) := L95 ++ R96

def R94 : List (Finset (Fin cs0.length)) := L94 ++ R95

def R93 : List (Finset (Fin cs0.length)) := L93 ++ R94

def R92 : List (Finset (Fin cs0.length)) := L92 ++ R93

def R91 : List (Finset (Fin cs0.length)) := L91 ++ R92

def R90 : List (Finset (Fin cs0.length)) := L90 ++ R91

def R89 : List (Finset (Fin cs0.length)) := L89 ++ R90

def R88 : List (Finset (Fin cs0.length)) := L88 ++ R89

def R87 : List (Finset (Fin cs0.length)) := L87 ++ R88

def R86 : List (Finset (Fin cs0.length)) := L86 ++ R87

def R85 : List (Finset (Fin cs0.length)) := L85 ++ R86

def R84 : List (Finset (Fin cs0.length)) := L84 ++ R85

def R83 : List (Finset (Fin cs0.length)) := L83 ++ R84

def R82 : List (Finset (Fin cs0.length)) := L82 ++ R83

def R81 : List (Finset (Fin cs0.length)) := L81 ++ R82

def R80 : List (Finset (Fin cs0.length)) := L80 ++ R81

def R79 : List (Finset (Fin cs0.length)) := L79 ++ R80

def R78 : List (Finset (Fin cs0.length)) := L78 ++ R79

def R77 : List (Finset (Fin cs0.length)) := L77 ++ R78

def R76 : List (Finset (Fin cs0.length)) := L76 ++ R77

def R75 : List (Finset (Fin cs0.length)) := L75 ++ R76

def R74 : List (Finset (Fin cs0.length)) := L74 ++ R75

def R73 : List (Finset (Fin cs0.length)) := L73 ++ R74

def R72 : List (Finset (Fin cs0.length)) := L72 ++ R73

def R71 : List (Finset (Fin cs0.length)) := L71 ++ R72

def R70 : List (Finset (Fin cs0.length)) := L70 ++ R71

def R69 : List (Finset (Fin cs0.length)) := L69 ++ R70

def R68 : List (Finset (Fin cs0.length)) := L68 ++ R69

def R67 : List (Finset (Fin cs0.length)) := L67 ++ R68

def R66 : List (Finset (Fin cs0.length)) := L66 ++ R67

def R65 : List (Finset (Fin cs0.length)) := L65 ++ R66

def R64 : List (Finset (Fin cs0.length)) := L64 ++ R65

def R63 : List (Finset (Fin cs0.length)) := L63 ++ R64

def R62 : List (Finset (Fin cs0.length)) := L62 ++ R63

def R61 : List (Finset (Fin cs0.length)) := L61 ++ R62

def R60 : List (Finset (Fin cs0.length)) := L60 ++ R61

def R59 : List (Finset (Fin cs0.length)) := L59 ++ R60

def R58 : List (Finset (Fin cs0.length)) := L58 ++ R59

def R57 : List (Finset (Fin cs0.length)) := L57 ++ R58

def R56 : List (Finset (Fin cs0.length)) := L56 ++ R57

def R55 : List (Finset (Fin cs0.length)) := L55 ++ R56

def R54 : List (Finset (Fin cs0.length)) := L54 ++ R55

def R53 : List (Finset (Fin cs0.length)) := L53 ++ R54

def R52 : List (Finset (Fin cs0.length)) := L52 ++ R53

def R51 : List (Finset (Fin cs0.length)) := L51 ++ R52

def R50 : List (Finset (Fin cs0.length)) := L50 ++ R51

def R49 : List (Finset (Fin cs0.length)) := L49 ++ R50

def R48 : List (Finset (Fin cs0.length)) := L48 ++ R49

def R47 : List (Finset (Fin cs0.length)) := L47 ++ R48

def R46 : List (Finset (Fin cs0.length)) := L46 ++ R47

def R45 : List (Finset (Fin cs0.length)) := L45 ++ R46

def R44 : List (Finset (Fin cs0.length)) := L44 ++ R45

def R43 : List (Finset (Fin cs0.length)) := L43 ++ R44

def R42 : List (Finset (Fin cs0.length)) := L42 ++ R43

def R41 : List (Finset (Fin cs0.length)) := L41 ++ R42

def R40 : List (Finset (Fin cs0.length)) := L40 ++ R41

def R39 : List (Finset (Fin cs0.length)) := L39 ++ R40

def R38 : List (Finset (Fin cs0.length)) := L38 ++ R39

def R37 : List (Finset (Fin cs0.length)) := L37 ++ R38

def R36 : List (Finset (Fin cs0.length)) := L36 ++ R37

def R35 : List (Finset (Fin cs0.length)) := L35 ++ R36

def R34 : List (Finset (Fin cs0.length)) := L34 ++ R35

def R33 : List (Finset (Fin cs0.length)) := L33 ++ R34

def R32 : List (Finset (Fin cs0.length)) := L32 ++ R33

def R31 : List (Finset (Fin cs0.length)) := L31 ++ R32

def R30 : List (Finset (Fin cs0.length)) := L30 ++ R31

def R29 : List (Finset (Fin cs0.length)) := L29 ++ R30

def R28 : List (Finset (Fin cs0.length)) := L28 ++ R29

def R27 : List (Finset (Fin cs0.length)) := L27 ++ R28

def R26 : List (Finset (Fin cs0.length)) := L26 ++ R27

def R25 : List (Finset (Fin cs0.length)) := L25 ++ R26

def R24 : List (Finset (Fin cs0.length)) := L24 ++ R25

def R23 : List (Finset (Fin cs0.length)) := L23 ++ R24

def R22 : List (Finset (Fin cs0.length)) := L22 ++ R23

def R21 : List (Finset (Fin cs0.length)) := L21 ++ R22

def R20 : List (Finset (Fin cs0.length)) := L20 ++ R21

def R19 : List (Finset (Fin cs0.length)) := L19 ++ R20

def R18 : List (Finset (Fin cs0.length)) := L18 ++ R19

def R17 : List (Finset (Fin cs0.length)) := L17 ++ R18

def R16 : List (Finset (Fin cs0.length)) := L16 ++ R17

def R15 : List (Finset (Fin cs0.length)) := L15 ++ R16

def R14 : List (Finset (Fin cs0.length)) := L14 ++ R15

def R13 : List (Finset (Fin cs0.length)) := L13 ++ R14

def R12 : List (Finset (Fin cs0.length)) := L12 ++ R13

def R11 : List (Finset (Fin cs0.length)) := L11 ++ R12

def R10 : List (Finset (Fin cs0.length)) := L10 ++ R11

def R9 : List (Finset (Fin cs0.length)) := L9 ++ R10

def R8 : List (Finset (Fin cs0.length)) := L8 ++ R9

def R7 : List (Finset (Fin cs0.length)) := L7 ++ R8

def R6 : List (Finset (Fin cs0.length)) := L6 ++ R7

def R5 : List (Finset (Fin cs0.length)) := L5 ++ R6

def R4 : List (Finset (Fin cs0.length)) := L4 ++ R5

def R3 : List (Finset (Fin cs0.length)) := L3 ++ R4

def R2 : List (Finset (Fin cs0.length)) := L2 ++ R3

def R1 : List (Finset (Fin cs0.length)) := L1 ++ R2

def R0 : List (Finset (Fin cs0.length)) := L0 ++ R1

def Lall : List (Finset (Fin cs0.length)) := R0

def key (I : Finset (Fin cs0.length)) : ℕ := ∑ i ∈ I, 2 ^ i.val

lemma Lall_nodup : Lall.Nodup := by
  have h : (Lall.map key).Nodup := by decide +kernel
  exact h.of_map key

lemma app_le {A B : List (Finset (Fin cs0.length))} {a b : ℕ}
    (hA : a ≤ (A.map (circuitWeight G0 cs0)).sum) (hB : b ≤ (B.map (circuitWeight G0 cs0)).sum) :
    a + b ≤ ((A ++ B).map (circuitWeight G0 cs0)).sum := by
  rw [List.map_append, List.sum_append]; exact Nat.add_le_add hA hB

set_option maxHeartbeats 4000000 in
theorem hR131 : 44 ≤ (R131.map (circuitWeight G0 cs0)).sum := by
  have l174 : 1 ≤ (L174.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r174 : 1 ≤ (R174.map (circuitWeight G0 cs0)).sum := l174
  have l173 : 1 ≤ (L173.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r173 : 2 ≤ (R173.map (circuitWeight G0 cs0)).sum := app_le l173 r174
  have l172 : 1 ≤ (L172.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r172 : 3 ≤ (R172.map (circuitWeight G0 cs0)).sum := app_le l172 r173
  have l171 : 1 ≤ (L171.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r171 : 4 ≤ (R171.map (circuitWeight G0 cs0)).sum := app_le l171 r172
  have l170 : 1 ≤ (L170.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r170 : 5 ≤ (R170.map (circuitWeight G0 cs0)).sum := app_le l170 r171
  have l169 : 1 ≤ (L169.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r169 : 6 ≤ (R169.map (circuitWeight G0 cs0)).sum := app_le l169 r170
  have l168 : 1 ≤ (L168.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r168 : 7 ≤ (R168.map (circuitWeight G0 cs0)).sum := app_le l168 r169
  have l167 : 1 ≤ (L167.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r167 : 8 ≤ (R167.map (circuitWeight G0 cs0)).sum := app_le l167 r168
  have l166 : 1 ≤ (L166.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r166 : 9 ≤ (R166.map (circuitWeight G0 cs0)).sum := app_le l166 r167
  have l165 : 1 ≤ (L165.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r165 : 10 ≤ (R165.map (circuitWeight G0 cs0)).sum := app_le l165 r166
  have l164 : 1 ≤ (L164.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r164 : 11 ≤ (R164.map (circuitWeight G0 cs0)).sum := app_le l164 r165
  have l163 : 1 ≤ (L163.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r163 : 12 ≤ (R163.map (circuitWeight G0 cs0)).sum := app_le l163 r164
  have l162 : 1 ≤ (L162.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r162 : 13 ≤ (R162.map (circuitWeight G0 cs0)).sum := app_le l162 r163
  have l161 : 1 ≤ (L161.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r161 : 14 ≤ (R161.map (circuitWeight G0 cs0)).sum := app_le l161 r162
  have l160 : 1 ≤ (L160.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r160 : 15 ≤ (R160.map (circuitWeight G0 cs0)).sum := app_le l160 r161
  have l159 : 1 ≤ (L159.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r159 : 16 ≤ (R159.map (circuitWeight G0 cs0)).sum := app_le l159 r160
  have l158 : 1 ≤ (L158.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r158 : 17 ≤ (R158.map (circuitWeight G0 cs0)).sum := app_le l158 r159
  have l157 : 1 ≤ (L157.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r157 : 18 ≤ (R157.map (circuitWeight G0 cs0)).sum := app_le l157 r158
  have l156 : 1 ≤ (L156.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r156 : 19 ≤ (R156.map (circuitWeight G0 cs0)).sum := app_le l156 r157
  have l155 : 1 ≤ (L155.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r155 : 20 ≤ (R155.map (circuitWeight G0 cs0)).sum := app_le l155 r156
  have l154 : 1 ≤ (L154.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r154 : 21 ≤ (R154.map (circuitWeight G0 cs0)).sum := app_le l154 r155
  have l153 : 1 ≤ (L153.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r153 : 22 ≤ (R153.map (circuitWeight G0 cs0)).sum := app_le l153 r154
  have l152 : 1 ≤ (L152.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r152 : 23 ≤ (R152.map (circuitWeight G0 cs0)).sum := app_le l152 r153
  have l151 : 1 ≤ (L151.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r151 : 24 ≤ (R151.map (circuitWeight G0 cs0)).sum := app_le l151 r152
  have l150 : 1 ≤ (L150.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r150 : 25 ≤ (R150.map (circuitWeight G0 cs0)).sum := app_le l150 r151
  have l149 : 1 ≤ (L149.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r149 : 26 ≤ (R149.map (circuitWeight G0 cs0)).sum := app_le l149 r150
  have l148 : 1 ≤ (L148.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r148 : 27 ≤ (R148.map (circuitWeight G0 cs0)).sum := app_le l148 r149
  have l147 : 1 ≤ (L147.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r147 : 28 ≤ (R147.map (circuitWeight G0 cs0)).sum := app_le l147 r148
  have l146 : 1 ≤ (L146.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r146 : 29 ≤ (R146.map (circuitWeight G0 cs0)).sum := app_le l146 r147
  have l145 : 1 ≤ (L145.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r145 : 30 ≤ (R145.map (circuitWeight G0 cs0)).sum := app_le l145 r146
  have l144 : 1 ≤ (L144.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r144 : 31 ≤ (R144.map (circuitWeight G0 cs0)).sum := app_le l144 r145
  have l143 : 1 ≤ (L143.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r143 : 32 ≤ (R143.map (circuitWeight G0 cs0)).sum := app_le l143 r144
  have l142 : 1 ≤ (L142.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r142 : 33 ≤ (R142.map (circuitWeight G0 cs0)).sum := app_le l142 r143
  have l141 : 1 ≤ (L141.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r141 : 34 ≤ (R141.map (circuitWeight G0 cs0)).sum := app_le l141 r142
  have l140 : 1 ≤ (L140.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r140 : 35 ≤ (R140.map (circuitWeight G0 cs0)).sum := app_le l140 r141
  have l139 : 1 ≤ (L139.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r139 : 36 ≤ (R139.map (circuitWeight G0 cs0)).sum := app_le l139 r140
  have l138 : 1 ≤ (L138.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r138 : 37 ≤ (R138.map (circuitWeight G0 cs0)).sum := app_le l138 r139
  have l137 : 1 ≤ (L137.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r137 : 38 ≤ (R137.map (circuitWeight G0 cs0)).sum := app_le l137 r138
  have l136 : 1 ≤ (L136.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r136 : 39 ≤ (R136.map (circuitWeight G0 cs0)).sum := app_le l136 r137
  have l135 : 1 ≤ (L135.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r135 : 40 ≤ (R135.map (circuitWeight G0 cs0)).sum := app_le l135 r136
  have l134 : 1 ≤ (L134.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r134 : 41 ≤ (R134.map (circuitWeight G0 cs0)).sum := app_le l134 r135
  have l133 : 1 ≤ (L133.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r133 : 42 ≤ (R133.map (circuitWeight G0 cs0)).sum := app_le l133 r134
  have l132 : 1 ≤ (L132.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r132 : 43 ≤ (R132.map (circuitWeight G0 cs0)).sum := app_le l132 r133
  have l131 : 1 ≤ (L131.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r131 : 44 ≤ (R131.map (circuitWeight G0 cs0)).sum := app_le l131 r132
  exact r131

set_option maxHeartbeats 4000000 in
theorem hR88 : 87 ≤ (R88.map (circuitWeight G0 cs0)).sum := by
  have l130 : 1 ≤ (L130.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r130 : 45 ≤ (R130.map (circuitWeight G0 cs0)).sum := app_le l130 hR131
  have l129 : 1 ≤ (L129.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r129 : 46 ≤ (R129.map (circuitWeight G0 cs0)).sum := app_le l129 r130
  have l128 : 1 ≤ (L128.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r128 : 47 ≤ (R128.map (circuitWeight G0 cs0)).sum := app_le l128 r129
  have l127 : 1 ≤ (L127.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r127 : 48 ≤ (R127.map (circuitWeight G0 cs0)).sum := app_le l127 r128
  have l126 : 1 ≤ (L126.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r126 : 49 ≤ (R126.map (circuitWeight G0 cs0)).sum := app_le l126 r127
  have l125 : 1 ≤ (L125.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r125 : 50 ≤ (R125.map (circuitWeight G0 cs0)).sum := app_le l125 r126
  have l124 : 1 ≤ (L124.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r124 : 51 ≤ (R124.map (circuitWeight G0 cs0)).sum := app_le l124 r125
  have l123 : 1 ≤ (L123.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r123 : 52 ≤ (R123.map (circuitWeight G0 cs0)).sum := app_le l123 r124
  have l122 : 1 ≤ (L122.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r122 : 53 ≤ (R122.map (circuitWeight G0 cs0)).sum := app_le l122 r123
  have l121 : 1 ≤ (L121.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r121 : 54 ≤ (R121.map (circuitWeight G0 cs0)).sum := app_le l121 r122
  have l120 : 1 ≤ (L120.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r120 : 55 ≤ (R120.map (circuitWeight G0 cs0)).sum := app_le l120 r121
  have l119 : 1 ≤ (L119.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r119 : 56 ≤ (R119.map (circuitWeight G0 cs0)).sum := app_le l119 r120
  have l118 : 1 ≤ (L118.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r118 : 57 ≤ (R118.map (circuitWeight G0 cs0)).sum := app_le l118 r119
  have l117 : 1 ≤ (L117.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r117 : 58 ≤ (R117.map (circuitWeight G0 cs0)).sum := app_le l117 r118
  have l116 : 1 ≤ (L116.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r116 : 59 ≤ (R116.map (circuitWeight G0 cs0)).sum := app_le l116 r117
  have l115 : 1 ≤ (L115.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r115 : 60 ≤ (R115.map (circuitWeight G0 cs0)).sum := app_le l115 r116
  have l114 : 1 ≤ (L114.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r114 : 61 ≤ (R114.map (circuitWeight G0 cs0)).sum := app_le l114 r115
  have l113 : 1 ≤ (L113.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r113 : 62 ≤ (R113.map (circuitWeight G0 cs0)).sum := app_le l113 r114
  have l112 : 1 ≤ (L112.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r112 : 63 ≤ (R112.map (circuitWeight G0 cs0)).sum := app_le l112 r113
  have l111 : 1 ≤ (L111.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r111 : 64 ≤ (R111.map (circuitWeight G0 cs0)).sum := app_le l111 r112
  have l110 : 1 ≤ (L110.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r110 : 65 ≤ (R110.map (circuitWeight G0 cs0)).sum := app_le l110 r111
  have l109 : 1 ≤ (L109.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r109 : 66 ≤ (R109.map (circuitWeight G0 cs0)).sum := app_le l109 r110
  have l108 : 1 ≤ (L108.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r108 : 67 ≤ (R108.map (circuitWeight G0 cs0)).sum := app_le l108 r109
  have l107 : 1 ≤ (L107.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r107 : 68 ≤ (R107.map (circuitWeight G0 cs0)).sum := app_le l107 r108
  have l106 : 1 ≤ (L106.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r106 : 69 ≤ (R106.map (circuitWeight G0 cs0)).sum := app_le l106 r107
  have l105 : 1 ≤ (L105.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r105 : 70 ≤ (R105.map (circuitWeight G0 cs0)).sum := app_le l105 r106
  have l104 : 1 ≤ (L104.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r104 : 71 ≤ (R104.map (circuitWeight G0 cs0)).sum := app_le l104 r105
  have l103 : 1 ≤ (L103.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r103 : 72 ≤ (R103.map (circuitWeight G0 cs0)).sum := app_le l103 r104
  have l102 : 1 ≤ (L102.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r102 : 73 ≤ (R102.map (circuitWeight G0 cs0)).sum := app_le l102 r103
  have l101 : 1 ≤ (L101.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r101 : 74 ≤ (R101.map (circuitWeight G0 cs0)).sum := app_le l101 r102
  have l100 : 1 ≤ (L100.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r100 : 75 ≤ (R100.map (circuitWeight G0 cs0)).sum := app_le l100 r101
  have l99 : 1 ≤ (L99.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r99 : 76 ≤ (R99.map (circuitWeight G0 cs0)).sum := app_le l99 r100
  have l98 : 1 ≤ (L98.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r98 : 77 ≤ (R98.map (circuitWeight G0 cs0)).sum := app_le l98 r99
  have l97 : 1 ≤ (L97.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r97 : 78 ≤ (R97.map (circuitWeight G0 cs0)).sum := app_le l97 r98
  have l96 : 1 ≤ (L96.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r96 : 79 ≤ (R96.map (circuitWeight G0 cs0)).sum := app_le l96 r97
  have l95 : 1 ≤ (L95.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r95 : 80 ≤ (R95.map (circuitWeight G0 cs0)).sum := app_le l95 r96
  have l94 : 1 ≤ (L94.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r94 : 81 ≤ (R94.map (circuitWeight G0 cs0)).sum := app_le l94 r95
  have l93 : 1 ≤ (L93.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r93 : 82 ≤ (R93.map (circuitWeight G0 cs0)).sum := app_le l93 r94
  have l92 : 1 ≤ (L92.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r92 : 83 ≤ (R92.map (circuitWeight G0 cs0)).sum := app_le l92 r93
  have l91 : 1 ≤ (L91.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r91 : 84 ≤ (R91.map (circuitWeight G0 cs0)).sum := app_le l91 r92
  have l90 : 1 ≤ (L90.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r90 : 85 ≤ (R90.map (circuitWeight G0 cs0)).sum := app_le l90 r91
  have l89 : 1 ≤ (L89.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r89 : 86 ≤ (R89.map (circuitWeight G0 cs0)).sum := app_le l89 r90
  have l88 : 1 ≤ (L88.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r88 : 87 ≤ (R88.map (circuitWeight G0 cs0)).sum := app_le l88 r89
  exact r88

set_option maxHeartbeats 4000000 in
theorem hR44 : 131 ≤ (R44.map (circuitWeight G0 cs0)).sum := by
  have l87 : 1 ≤ (L87.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r87 : 88 ≤ (R87.map (circuitWeight G0 cs0)).sum := app_le l87 hR88
  have l86 : 1 ≤ (L86.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r86 : 89 ≤ (R86.map (circuitWeight G0 cs0)).sum := app_le l86 r87
  have l85 : 1 ≤ (L85.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r85 : 90 ≤ (R85.map (circuitWeight G0 cs0)).sum := app_le l85 r86
  have l84 : 1 ≤ (L84.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r84 : 91 ≤ (R84.map (circuitWeight G0 cs0)).sum := app_le l84 r85
  have l83 : 1 ≤ (L83.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r83 : 92 ≤ (R83.map (circuitWeight G0 cs0)).sum := app_le l83 r84
  have l82 : 1 ≤ (L82.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r82 : 93 ≤ (R82.map (circuitWeight G0 cs0)).sum := app_le l82 r83
  have l81 : 1 ≤ (L81.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r81 : 94 ≤ (R81.map (circuitWeight G0 cs0)).sum := app_le l81 r82
  have l80 : 1 ≤ (L80.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r80 : 95 ≤ (R80.map (circuitWeight G0 cs0)).sum := app_le l80 r81
  have l79 : 1 ≤ (L79.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r79 : 96 ≤ (R79.map (circuitWeight G0 cs0)).sum := app_le l79 r80
  have l78 : 1 ≤ (L78.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r78 : 97 ≤ (R78.map (circuitWeight G0 cs0)).sum := app_le l78 r79
  have l77 : 1 ≤ (L77.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r77 : 98 ≤ (R77.map (circuitWeight G0 cs0)).sum := app_le l77 r78
  have l76 : 1 ≤ (L76.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r76 : 99 ≤ (R76.map (circuitWeight G0 cs0)).sum := app_le l76 r77
  have l75 : 1 ≤ (L75.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r75 : 100 ≤ (R75.map (circuitWeight G0 cs0)).sum := app_le l75 r76
  have l74 : 1 ≤ (L74.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r74 : 101 ≤ (R74.map (circuitWeight G0 cs0)).sum := app_le l74 r75
  have l73 : 1 ≤ (L73.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r73 : 102 ≤ (R73.map (circuitWeight G0 cs0)).sum := app_le l73 r74
  have l72 : 1 ≤ (L72.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r72 : 103 ≤ (R72.map (circuitWeight G0 cs0)).sum := app_le l72 r73
  have l71 : 1 ≤ (L71.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r71 : 104 ≤ (R71.map (circuitWeight G0 cs0)).sum := app_le l71 r72
  have l70 : 1 ≤ (L70.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r70 : 105 ≤ (R70.map (circuitWeight G0 cs0)).sum := app_le l70 r71
  have l69 : 1 ≤ (L69.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r69 : 106 ≤ (R69.map (circuitWeight G0 cs0)).sum := app_le l69 r70
  have l68 : 1 ≤ (L68.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r68 : 107 ≤ (R68.map (circuitWeight G0 cs0)).sum := app_le l68 r69
  have l67 : 1 ≤ (L67.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r67 : 108 ≤ (R67.map (circuitWeight G0 cs0)).sum := app_le l67 r68
  have l66 : 1 ≤ (L66.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r66 : 109 ≤ (R66.map (circuitWeight G0 cs0)).sum := app_le l66 r67
  have l65 : 1 ≤ (L65.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r65 : 110 ≤ (R65.map (circuitWeight G0 cs0)).sum := app_le l65 r66
  have l64 : 1 ≤ (L64.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r64 : 111 ≤ (R64.map (circuitWeight G0 cs0)).sum := app_le l64 r65
  have l63 : 1 ≤ (L63.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r63 : 112 ≤ (R63.map (circuitWeight G0 cs0)).sum := app_le l63 r64
  have l62 : 1 ≤ (L62.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r62 : 113 ≤ (R62.map (circuitWeight G0 cs0)).sum := app_le l62 r63
  have l61 : 1 ≤ (L61.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r61 : 114 ≤ (R61.map (circuitWeight G0 cs0)).sum := app_le l61 r62
  have l60 : 1 ≤ (L60.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r60 : 115 ≤ (R60.map (circuitWeight G0 cs0)).sum := app_le l60 r61
  have l59 : 1 ≤ (L59.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r59 : 116 ≤ (R59.map (circuitWeight G0 cs0)).sum := app_le l59 r60
  have l58 : 1 ≤ (L58.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r58 : 117 ≤ (R58.map (circuitWeight G0 cs0)).sum := app_le l58 r59
  have l57 : 1 ≤ (L57.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r57 : 118 ≤ (R57.map (circuitWeight G0 cs0)).sum := app_le l57 r58
  have l56 : 1 ≤ (L56.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r56 : 119 ≤ (R56.map (circuitWeight G0 cs0)).sum := app_le l56 r57
  have l55 : 1 ≤ (L55.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r55 : 120 ≤ (R55.map (circuitWeight G0 cs0)).sum := app_le l55 r56
  have l54 : 1 ≤ (L54.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r54 : 121 ≤ (R54.map (circuitWeight G0 cs0)).sum := app_le l54 r55
  have l53 : 1 ≤ (L53.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r53 : 122 ≤ (R53.map (circuitWeight G0 cs0)).sum := app_le l53 r54
  have l52 : 1 ≤ (L52.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r52 : 123 ≤ (R52.map (circuitWeight G0 cs0)).sum := app_le l52 r53
  have l51 : 1 ≤ (L51.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r51 : 124 ≤ (R51.map (circuitWeight G0 cs0)).sum := app_le l51 r52
  have l50 : 1 ≤ (L50.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r50 : 125 ≤ (R50.map (circuitWeight G0 cs0)).sum := app_le l50 r51
  have l49 : 1 ≤ (L49.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r49 : 126 ≤ (R49.map (circuitWeight G0 cs0)).sum := app_le l49 r50
  have l48 : 1 ≤ (L48.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r48 : 127 ≤ (R48.map (circuitWeight G0 cs0)).sum := app_le l48 r49
  have l47 : 1 ≤ (L47.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r47 : 128 ≤ (R47.map (circuitWeight G0 cs0)).sum := app_le l47 r48
  have l46 : 1 ≤ (L46.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r46 : 129 ≤ (R46.map (circuitWeight G0 cs0)).sum := app_le l46 r47
  have l45 : 1 ≤ (L45.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r45 : 130 ≤ (R45.map (circuitWeight G0 cs0)).sum := app_le l45 r46
  have l44 : 1 ≤ (L44.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r44 : 131 ≤ (R44.map (circuitWeight G0 cs0)).sum := app_le l44 r45
  exact r44

set_option maxHeartbeats 4000000 in
theorem hR0 : 175 ≤ (R0.map (circuitWeight G0 cs0)).sum := by
  have l43 : 1 ≤ (L43.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r43 : 132 ≤ (R43.map (circuitWeight G0 cs0)).sum := app_le l43 hR44
  have l42 : 1 ≤ (L42.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r42 : 133 ≤ (R42.map (circuitWeight G0 cs0)).sum := app_le l42 r43
  have l41 : 1 ≤ (L41.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r41 : 134 ≤ (R41.map (circuitWeight G0 cs0)).sum := app_le l41 r42
  have l40 : 1 ≤ (L40.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r40 : 135 ≤ (R40.map (circuitWeight G0 cs0)).sum := app_le l40 r41
  have l39 : 1 ≤ (L39.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r39 : 136 ≤ (R39.map (circuitWeight G0 cs0)).sum := app_le l39 r40
  have l38 : 1 ≤ (L38.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r38 : 137 ≤ (R38.map (circuitWeight G0 cs0)).sum := app_le l38 r39
  have l37 : 1 ≤ (L37.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r37 : 138 ≤ (R37.map (circuitWeight G0 cs0)).sum := app_le l37 r38
  have l36 : 1 ≤ (L36.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r36 : 139 ≤ (R36.map (circuitWeight G0 cs0)).sum := app_le l36 r37
  have l35 : 1 ≤ (L35.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r35 : 140 ≤ (R35.map (circuitWeight G0 cs0)).sum := app_le l35 r36
  have l34 : 1 ≤ (L34.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r34 : 141 ≤ (R34.map (circuitWeight G0 cs0)).sum := app_le l34 r35
  have l33 : 1 ≤ (L33.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r33 : 142 ≤ (R33.map (circuitWeight G0 cs0)).sum := app_le l33 r34
  have l32 : 1 ≤ (L32.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r32 : 143 ≤ (R32.map (circuitWeight G0 cs0)).sum := app_le l32 r33
  have l31 : 1 ≤ (L31.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r31 : 144 ≤ (R31.map (circuitWeight G0 cs0)).sum := app_le l31 r32
  have l30 : 1 ≤ (L30.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r30 : 145 ≤ (R30.map (circuitWeight G0 cs0)).sum := app_le l30 r31
  have l29 : 1 ≤ (L29.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r29 : 146 ≤ (R29.map (circuitWeight G0 cs0)).sum := app_le l29 r30
  have l28 : 1 ≤ (L28.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r28 : 147 ≤ (R28.map (circuitWeight G0 cs0)).sum := app_le l28 r29
  have l27 : 1 ≤ (L27.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r27 : 148 ≤ (R27.map (circuitWeight G0 cs0)).sum := app_le l27 r28
  have l26 : 1 ≤ (L26.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r26 : 149 ≤ (R26.map (circuitWeight G0 cs0)).sum := app_le l26 r27
  have l25 : 1 ≤ (L25.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r25 : 150 ≤ (R25.map (circuitWeight G0 cs0)).sum := app_le l25 r26
  have l24 : 1 ≤ (L24.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r24 : 151 ≤ (R24.map (circuitWeight G0 cs0)).sum := app_le l24 r25
  have l23 : 1 ≤ (L23.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r23 : 152 ≤ (R23.map (circuitWeight G0 cs0)).sum := app_le l23 r24
  have l22 : 1 ≤ (L22.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r22 : 153 ≤ (R22.map (circuitWeight G0 cs0)).sum := app_le l22 r23
  have l21 : 1 ≤ (L21.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r21 : 154 ≤ (R21.map (circuitWeight G0 cs0)).sum := app_le l21 r22
  have l20 : 1 ≤ (L20.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r20 : 155 ≤ (R20.map (circuitWeight G0 cs0)).sum := app_le l20 r21
  have l19 : 1 ≤ (L19.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r19 : 156 ≤ (R19.map (circuitWeight G0 cs0)).sum := app_le l19 r20
  have l18 : 1 ≤ (L18.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r18 : 157 ≤ (R18.map (circuitWeight G0 cs0)).sum := app_le l18 r19
  have l17 : 1 ≤ (L17.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r17 : 158 ≤ (R17.map (circuitWeight G0 cs0)).sum := app_le l17 r18
  have l16 : 1 ≤ (L16.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r16 : 159 ≤ (R16.map (circuitWeight G0 cs0)).sum := app_le l16 r17
  have l15 : 1 ≤ (L15.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r15 : 160 ≤ (R15.map (circuitWeight G0 cs0)).sum := app_le l15 r16
  have l14 : 1 ≤ (L14.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r14 : 161 ≤ (R14.map (circuitWeight G0 cs0)).sum := app_le l14 r15
  have l13 : 1 ≤ (L13.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r13 : 162 ≤ (R13.map (circuitWeight G0 cs0)).sum := app_le l13 r14
  have l12 : 1 ≤ (L12.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r12 : 163 ≤ (R12.map (circuitWeight G0 cs0)).sum := app_le l12 r13
  have l11 : 1 ≤ (L11.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r11 : 164 ≤ (R11.map (circuitWeight G0 cs0)).sum := app_le l11 r12
  have l10 : 1 ≤ (L10.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r10 : 165 ≤ (R10.map (circuitWeight G0 cs0)).sum := app_le l10 r11
  have l9 : 1 ≤ (L9.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r9 : 166 ≤ (R9.map (circuitWeight G0 cs0)).sum := app_le l9 r10
  have l8 : 1 ≤ (L8.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r8 : 167 ≤ (R8.map (circuitWeight G0 cs0)).sum := app_le l8 r9
  have l7 : 1 ≤ (L7.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r7 : 168 ≤ (R7.map (circuitWeight G0 cs0)).sum := app_le l7 r8
  have l6 : 1 ≤ (L6.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r6 : 169 ≤ (R6.map (circuitWeight G0 cs0)).sum := app_le l6 r7
  have l5 : 1 ≤ (L5.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r5 : 170 ≤ (R5.map (circuitWeight G0 cs0)).sum := app_le l5 r6
  have l4 : 1 ≤ (L4.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r4 : 171 ≤ (R4.map (circuitWeight G0 cs0)).sum := app_le l4 r5
  have l3 : 1 ≤ (L3.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r3 : 172 ≤ (R3.map (circuitWeight G0 cs0)).sum := app_le l3 r4
  have l2 : 1 ≤ (L2.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r2 : 173 ≤ (R2.map (circuitWeight G0 cs0)).sum := app_le l2 r3
  have l1 : 1 ≤ (L1.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r1 : 174 ≤ (R1.map (circuitWeight G0 cs0)).sum := app_le l1 r2
  have l0 : 1 ≤ (L0.map (circuitWeight G0 cs0)).sum := by decide +kernel
  have r0 : 175 ≤ (R0.map (circuitWeight G0 cs0)).sum := app_le l0 r1
  exact r0

lemma Lall_sum : 175 ≤ (Lall.map (circuitWeight G0 cs0)).sum := hR0

lemma defect_ge (G : Finset ℕ) (k : List ℕ) (c : ℕ) (cs : List (ℕ × List ℤ))
    (h : columns k c = cs) (L : List (Finset (Fin cs.length))) (hL : L.Nodup) :
    (L.map (circuitWeight G cs)).sum ≤ defect G k c := by
  subst h
  unfold defect
  rw [← List.sum_toFinset _ hL]
  exact Finset.sum_le_sum_of_subset (fun I _ => Finset.mem_powerset.2 (Finset.subset_univ I))

lemma defect_big : 175 ≤ defect G0 kL 42 :=
  le_trans Lall_sum (defect_ge G0 kL 42 cs0 cols_eq Lall Lall_nodup)

lemma G0_card : G0.card = 21 := by decide

lemma T1_eq : ((kL.zipIdx 1).map fun (a, i) => (a : ℤ) - i).sum = 159 := by decide

lemma T2_le : ∑ s ∈ range (2 * G0.card + 1), ((irreducibleParts kL s).length - 1) * rho G0 s ≤ 15 := by
  decide +kernel

lemma T2_gen (p : ℕ → Prop) [DecidablePred p] :
    ∑ x ∈ (range (2 * G0.card + 1)).filter p,
      ((((irreducibleParts kL x).length - 1) * rho G0 x : ℕ) : ℤ) ≤ 15 := by
  rw [← Nat.cast_sum]
  exact_mod_cast le_trans (Finset.sum_le_sum_of_subset (filter_subset _ _)) T2_le

lemma predicted_neg : predicted S0 kL 42 < 0 := by
  unfold predicted
  rw [gaps_eq]
  simp only []
  rw [T1_eq]
  have h2 := @T2_gen (· ∈ S0) (fun x => Classical.propDecidable _)
  have h4 := defect_big
  omega

end Disproof

open Disproof

theorem main : ¬ (∀ (n d c : ℕ) (S : AddSubmonoid ℕ) (k : List ℕ),
    k.length = n → k.Pairwise (· < ·) → (∀ a ∈ k, 0 < a) →
    (∀ x, c ≤ x → x ∈ S) → (∀ c' < c, ∃ x, c' ≤ x ∧ x ∉ S) →
    max n (2 * (gapsBelow S c).card - 2) ≤ d →
    (Stratum n d S k).Nonempty →
    (codimension (Stratum n d S k) : ℤ) = predicted S k c) := by
  intro h
  have hc := h 9 43 42 S0 kL (by decide) (by decide) (by decide)
    (fun x hx => (mem_S0 x).2 (by omega))
    (fun c' hc' => ⟨41, by omega, by rw [mem_S0]; omega⟩)
    (by rw [gaps_eq, G0_card]; decide) stratum_nonempty
  have hp := predicted_neg
  omega

end Sublemma.Arxiv200609580
