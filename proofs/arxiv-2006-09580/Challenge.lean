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

theorem main : ¬ (∀ (n d c : ℕ) (S : AddSubmonoid ℕ) (k : List ℕ),
    k.length = n → k.Pairwise (· < ·) → (∀ a ∈ k, 0 < a) →
    (∀ x, c ≤ x → x ∈ S) → (∀ c' < c, ∃ x, c' ≤ x ∧ x ∉ S) →
    max n (2 * (gapsBelow S c).card - 2) ≤ d →
    (Stratum n d S k).Nonempty →
    (codimension (Stratum n d S k) : ℤ) = predicted S k c) := by sorry

end Sublemma.Arxiv200609580
