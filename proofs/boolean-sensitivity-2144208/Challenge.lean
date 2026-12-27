module

public import Mathlib

/-!
# Boolean-function block sensitivity vs. sensitivity separation (exponent > 2.144208)

Establishes an asymptotic separation between block sensitivity `bs(f)` and sensitivity `s(f)`
for total Boolean functions `f : (Fin n → Bool) → Bool` achieving exponent `2.144208`:
for every `ε > 0` and every `S ≥ 2`, there exist `n : ℕ` and `f : (Fin n → Bool) → Bool`
with `S ≤ sensitivity f` and `(sensitivity f : ℝ) ^ (2.144208 - ε) ≤ (blockSensitivity f : ℝ)`.
-/

@[expose] public section

namespace BooleanSensitivity2144208

noncomputable section
open scoped Classical

def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def AchievesExponent (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ S : ℕ, 2 ≤ S →
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      S ≤ sensitivity f ∧
      (sensitivity f : ℝ) ^ (a - ε) ≤ (blockSensitivity f : ℝ)

theorem main : AchievesExponent (2.144208 : ℝ) := by sorry

end
end BooleanSensitivity2144208
