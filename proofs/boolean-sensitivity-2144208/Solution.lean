module

public import Mathlib
import Sensitivity2144208.ReachPart2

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

private lemma sensitivity_eq_oai {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    sensitivity f = OAI.Paper320.sensitivity f := rfl

private lemma blockSensitivity_eq_oai {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    blockSensitivity f = OAI.Paper320.blockSensitivity f := rfl

theorem main : AchievesExponent (2.144208 : ℝ) := by
  intro ε hε S hS
  obtain ⟨n, f, hsens, hpow⟩ := SensitivityCampaign.reach_2144208_v2 ε hε S hS
  exact ⟨n, f, by simpa [sensitivity_eq_oai] using hsens,
    by simpa [sensitivity_eq_oai, blockSensitivity_eq_oai] using hpow⟩

end
end BooleanSensitivity2144208
