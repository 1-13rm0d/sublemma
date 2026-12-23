module

public import Mathlib

/-!
# Maximum order of a finite noncyclic abelian group with an `s`-spanning 2-element set

Source: https://arxiv.org/abs/2406.04045 (Conjecture 1.6)

For every integer `s ≥ 3`, the maximum order of a finite noncyclic abelian group with an
`s`-spanning 2-element set is `2 s^2` if `2 s + 1` is prime, and
`2 s^2 + 2 s - (p^2 - 1) / 2` otherwise, where `p` is the smallest prime divisor of
`2 s + 1`.
-/

@[expose] public section

namespace Sublemma.Arxiv240604045

/-- Conjecture 1.6 of arXiv:2406.04045: exact maximum order of a finite noncyclic abelian
group admitting a 2-element `s`-spanning set (`s ≥ 3`). -/
theorem main (s : ℕ) (hs : 3 ≤ s) :
    let M : ℕ :=
      if Nat.Prime (2 * s + 1) then 2 * s ^ 2
      else 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2
    (∀ (G : Type) [AddCommGroup G] [Fintype G],
      ¬ IsAddCyclic G →
      (∃ x y : G, ∀ g : G, ∃ a b : ℤ, a.natAbs + b.natAbs ≤ s ∧ a • x + b • y = g) →
      Fintype.card G ≤ M) ∧
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      ¬ IsAddCyclic G ∧
      Fintype.card G = M ∧
      ∃ x y : G, ∀ g : G, ∃ a b : ℤ, a.natAbs + b.natAbs ≤ s ∧ a • x + b • y = g) := by sorry

end Sublemma.Arxiv240604045
