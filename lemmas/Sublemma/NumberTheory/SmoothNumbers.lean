module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Sublemma.NumberTheory

/-- Every prime factor of `m` is at most `y`. This holds vacuously for `0` and `1`. -/
def IsSmooth (y : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, (p : ℝ) ≤ y

/-- Increasing the cutoff preserves smoothness. -/
lemma isSmooth_mono {y z : ℝ} (hyz : y ≤ z) {m : ℕ} (h : IsSmooth y m) : IsSmooth z m :=
  fun p hp => (h p hp).trans hyz

/-- A non-smooth number bounded by `N` has a prime divisor in `(y, N]`. -/
lemma exists_bigPrime_dvd {y : ℝ} {m N : ℕ} (hm : m ≤ N) (h : ¬ IsSmooth y m) :
    ∃ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, p ∣ m := by
  simp only [IsSmooth, not_forall, not_le] at h
  obtain ⟨p, hp, hyp⟩ := h
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hmem := Finset.mem_Ioc.mpr
    ⟨(Nat.floor_lt' hprime.ne_zero).mpr hyp, (Nat.le_of_mem_primeFactors hp).trans hm⟩
  exact ⟨p, Finset.mem_filter.mpr ⟨hmem, hprime⟩, Nat.dvd_of_mem_primeFactors hp⟩

open scoped Classical in
/-- Count indices with non-smooth values by summing over large prime divisors.
Distinct indices may have the same value. -/
lemma card_bad_le {α : Type*} (s : Finset α) (f : α → ℕ) (y : ℝ) {N : ℕ}
    (hf : ∀ x ∈ s, f x ≤ N) :
    (s.filter fun x => ¬ IsSmooth y (f x)).card ≤
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, (s.filter fun x => p ∣ f x).card := by
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro x hx
  obtain ⟨hxs, hbad⟩ := Finset.mem_filter.mp hx
  obtain ⟨p, hp, hdvd⟩ := exists_bigPrime_dvd (hf x hxs) hbad
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hxs, hdvd⟩⟩

end Sublemma.NumberTheory
