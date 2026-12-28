module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Sublemma.NumberTheory.TrialDivision

/-- Decidable trial division primality check up to divisor bound `B` (valid for `n < B * B`). -/
def isPrimeTD (B n : Nat) : Bool :=
  2 ≤ n && (List.range B).all (fun d => d < 2 || d * d > n || n % d != 0)

/-- Soundness of trial division: if `n < B * B` and `isPrimeTD B n = true`, then `Nat.Prime n`. -/
lemma prime_of_isPrimeTD {B n : Nat} (hlt : n < B * B) (h : isPrimeTD B n = true) :
    Nat.Prime n := by
  unfold isPrimeTD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  rw [Nat.prime_def_lt]
  refine ⟨h2, ?_⟩
  by_contra hnot
  push Not at hnot
  have hdvd : ∃ m, 2 ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
    have hex := Nat.exists_dvd_of_not_prime2 h2 (by
      intro hp; exact absurd (Nat.prime_def_lt.mp hp).2 (by push Not; exact hnot))
    rcases hex with ⟨m, hm_dvd, hm2, hm_lt⟩
    by_cases hsq : m * m ≤ n
    · exact ⟨m, hm2, hsq, hm_dvd⟩
    · rcases hm_dvd with ⟨q, hq⟩
      refine ⟨q, by nlinarith, by nlinarith, ⟨m, by linarith⟩⟩
  rcases hdvd with ⟨d, hd2, hdsq, hddvd⟩
  have hd_lt : d < B := by nlinarith
  rcases hall d hd_lt with (hsmall | hgt) | hmod
  · omega
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hddvd)

/-- Completeness of trial division: every prime passes `isPrimeTD B`. -/
lemma isPrimeTD_of_prime {B n : Nat} (hp : Nat.Prime n) : isPrimeTD B n = true := by
  unfold isPrimeTD
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl (Or.inl h2)
  · by_cases hsq : d * d > n
    · exact Or.inl (Or.inr hsq)
    · right
      intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | heq
      · omega
      · nlinarith

end Sublemma.NumberTheory.TrialDivision
