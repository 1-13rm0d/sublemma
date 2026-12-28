module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Sublemma.NumberTheory.ChebyshevTheta

/-- Rewrite `Chebyshev.theta (n : ℝ)` as a sum over primes in `Finset.Icc 0 n`. -/
lemma theta_nat_eq_sum (n : Nat) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ (Finset.Icc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast,
    Nat.zero_le, true_and]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨hp.pos, hle⟩, hp⟩⟩

/-- Split `Chebyshev.theta (b : ℝ)` at `a ≤ b` into `Chebyshev.theta (a : ℝ)` plus the interval sum over `(a, b]`. -/
lemma theta_split {a b : Nat} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) = Chebyshev.theta (a : ℝ) +
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [theta_nat_eq_sum, theta_nat_eq_sum, ← Finset.sum_union]
  · congr 1; ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h0, hle⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h0, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨⟨h0, hpa⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h0, le_trans hpa hab⟩, hp⟩
      · exact ⟨⟨by omega, by omega⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at h1 h2
    omega

/-- Integer tangent-line upper bound for `S * Real.log m` anchored at `lo0` with `S * log lo0 ≤ c0`. -/
def logTanNat (lo0 m S c0 : Nat) : Nat :=
  c0 + (S * (m - lo0) + lo0 - 1) / lo0

/-- Soundness of the integer tangent-line upper bound `S * Real.log m ≤ logTanNat lo0 m S c0`. -/
lemma log_nat_le_logTanNat {lo0 m S c0 : Nat} (hlo0 : 0 < lo0) (hm : lo0 ≤ m)
    (hc0 : (S : ℝ) * Real.log (lo0 : ℝ) ≤ (c0 : ℝ)) :
    (S : ℝ) * Real.log (m : ℝ) ≤ (logTanNat lo0 m S c0 : ℝ) := by
  unfold logTanNat
  have hlo0_r : (0 : ℝ) < (lo0 : ℝ) := by exact_mod_cast hlo0
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hlo0 hm)
  have hratio_pos : (0 : ℝ) < (m : ℝ) / (lo0 : ℝ) := div_pos hm_r hlo0_r
  have hlog : Real.log (m : ℝ) - Real.log (lo0 : ℝ) ≤ (m : ℝ) / (lo0 : ℝ) - 1 := by
    rw [← Real.log_div hm_r.ne' hlo0_r.ne']
    exact Real.log_le_sub_one_of_pos hratio_pos
  have hsub : (m : ℝ) / (lo0 : ℝ) - 1 = ((m - lo0 : Nat) : ℝ) / (lo0 : ℝ) := by
    rw [Nat.cast_sub hm]; field_simp
  rw [hsub] at hlog
  have hnat : S * (m - lo0) ≤ ((S * (m - lo0) + lo0 - 1) / lo0) * lo0 := by
    have hdiv := Nat.div_add_mod (S * (m - lo0) + lo0 - 1) lo0
    have hmod := Nat.mod_lt (S * (m - lo0) + lo0 - 1) hlo0
    rw [Nat.mul_comm] at hdiv; omega
  have hmul : (S : ℝ) * ((m - lo0 : Nat) : ℝ) ≤
      (((S * (m - lo0) + lo0 - 1) / lo0 : Nat) : ℝ) * (lo0 : ℝ) := by
    exact_mod_cast hnat
  have hdiv_r : (S : ℝ) * (((m - lo0 : Nat) : ℝ) / (lo0 : ℝ)) ≤
      (((S * (m - lo0) + lo0 - 1) / lo0 : Nat) : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hlo0_r]; exact hmul
  push_cast
  have hstep := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (S : ℝ))
  linarith

/-- Prime-sum upper bound over `[lo, lo + w)` via `logTanNat`. -/
lemma sum_log_primes_Ico_tan {lo0 c0 lo w S : Nat} (hlo0 : 0 < lo0) (hlo : lo0 ≤ lo) (hw : 0 < w)
    (hc0 : (S : ℝ) * Real.log (lo0 : ℝ) ≤ (c0 : ℝ)) :
    (S : ℝ) * (∑ p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (((Finset.Ico lo (lo + w)).filter Nat.Prime).card * logTanNat lo0 (lo + w - 1) S c0 : Nat) := by
  have hm : lo0 ≤ lo + w - 1 := by omega
  have hlog_ub := log_nat_le_logTanNat hlo0 hm hc0
  rw [Finset.mul_sum]
  calc
    ∑ p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, (S : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, (logTanNat lo0 (lo + w - 1) S c0 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ico] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
          have hp_le : (p : ℝ) ≤ ((lo + w - 1 : Nat) : ℝ) := by
            exact_mod_cast (by omega : p ≤ lo + w - 1)
          exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hp_le) (by positivity)).trans hlog_ub
    _ = (((Finset.Ico lo (lo + w)).filter Nat.Prime).card : ℝ) *
          (logTanNat lo0 (lo + w - 1) S c0 : ℝ) := by simp
    _ = ((((Finset.Ico lo (lo + w)).filter Nat.Prime).card *
          logTanNat lo0 (lo + w - 1) S c0 : Nat) : ℝ) := by push_cast; rfl

end Sublemma.NumberTheory.ChebyshevTheta
