module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section

namespace Sublemma.NumberTheory

/-- A prime power dividing a product of coprime naturals divides one of the factors. -/
theorem prime_pow_dvd_mul_of_coprime {p e a b : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime a b) (h : p ^ e ∣ a * b) :
    p ^ e ∣ a ∨ p ^ e ∣ b := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact Or.inl (one_dvd a)
  exact (hcop.isPrimePow_dvd_mul ((isPrimePow_nat_iff _).mpr ⟨p, e, hp, he, rfl⟩)).mp h

/-- A prime power dividing the product of consecutive naturals divides one of them. -/
lemma pow_dvd_split {p e n : ℕ} (hp : p.Prime) (h : p ^ e ∣ n * (n + 1)) :
    p ^ e ∣ n ∨ p ^ e ∣ n + 1 :=
  prime_pow_dvd_mul_of_coprime hp (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)) h

/-- Any natural divisible by two distinct primes is not a prime power. -/
theorem not_isPrimePow_of_two_prime_dvd {m a b : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (ham : a ∣ m) (hbm : b ∣ m) :
    ¬ IsPrimePow m := by
  rintro ⟨q, e, hq, _, rfl⟩
  have hqp : q.Prime := hq.nat_prime
  exact hab (((Nat.prime_dvd_prime_iff_eq ha hqp).mp (ha.dvd_of_dvd_pow ham)).trans
    ((Nat.prime_dvd_prime_iff_eq hb hqp).mp (hb.dvd_of_dvd_pow hbm)).symm)

/-- Any natural distinct from a prime `p` that is divisible by `p` but not by `p²` is not a
prime power (no factorization of `m / p` required). -/
theorem not_isPrimePow_of_prime_dvd_not_sq_dvd {m p : ℕ}
    (hp : p.Prime) (hpm : p ∣ m) (hnp2 : ¬ p ^ 2 ∣ m) (hne : m ≠ p) :
    ¬ IsPrimePow m := by
  rintro ⟨q, e, hq, he, rfl⟩
  have hqp : q.Prime := hq.nat_prime
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpm)
  subst hpq
  rcases Nat.lt_or_eq_of_le he with hge2 | rfl
  · exact hnp2 (pow_dvd_pow p hge2)
  · exact hne (pow_one p)

/-- Transfer a natural upper bound on an extended natural to a strict real bound in `EReal`. -/
lemma ereal_lt_of_le_nat {F : ℕ∞} {N : ℕ} {Z : ℝ} (hF : F ≤ (N : ℕ∞))
    (hN : (N : ℝ) < Z) : (F : EReal) < Z.toEReal := by
  apply lt_of_le_of_lt (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENat.toENNReal_mono hF))
  exact EReal.coe_lt_coe_iff.mpr hN

end Sublemma.NumberTheory
