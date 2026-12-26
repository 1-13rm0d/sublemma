module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Sublemma.NumberTheory

/-- The degree-4 cyclotomic repunit `1 + x + x^2 + x^3 + x^4`. -/
def repunit5 (x : ℕ) : ℕ :=
  1 + x + x ^ 2 + x ^ 3 + x ^ 4

/-- The alternating degree-4 repunit `q^4 - q^3 + q^2 - q + 1`, written with the single
subtraction `q - 1`, which is exact for `q ≥ 1`, avoiding alternating signs. -/
def altRepunit5 (q : ℕ) : ℕ :=
  (q - 1) * (q ^ 3 + q) + 1

private lemma repunit5_not_isSquare {q : ℕ} (hq : 5 ≤ q) : ¬ IsSquare (repunit5 q) := by
  rintro ⟨k, hk⟩
  have h1 : (2 * q ^ 2 + q) ^ 2 < 4 * repunit5 q := by
    unfold repunit5
    nlinarith
  have h2 : 4 * repunit5 q < (2 * q ^ 2 + q + 1) ^ 2 := by
    unfold repunit5
    nlinarith
  have hsq : 4 * repunit5 q = (2 * k) ^ 2 := by rw [hk]; ring
  rw [hsq] at h1 h2
  have hlt1 : 2 * q ^ 2 + q < 2 * k := by nlinarith
  have hlt2 : 2 * k < 2 * q ^ 2 + q + 1 := by nlinarith
  omega

private lemma altRepunit5_cast {q : ℕ} (hq : 1 ≤ q) :
    (altRepunit5 q : ℤ) = 1 - q + (q : ℤ) ^ 2 - (q : ℤ) ^ 3 + (q : ℤ) ^ 4 := by
  unfold altRepunit5
  push_cast [Nat.cast_sub hq]
  ring

private lemma altRepunit5_not_isSquare {q : ℕ} (hq : 5 ≤ q) : ¬ IsSquare (altRepunit5 q) := by
  rintro ⟨k, hk⟩
  have hq1 : 1 ≤ q := by omega
  have hcast : (altRepunit5 q : ℤ) = 1 - q + (q : ℤ) ^ 2 - (q : ℤ) ^ 3 + (q : ℤ) ^ 4 :=
    altRepunit5_cast hq1
  have h1 : (2 * (q : ℤ) ^ 2 - q) ^ 2 < 4 * (altRepunit5 q : ℤ) := by
    rw [hcast]
    nlinarith
  have h2 : 4 * (altRepunit5 q : ℤ) < (2 * (q : ℤ) ^ 2 - q + 1) ^ 2 := by
    rw [hcast]
    nlinarith
  have hsq : 4 * (altRepunit5 q : ℤ) = (2 * (k : ℤ)) ^ 2 := by
    have hk' : (altRepunit5 q : ℤ) = (k : ℤ) * k := by exact_mod_cast hk
    rw [hk']
    ring
  rw [hsq] at h1 h2
  have hlt1 : 2 * (q : ℤ) ^ 2 - q < 2 * (k : ℤ) := by nlinarith
  have hlt2 : 2 * (k : ℤ) < 2 * (q : ℤ) ^ 2 - q + 1 := by nlinarith
  omega

private lemma repunit5_odd (q : ℕ) : Odd (repunit5 q) := by
  unfold repunit5
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · simp [Nat.add_mod, Nat.pow_mod, h0]
  · simp [Nat.add_mod, Nat.pow_mod, h1]

private lemma altRepunit5_odd {q : ℕ} : Odd (altRepunit5 q) := by
  unfold altRepunit5
  rw [Nat.odd_iff]
  have h1 : Even (q ^ 3 + q) := by
    rw [Nat.even_iff]
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · simp [Nat.add_mod, Nat.pow_mod, h0]
    · simp [Nat.add_mod, Nat.pow_mod, h1]
  rcases h1 with ⟨t, ht⟩
  rw [ht]
  have h2 : (q - 1) * (t + t) + 1 = 2 * ((q - 1) * t) + 1 := by ring
  rw [h2]
  omega

private lemma altRepunit5_mod8 {q : ℕ} (hq4 : q % 4 = 1) : altRepunit5 q % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
  unfold altRepunit5
  have hsub : 4 * k + 1 - 1 = 4 * k := by omega
  rw [hsub]
  have h : 4 * k * ((4 * k + 1) ^ 3 + (4 * k + 1)) + 1 =
      8 * (k * (32 * k ^ 3 + 24 * k ^ 2 + 8 * k + 1)) + 1 := by ring
  rw [h]
  omega

private lemma repunit5_mod25_of_mod5 {x : ℕ} (hx : x % 5 = 1) : repunit5 x % 25 = 5 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 5 * u + 1 := ⟨x / 5, by omega⟩
  unfold repunit5
  have h : 1 + (5 * u + 1) + (5 * u + 1) ^ 2 + (5 * u + 1) ^ 3 + (5 * u + 1) ^ 4 =
      25 * (25 * u ^ 4 + 25 * u ^ 3 + 10 * u ^ 2 + 2 * u) + 5 := by ring
  rw [h]
  omega

private lemma five_dvd_repunit5_iff (x : ℕ) : 5 ∣ repunit5 x ↔ x % 5 = 1 := by
  constructor
  · intro hd
    have hmod : repunit5 x % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
    unfold repunit5 at hmod
    have hx : x % 5 < 5 := Nat.mod_lt x (by omega)
    have hpow : (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 5 =
        (1 + x % 5 + (x % 5) ^ 2 + (x % 5) ^ 3 + (x % 5) ^ 4) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hpow] at hmod
    interval_cases (x % 5) <;> first | rfl | norm_num at hmod
  · intro hx
    have h25 := repunit5_mod25_of_mod5 hx
    omega

private lemma altRepunit5_mod25_of_mod5 {q : ℕ} (hq : q % 5 = 4) : altRepunit5 q % 25 = 5 := by
  obtain ⟨u, rfl⟩ : ∃ u, q = 5 * u + 4 := ⟨q / 5, by omega⟩
  unfold altRepunit5
  have hsub : 5 * u + 4 - 1 = 5 * u + 3 := by omega
  rw [hsub]
  have h : (5 * u + 3) * ((5 * u + 4) ^ 3 + (5 * u + 4)) + 1 =
      25 * (25 * u ^ 4 + 75 * u ^ 3 + 85 * u ^ 2 + 43 * u + 8) + 5 := by ring
  rw [h]
  omega

private lemma five_dvd_altRepunit5_iff {q : ℕ} (hq1 : 1 ≤ q) :
    5 ∣ altRepunit5 q ↔ q % 5 = 4 := by
  constructor
  · intro hd
    have hmod : (altRepunit5 q : ℤ) % 5 = 0 := by
      have : (5 : ℤ) ∣ (altRepunit5 q : ℤ) := by exact_mod_cast hd
      exact Int.emod_eq_zero_of_dvd this
    rw [altRepunit5_cast hq1] at hmod
    have hq : q % 5 < 5 := Nat.mod_lt q (by omega)
    obtain ⟨u, hu⟩ : ∃ u, q = 5 * u + q % 5 := ⟨q / 5, by omega⟩
    have huZ : (q : ℤ) = 5 * (u : ℤ) + ((q % 5 : ℕ) : ℤ) := by exact_mod_cast hu
    rw [huZ] at hmod
    have hstep : (1 - (5 * (u : ℤ) + ((q % 5 : ℕ) : ℤ)) +
        (5 * (u : ℤ) + ((q % 5 : ℕ) : ℤ)) ^ 2 -
        (5 * (u : ℤ) + ((q % 5 : ℕ) : ℤ)) ^ 3 +
        (5 * (u : ℤ) + ((q % 5 : ℕ) : ℤ)) ^ 4) % 5 =
        (1 - ((q % 5 : ℕ) : ℤ) + ((q % 5 : ℕ) : ℤ) ^ 2 -
        ((q % 5 : ℕ) : ℤ) ^ 3 + ((q % 5 : ℕ) : ℤ) ^ 4) % 5 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      apply Int.emod_eq_zero_of_dvd
      refine ⟨(u : ℤ) * (-1 + 2 * ((q % 5 : ℕ) : ℤ) + 5 * u -
          3 * ((q % 5 : ℕ) : ℤ) ^ 2 - 15 * u * ((q % 5 : ℕ) : ℤ) - 25 * u ^ 2 +
          4 * ((q % 5 : ℕ) : ℤ) ^ 3 + 30 * u * ((q % 5 : ℕ) : ℤ) ^ 2 +
          100 * u ^ 2 * ((q % 5 : ℕ) : ℤ) + 125 * u ^ 3), ?_⟩
      ring
    rw [hstep] at hmod
    interval_cases h : (q % 5) <;> first | rfl | norm_num at hmod
  · intro hq
    have h25 := altRepunit5_mod25_of_mod5 hq
    omega

private lemma coprime_repunit5_altRepunit5 {q : ℕ} (hq1 : 1 ≤ q) :
    (repunit5 q).Coprime (altRepunit5 q) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (repunit5 q) (altRepunit5 q)
  have hdR : d ∣ repunit5 q := Nat.gcd_dvd_left _ _
  have hdC : d ∣ altRepunit5 q := Nat.gcd_dvd_right _ _
  have hR_id : ((q : ℤ) - 1) * (repunit5 q : ℤ) = (q : ℤ) ^ 5 - 1 := by
    unfold repunit5; push_cast; ring
  have hC_id : ((q : ℤ) + 1) * (altRepunit5 q : ℤ) = (q : ℤ) ^ 5 + 1 := by
    rw [altRepunit5_cast hq1]; ring
  have hd1 : (d : ℤ) ∣ (q : ℤ) ^ 5 - 1 := by
    rw [← hR_id]; exact dvd_mul_of_dvd_right (by exact_mod_cast hdR) _
  have hd2 : (d : ℤ) ∣ (q : ℤ) ^ 5 + 1 := by
    rw [← hC_id]; exact dvd_mul_of_dvd_right (by exact_mod_cast hdC) _
  have hd_two : (d : ℤ) ∣ 2 := by
    have hsub := dvd_sub hd2 hd1
    have : (q : ℤ) ^ 5 + 1 - ((q : ℤ) ^ 5 - 1) = 2 := by ring
    rwa [this] at hsub
  have hd_two_nat : d ∣ 2 := by exact_mod_cast hd_two
  have hodd : Odd d := (repunit5_odd q).of_dvd_nat hdR
  rcases (Nat.dvd_prime Nat.prime_two).mp hd_two_nat with h1 | h2
  · exact h1
  · rw [h2] at hodd
    exact absurd hodd (by decide)

private lemma coprime_halfSucc_repunit5 {q : ℕ} (hq4 : q % 4 = 1) :
    ((q + 1) / 2).Coprime (repunit5 q) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set B := (q + 1) / 2
  have h2B : 2 * B = q + 1 := by omega
  have hR : repunit5 q = 2 * B * (q ^ 3 + q) + 1 := by
    unfold repunit5
    rw [h2B]
    ring
  set d := Nat.gcd B (repunit5 q)
  have hdB : d ∣ B := Nat.gcd_dvd_left _ _
  have hdR : d ∣ repunit5 q := Nat.gcd_dvd_right _ _
  rw [hR] at hdR
  have hd_mul : d ∣ 2 * B * (q ^ 3 + q) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdB 2) _
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hd_mul).mp hdR)

private lemma gcd_halfSucc_altRepunit5_dvd_five {q : ℕ} (hq4 : q % 4 = 1) :
    Nat.gcd ((q + 1) / 2) (altRepunit5 q) ∣ 5 := by
  set B := (q + 1) / 2
  have h2B : 2 * B = q + 1 := by omega
  have hq1 : 1 ≤ q := by omega
  have hid : (altRepunit5 q : ℤ) - 5 =
      2 * (B : ℤ) * ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) - 4) := by
    rw [altRepunit5_cast hq1]
    have h2BZ : 2 * (B : ℤ) = (q : ℤ) + 1 := by exact_mod_cast h2B
    rw [h2BZ]
    ring
  set d := Nat.gcd B (altRepunit5 q)
  have hdB : (d : ℤ) ∣ (B : ℤ) := by exact_mod_cast Nat.gcd_dvd_left B (altRepunit5 q)
  have hdC : (d : ℤ) ∣ (altRepunit5 q : ℤ) := by exact_mod_cast Nat.gcd_dvd_right B (altRepunit5 q)
  have hd_sub : (d : ℤ) ∣ (altRepunit5 q : ℤ) - 5 := by
    rw [hid]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdB 2) _
  have hd5 : (d : ℤ) ∣ 5 := by
    have := dvd_sub hdC hd_sub
    have h5 : (altRepunit5 q : ℤ) - ((altRepunit5 q : ℤ) - 5) = 5 := by ring
    rwa [h5] at this
  exact_mod_cast hd5

private lemma exists_prime_odd_factorization_of_not_isSquare {n : ℕ} (hn : n ≠ 0)
    (hnsq : ¬ IsSquare n) : ∃ p, p.Prime ∧ Odd (n.factorization p) := by
  by_contra h
  push Not at h
  apply hnsq
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← sq, ← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have heven : Even (n.factorization p) := Nat.not_odd_iff_even.mp (h p hp_prime)
  rw [← pow_mul]
  congr 1
  obtain ⟨t, ht⟩ := heven
  omega

private lemma repunit5_dvd_geom_sum_mul5 (P k : ℕ) :
    repunit5 P ∣ ∑ i ∈ Finset.range (5 * k), P ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 5 * (k + 1) = 5 * k + 5 := by omega
    rw [hsplit, Finset.sum_range_add]
    refine dvd_add ih ?_
    have h5 : ∑ i ∈ Finset.range 5, P ^ (5 * k + i) = P ^ (5 * k) * repunit5 P := by
      unfold repunit5
      simp [Finset.sum_range_succ, pow_add]
      ring
    rw [h5]
    exact dvd_mul_left _ _

private lemma sigma_one_pow_nine_eq {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) :
    ArithmeticFunction.sigma 1 (q ^ 9) = 2 * ((q + 1) / 2) * repunit5 q * altRepunit5 q := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have h2B : 2 * ((q + 1) / 2) = q + 1 := by omega
  rw [h2B]
  have hq1 : 1 ≤ q := by omega
  zify
  rw [altRepunit5_cast hq1]
  unfold repunit5
  simp [Finset.sum_range_succ]
  ring

private lemma sigma_one_prime_pow_mod_prime {p e : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ e) % p = 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  cases e with
  | zero =>
    simp [Nat.mod_eq_of_lt hp.one_lt]
  | succ e =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have hdvd : p ∣ ∑ i ∈ Finset.range (e + 1), p ^ (i + 1) := by
      apply Finset.dvd_sum
      intro i _
      rw [pow_succ]
      exact dvd_mul_left p (p ^ i)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]

private lemma orderOf_eq_ten_of_dvd_altRepunit5 {q P : ℕ} (hq1 : 1 ≤ q)
    (hP : P.Prime) (hP5 : P ≠ 5) (hPdvd : P ∣ altRepunit5 q) :
    orderOf (q : ZMod P) = 10 ∧ (q : ZMod P) ^ 5 = -1 ∧ 10 ∣ P - 1 := by
  have : Fact P.Prime := ⟨hP⟩
  have hP_odd : P ≠ 2 := by
    intro h2
    have hodd : Odd P := altRepunit5_odd.of_dvd_nat hPdvd
    rw [h2] at hodd
    exact absurd hodd (by decide)
  have hC_id : (q : ℤ) ^ 5 + 1 = ((q : ℤ) + 1) * (altRepunit5 q : ℤ) := by
    rw [altRepunit5_cast hq1]; ring
  have hP_q5 : (P : ℤ) ∣ (q : ℤ) ^ 5 + 1 := by
    rw [hC_id]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hPdvd) _
  have hq5 : (q : ZMod P) ^ 5 = -1 := by
    have h0 : ((q : ZMod P) ^ 5 + 1) = 0 := by
      rw [← Int.cast_natCast q, ← Int.cast_pow, ← Int.cast_one, ← Int.cast_add]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mpr hP_q5
    exact eq_neg_of_add_eq_zero_left h0
  have hneg1_ne_1 : (-1 : ZMod P) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod P) = 0 := by
      have : (1 : ZMod P) + 1 = 0 := by
        calc (1 : ZMod P) + 1 = 1 + (-1) := by rw [h]
          _ = 0 := add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have hP2 : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp (by simpa using h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hP2 with h1 | h2'
    · exact hP.ne_one h1
    · exact hP_odd h2'
  have hq_ne_neg1 : (q : ZMod P) ≠ -1 := by
    intro h
    have h0 : ((q + 1 : ℕ) : ZMod P) = 0 := by
      push_cast; rw [h]; exact neg_add_cancel 1
    have hPq1 : P ∣ q + 1 := (ZMod.natCast_eq_zero_iff (q + 1) P).mp h0
    have hid : (altRepunit5 q : ℤ) - 5 =
        ((q : ℤ) + 1) * ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 3 * (q : ℤ) - 4) := by
      rw [altRepunit5_cast hq1]; ring
    have hPsub : (P : ℤ) ∣ (altRepunit5 q : ℤ) - 5 := by
      rw [hid]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hPq1) _
    have hP5_dvd : (P : ℤ) ∣ 5 := by
      have := dvd_sub (by exact_mod_cast hPdvd : (P : ℤ) ∣ altRepunit5 q) hPsub
      have h5 : (altRepunit5 q : ℤ) - ((altRepunit5 q : ℤ) - 5) = 5 := by ring
      rwa [h5] at this
    have hP5_nat : P ∣ 5 := by exact_mod_cast hP5_dvd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hP5_nat with h1 | h5'
    · exact hP.ne_one h1
    · exact hP5 h5'
  have hq10 : (q : ZMod P) ^ 10 = 1 := by
    calc (q : ZMod P) ^ 10 = ((q : ZMod P) ^ 5) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hq5]
      _ = 1 := neg_one_sq
  have hdvd10 : orderOf (q : ZMod P) ∣ 10 := orderOf_dvd_of_pow_eq_one hq10
  have hpos : 0 < orderOf (q : ZMod P) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨10, by omega, hq10⟩)
  have hle10 : orderOf (q : ZMod P) ≤ 10 := Nat.le_of_dvd (by omega) hdvd10
  have hord : orderOf (q : ZMod P) = 10 := by
    interval_cases h : orderOf (q : ZMod P)
    · have h1 : (q : ZMod P) = 1 := by simpa [h] using pow_orderOf_eq_one (q : ZMod P)
      have : (q : ZMod P) ^ 5 = 1 := by rw [h1]; norm_num
      exact absurd (hq5.symm.trans this) hneg1_ne_1
    · have h2 : (q : ZMod P) ^ 2 = 1 := by simpa [h] using pow_orderOf_eq_one (q : ZMod P)
      rcases sq_eq_one_iff.mp h2 with h1 | hm1
      · have : (q : ZMod P) ^ 5 = 1 := by rw [h1]; norm_num
        exact absurd (hq5.symm.trans this) hneg1_ne_1
      · exact absurd hm1 hq_ne_neg1
    · exfalso; norm_num at hdvd10
    · exfalso; norm_num at hdvd10
    · have h5 : (q : ZMod P) ^ 5 = 1 := by simpa [h] using pow_orderOf_eq_one (q : ZMod P)
      exact absurd (hq5.symm.trans h5) hneg1_ne_1
    · exfalso; norm_num at hdvd10
    · exfalso; norm_num at hdvd10
    · exfalso; norm_num at hdvd10
    · exfalso; norm_num at hdvd10
    · rfl
  have hq_ne0 : (q : ZMod P) ≠ 0 := by
    intro h0
    rw [h0] at hq10
    norm_num at hq10
  have hflt : (q : ZMod P) ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_ne0
  have h10_dvd : 10 ∣ P - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  exact ⟨hord, hq5, h10_dvd⟩

private lemma not_even_pow_mod3_eq2 {q j : ℕ} (hj : Even j) : q ^ j % 3 ≠ 2 := by
  rcases hj with ⟨k, rfl⟩
  rw [← two_mul, pow_mul']
  set a := q ^ k
  have ha : a % 3 < 3 := Nat.mod_lt a (by omega)
  have hsq : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := by simp [Nat.pow_mod]
  rw [hsq]
  interval_cases (a % 3) <;> norm_num

/-- Elementary replacement proof for the signed `ℓ = 5` branch of exponent-nine odd perfect
numbers: if `N = q^9 * m^2` satisfies `σ(N) = 2 * N` with `q` prime, `q ≡ 1 (mod 4)`,
`m > 0`, `gcd(q, m) = 1`, and `s = σ(m^2) / q^9`, then `5 ∣ s` or `q ≡ 1 (mod 5)`
implies `s` has at least three distinct prime divisors. -/
theorem oddPerfect_exp9_signed_repunit_three_primeFactors
    {q m : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hm_pos : 0 < m) (hcop : q.Coprime m)
    (hperf : ArithmeticFunction.sigma 1 (q ^ 9 * m ^ 2) = 2 * (q ^ 9 * m ^ 2))
    (hbranch : 5 ∣ ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 9 ∨ q % 5 = 1) :
    3 ≤ (ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 9).primeFactors.card := by
  have hq5_ge : 5 ≤ q := by
    have := hq.two_le
    have hq2 : q ≠ 2 := by omega
    have hq3 : q ≠ 3 := by omega
    omega
  have hq1 : 1 ≤ q := by omega
  set B := (q + 1) / 2
  set R := repunit5 q
  set C := altRepunit5 q
  set s := ArithmeticFunction.sigma 1 (m ^ 2) / q ^ 9
  have hB_pos : 0 < B := by omega
  have hR_pos : 0 < R := by unfold R repunit5; omega
  have hC_pos : 0 < C := by unfold C altRepunit5; positivity
  -- Factor σ(q^9 * m^2) = σ(q^9) * σ(m^2) and establish m^2 = B * R * C * s.
  have hcop_pow : (q ^ 9).Coprime (m ^ 2) := (hcop.pow_left 9).pow_right 2
  have hmul : ArithmeticFunction.sigma 1 (q ^ 9 * m ^ 2) =
      ArithmeticFunction.sigma 1 (q ^ 9) * ArithmeticFunction.sigma 1 (m ^ 2) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pow
  have hsig_q9 : ArithmeticFunction.sigma 1 (q ^ 9) = 2 * B * R * C :=
    sigma_one_pow_nine_eq hq hq4
  have hcop_q_sig : q.Coprime (ArithmeticFunction.sigma 1 (q ^ 9)) := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro hd
    have hmod := sigma_one_prime_pow_mod_prime (p := q) (e := 9) hq
    have h0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hq9_dvd : q ^ 9 ∣ ArithmeticFunction.sigma 1 (m ^ 2) := by
    have hd : q ^ 9 ∣ ArithmeticFunction.sigma 1 (q ^ 9) * ArithmeticFunction.sigma 1 (m ^ 2) := by
      rw [← hmul, hperf]
      exact ⟨2 * m ^ 2, by ring⟩
    exact (hcop_q_sig.pow_left 9).dvd_of_dvd_mul_left hd
  have hsig_m2 : ArithmeticFunction.sigma 1 (m ^ 2) = q ^ 9 * s :=
    (Nat.mul_div_cancel' hq9_dvd).symm
  have hm2_eq : m ^ 2 = B * R * C * s := by
    have hq9_pos : 0 < q ^ 9 := pow_pos (by omega) 9
    have heq : 2 * q ^ 9 * (B * R * C * s) = 2 * q ^ 9 * m ^ 2 := by
      calc 2 * q ^ 9 * (B * R * C * s)
          = (2 * B * R * C) * (q ^ 9 * s) := by ring
        _ = ArithmeticFunction.sigma 1 (q ^ 9) * ArithmeticFunction.sigma 1 (m ^ 2) := by
            rw [hsig_q9, hsig_m2]
        _ = 2 * (q ^ 9 * m ^ 2) := by rw [← hmul, hperf]
        _ = 2 * q ^ 9 * m ^ 2 := by ring
    exact (mul_left_cancel₀ (by positivity : 2 * q ^ 9 ≠ 0) heq).symm
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hm2_eq
    have : 0 < m ^ 2 := by positivity
    omega
  have hm2_ne0 : m ^ 2 ≠ 0 := by positivity
  -- Coprimalities
  have hcop_RC : R.Coprime C := coprime_repunit5_altRepunit5 hq1
  have hcop_BR : B.Coprime R := coprime_halfSucc_repunit5 hq4
  have hgcd_BC : Nat.gcd B C ∣ 5 := gcd_halfSucc_altRepunit5_dvd_five hq4
  -- Obtain a prime P ≠ 5 with odd valuation in C.
  have hP_exists : ∃ P, P.Prime ∧ P ≠ 5 ∧ Odd (C.factorization P) := by
    by_cases h5C : 5 ∣ C
    · have hq5_4 : q % 5 = 4 := (five_dvd_altRepunit5_iff hq1).mp h5C
      have hC25 : C % 25 = 5 := altRepunit5_mod25_of_mod5 hq5_4
      have hC8 : C % 8 = 1 := altRepunit5_mod8 hq4
      have hC5_ne0 : C / 5 ≠ 0 := by omega
      have hC5_mod8 : (C / 5) % 8 = 5 := by omega
      have h5_ndvd_C5 : ¬ (5 ∣ C / 5) := by omega
      have hC5_nsq : ¬ IsSquare (C / 5) := by
        rintro ⟨k, hk⟩
        have hk8 : k % 8 < 8 := Nat.mod_lt k (by omega)
        have hsq8 : (k * k) % 8 = ((k % 8) * (k % 8)) % 8 := by simp [Nat.mul_mod]
        rw [hk, hsq8] at hC5_mod8
        interval_cases (k % 8) <;> norm_num at hC5_mod8
      obtain ⟨P, hP, hPodd⟩ := exists_prime_odd_factorization_of_not_isSquare hC5_ne0 hC5_nsq
      have hP5 : P ≠ 5 := by
        intro h5
        rw [h5] at hPodd
        have hpos : (C / 5).factorization 5 ≠ 0 := by
          rcases hPodd with ⟨t, ht⟩; omega
        exact h5_ndvd_C5 (Nat.dvd_of_factorization_pos hpos)
      have hC_eq : C = 5 * (C / 5) := (Nat.mul_div_cancel' h5C).symm
      have hfacP : C.factorization P = (C / 5).factorization P := by
        conv_lhs => rw [hC_eq]
        rw [Nat.factorization_mul (by norm_num) hC5_ne0, Finsupp.add_apply]
        have : (5 : ℕ).factorization P = 0 := by
          rw [Nat.Prime.factorization (by norm_num : Nat.Prime 5), Finsupp.single_eq_of_ne hP5]
        rw [this, zero_add]
      exact ⟨P, hP, hP5, hfacP.symm ▸ hPodd⟩
    · obtain ⟨P, hP, hPodd⟩ :=
        exists_prime_odd_factorization_of_not_isSquare (by omega : C ≠ 0) (altRepunit5_not_isSquare hq5_ge)
      change Odd (C.factorization P) at hPodd
      have hP5 : P ≠ 5 := by
        intro h5
        rw [h5] at hPodd
        have hpos : C.factorization 5 ≠ 0 := by rcases hPodd with ⟨t, ht⟩; omega
        exact h5C (Nat.dvd_of_factorization_pos hpos)
      exact ⟨P, hP, hP5, hPodd⟩
  obtain ⟨P, hP, hP5, hP_oddC⟩ := hP_exists
  have hP_dvdC : P ∣ C := Nat.dvd_of_factorization_pos (by rcases hP_oddC with ⟨t, ht⟩; omega)
  have hP_ndvdR : ¬ (P ∣ R) := fun hPR =>
    hP.ne_one (Nat.dvd_one.mp (hcop_RC.gcd_eq_one ▸ Nat.dvd_gcd hPR hP_dvdC))
  have hP_ndvdB : ¬ (P ∣ B) := fun hPB => by
    have hP5_dvd : P ∣ 5 := dvd_trans (Nat.dvd_gcd hPB hP_dvdC) hgcd_BC
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hP5_dvd with h1 | h5'
    · exact hP.ne_one h1
    · exact hP5 h5'
  -- Parity in m^2 = B * R * C * s puts P in s.primeFactors.
  have hBRC_ne0 : B * R * C ≠ 0 := by positivity
  have hfac_m2 : ∀ p, Even ((B * R * C * s).factorization p) := by
    intro p
    rw [← hm2_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact even_two_mul _
  have hP_mem_s : P ∈ s.primeFactors := by
    have hev := hfac_m2 P
    rw [Nat.factorization_mul hBRC_ne0 hs_ne0, Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by omega) (by omega)] at hev
    simp only [Finsupp.add_apply] at hev
    have hB0 : B.factorization P = 0 := Nat.factorization_eq_zero_of_not_dvd hP_ndvdB
    have hR0 : R.factorization P = 0 := Nat.factorization_eq_zero_of_not_dvd hP_ndvdR
    rw [hB0, hR0] at hev
    have hsP_odd : Odd (s.factorization P) := by
      rcases hP_oddC with ⟨t, ht⟩
      rcases hev with ⟨u, hu⟩
      exact ⟨u - t - 1, by omega⟩
    have hsP_pos : s.factorization P ≠ 0 := by rcases hsP_odd with ⟨t, ht⟩; omega
    exact Nat.mem_primeFactors.mpr ⟨hP, Nat.dvd_of_factorization_pos hsP_pos, hs_ne0⟩
  -- Separately, R contributes an odd-valuation prime r0 ≠ P in s.primeFactors.
  obtain ⟨r0, hr0, hr0_oddR⟩ :=
    exists_prime_odd_factorization_of_not_isSquare (by omega : R ≠ 0) (repunit5_not_isSquare hq5_ge)
  change Odd (R.factorization r0) at hr0_oddR
  have hr0_dvdR : r0 ∣ R := Nat.dvd_of_factorization_pos (by rcases hr0_oddR with ⟨t, ht⟩; omega)
  have hr0_ndvdC : ¬ (r0 ∣ C) := fun hC =>
    hr0.ne_one (Nat.dvd_one.mp (hcop_RC.gcd_eq_one ▸ Nat.dvd_gcd hr0_dvdR hC))
  have hr0_ndvdB : ¬ (r0 ∣ B) := fun hB =>
    hr0.ne_one (Nat.dvd_one.mp (hcop_BR.gcd_eq_one ▸ Nat.dvd_gcd hB hr0_dvdR))
  have hr0_ne_P : r0 ≠ P := fun h => hr0_ndvdC (h ▸ hP_dvdC)
  have hr0_mem_s : r0 ∈ s.primeFactors := by
    have hev := hfac_m2 r0
    rw [Nat.factorization_mul hBRC_ne0 hs_ne0, Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by omega) (by omega)] at hev
    simp only [Finsupp.add_apply] at hev
    have hB0 : B.factorization r0 = 0 := Nat.factorization_eq_zero_of_not_dvd hr0_ndvdB
    have hC0 : C.factorization r0 = 0 := Nat.factorization_eq_zero_of_not_dvd hr0_ndvdC
    rw [hB0, hC0] at hev
    have hsr0_odd : Odd (s.factorization r0) := by
      rcases hr0_oddR with ⟨t, ht⟩
      rcases hev with ⟨u, hu⟩
      exact ⟨u - t - 1, by omega⟩
    have hsr0_pos : s.factorization r0 ≠ 0 := by rcases hsr0_odd with ⟨t, ht⟩; omega
    exact Nat.mem_primeFactors.mpr ⟨hr0, Nat.dvd_of_factorization_pos hsr0_pos, hs_ne0⟩
  -- Assume for contradiction that s has at most 2 distinct prime factors.
  by_contra hcard_lt
  push Not at hcard_lt
  have hcard_le2 : s.primeFactors.card ≤ 2 := by omega
  -- Both branches force 5 ∈ s.primeFactors.
  have h5_mem_s : 5 ∈ s.primeFactors := by
    rcases hbranch with h5s | hq5_1
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5s, hs_ne0⟩
    · have hR25 : R % 25 = 5 := repunit5_mod25_of_mod5 hq5_1
      have h5_dvdR : 5 ∣ R := by omega
      have h25_ndvdR : ¬ (5 ^ 2 ∣ R) := by omega
      have hR_fac5 : R.factorization 5 = 1 := by
        have hge : 1 ≤ R.factorization 5 :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)).mp (by simpa using h5_dvdR)
        have hlt : R.factorization 5 < 2 := by
          by_contra hge2
          push Not at hge2
          exact h25_ndvdR ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)).mpr hge2)
        omega
      have h5_ndvdB : ¬ (5 ∣ B) := by omega
      have h5_ndvdC : ¬ (5 ∣ C) := by
        rw [five_dvd_altRepunit5_iff hq1]
        omega
      have hev := hfac_m2 5
      rw [Nat.factorization_mul hBRC_ne0 hs_ne0, Nat.factorization_mul (by positivity) (by omega),
        Nat.factorization_mul (by omega) (by omega)] at hev
      simp only [Finsupp.add_apply] at hev
      rw [Nat.factorization_eq_zero_of_not_dvd h5_ndvdB,
          Nat.factorization_eq_zero_of_not_dvd h5_ndvdC, hR_fac5] at hev
      have hs5_odd : Odd (s.factorization 5) := by
        rcases hev with ⟨u, hu⟩
        exact ⟨u - 1, by omega⟩
      have hs5_pos : s.factorization 5 ≠ 0 := by rcases hs5_odd with ⟨t, ht⟩; omega
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, Nat.dvd_of_factorization_pos hs5_pos, hs_ne0⟩
  -- Since {5, P} ⊆ s.primeFactors and card ≤ 2, s.primeFactors = {5, P} and r0 = 5.
  have hs_pf_eq : s.primeFactors = {5, P} := by
    have hsub : ({5, P} : Finset ℕ) ⊆ s.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h5_mem_s
      · exact hP_mem_s
    have hcard2 : ({5, P} : Finset ℕ).card = 2 := Finset.card_pair hP5.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hr0_eq5 : r0 = 5 := by
    have : r0 ∈ ({5, P} : Finset ℕ) := hs_pf_eq ▸ hr0_mem_s
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_right hr0_ne_P
  have hq5_1 : q % 5 = 1 := (five_dvd_repunit5_iff q).mp (hr0_eq5 ▸ hr0_dvdR)
  have hq_ne5 : q ≠ 5 := by omega
  have hP_dvd_m : P ∣ m := hP.dvd_of_dvd_pow (by
    rw [hm2_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP_dvdC _) s)
  have hq_neP : q ≠ P := fun h =>
    hq.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hP_dvd_m)))
  have hq_nmem_s : q ∉ s.primeFactors := by
    rw [hs_pf_eq]
    simp [hq_ne5, hq_neP]
  -- Order of q modulo P is 10, so P ≡ 1 (mod 10).
  obtain ⟨hord, hq5_zmod, h10_dvd⟩ := orderOf_eq_ten_of_dvd_altRepunit5 hq1 hP hP5 hP_dvdC
  have hP_ge11 : 11 ≤ P := by
    have := hP.two_le
    obtain ⟨k, hk⟩ := h10_dvd
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    omega
  have hP_mod5 : P % 5 = 1 := by
    obtain ⟨k, hk⟩ := h10_dvd
    omega
  -- Consider the exact power P^(2a) ∥ m^2.
  set a := m.factorization P
  have ha_pos : 1 ≤ a :=
    (Nat.Prime.pow_dvd_iff_le_factorization hP (by omega)).mp (by simpa using hP_dvd_m)
  have hfac_m2_P : (m ^ 2).factorization P = 2 * a := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hsig_Pa_dvd : ArithmeticFunction.sigma 1 (P ^ (2 * a)) ∣ q ^ 9 * s := by
    rw [← hsig_m2]
    have hsplit : m ^ 2 = P ^ (2 * a) * (m ^ 2 / P ^ (2 * a)) := by
      have hd : P ^ (2 * a) ∣ m ^ 2 := by
        rw [← hfac_m2_P]
        exact Nat.ordProj_dvd (m ^ 2) P
      exact (Nat.mul_div_cancel' hd).symm
    have hcop_Pa : (P ^ (2 * a)).Coprime (m ^ 2 / P ^ (2 * a)) := by
      rw [← hfac_m2_P]
      exact (Nat.coprime_ordCompl hP hm2_ne0).pow_left _
    conv_rhs => rw [hsplit]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_Pa]
    exact dvd_mul_right _ _
  have hsig_Pa_modP : ArithmeticFunction.sigma 1 (P ^ (2 * a)) % P = 1 :=
    sigma_one_prime_pow_mod_prime hP
  have hP_ndvd_sigPa : ¬ (P ∣ ArithmeticFunction.sigma 1 (P ^ (2 * a))) := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hsig_Pa_pos : 0 < ArithmeticFunction.sigma 1 (P ^ (2 * a)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hP]
    have : 1 ≤ ∑ i ∈ Finset.range (2 * a + 1), P ^ i := by
      rw [Finset.sum_range_succ']
      simp
    omega
  -- Show 5 ∣ σ(P^(2a)): otherwise σ(P^(2a)) = q^b with 1 ≤ b ≤ 9, contradicting ord_P(q) = 10.
  have h5_dvd_sigPa : 5 ∣ ArithmeticFunction.sigma 1 (P ^ (2 * a)) := by
    by_contra h5_ndvd
    have hpf_sub : (ArithmeticFunction.sigma 1 (P ^ (2 * a))).primeFactors ⊆ {q} := by
      intro r hr
      have hr_dvd : r ∣ q ^ 9 * s := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hsig_Pa_dvd
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      rcases hr_prime.dvd_mul.mp hr_dvd with hrq | hrs
      · have : r ∣ q := hr_prime.dvd_of_dvd_pow hrq
        have : r = q := ((Nat.dvd_prime hq).mp this).resolve_left hr_prime.ne_one
        simp [this]
      · have hr_mem : r ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hrs, hs_ne0⟩
        rw [hs_pf_eq] at hr_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
        rcases hr_mem with rfl | rfl
        · exact absurd (Nat.dvd_of_mem_primeFactors hr) h5_ndvd
        · exact absurd (Nat.dvd_of_mem_primeFactors hr) hP_ndvd_sigPa
    set b := (ArithmeticFunction.sigma 1 (P ^ (2 * a))).factorization q
    have hsig_eq_qb : ArithmeticFunction.sigma 1 (P ^ (2 * a)) = q ^ b := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : ArithmeticFunction.sigma 1 (P ^ (2 * a)) ≠ 0)]
      rw [Finsupp.prod, Nat.support_factorization]
      by_cases hq_mem : q ∈ (ArithmeticFunction.sigma 1 (P ^ (2 * a))).primeFactors
      · have hpf_eq : (ArithmeticFunction.sigma 1 (P ^ (2 * a))).primeFactors = {q} :=
          Finset.Subset.antisymm hpf_sub (Finset.singleton_subset_iff.mpr hq_mem)
        rw [hpf_eq, Finset.prod_singleton]
      · have hpf_empty : (ArithmeticFunction.sigma 1 (P ^ (2 * a))).primeFactors = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have : x = q := Finset.mem_singleton.mp (hpf_sub hx)
          exact hq_mem (this ▸ hx)
        have hb0 : b = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hq_mem (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩))
        rw [hpf_empty, Finset.prod_empty, hb0, pow_zero]
    have hb_le9 : b ≤ 9 := by
      have hd : q ^ b ∣ q ^ 9 * s := hsig_eq_qb ▸ hsig_Pa_dvd
      have hfac := (Nat.Prime.pow_dvd_iff_le_factorization hq (by positivity)).mp hd
      rw [Nat.factorization_mul (by positivity) hs_ne0, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hq.factorization_self, mul_one] at hfac
      have hs_q0 : s.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hdq =>
          hq_nmem_s (Nat.mem_primeFactors.mpr ⟨hq, hdq, hs_ne0⟩))
      omega
    have hb_pos : 1 ≤ b := by
      have hgt1 : 1 < ArithmeticFunction.sigma 1 (P ^ (2 * a)) := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hP]
        have h2a : 2 ≤ 2 * a + 1 := by omega
        calc 1 < 1 + P := by omega
          _ = ∑ i ∈ Finset.range 2, P ^ i := by simp [Finset.sum_range_succ]
          _ ≤ ∑ i ∈ Finset.range (2 * a + 1), P ^ i :=
              Finset.sum_le_sum_of_subset (Finset.range_mono h2a)
      rw [hsig_eq_qb] at hgt1
      by_contra h0
      have : b = 0 := by omega
      rw [this, pow_zero] at hgt1
      omega
    have hqb_modP : (q : ZMod P) ^ b = 1 := by
      have hcast : ((q ^ b : ℕ) : ZMod P) = 1 := by
        rw [← hsig_eq_qb, ← ZMod.natCast_mod, hsig_Pa_modP, Nat.cast_one]
      simpa using hcast
    have h10_dvd_b : 10 ∣ b := hord ▸ orderOf_dvd_of_pow_eq_one hqb_modP
    have h10_le_b : 10 ≤ b := Nat.le_of_dvd (by omega) h10_dvd_b
    omega
  -- Since P ≡ 1 (mod 5) and 5 ∣ σ(P^(2a)), 5 ∣ (2a + 1), hence L(P) ∣ σ(P^(2a)).
  have h5_dvd_2a1 : 5 ∣ 2 * a + 1 := by
    have h0 : ((ArithmeticFunction.sigma 1 (P ^ (2 * a)) : ℕ) : ZMod 5) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 5).mpr h5_dvd_sigPa
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hP] at h0
    have hP_z5 : (P : ZMod 5) = 1 := by
      rw [← ZMod.natCast_mod, hP_mod5, Nat.cast_one]
    push_cast at h0
    simp only [hP_z5, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact (ZMod.natCast_eq_zero_iff (2 * a + 1) 5).mp h0
  obtain ⟨k, hk⟩ := h5_dvd_2a1
  have hLP_dvd_sigPa : repunit5 P ∣ ArithmeticFunction.sigma 1 (P ^ (2 * a)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hP, hk]
    exact repunit5_dvd_geom_sum_mul5 P k
  have hLP_dvd : repunit5 P ∣ q ^ 9 * s := dvd_trans hLP_dvd_sigPa hsig_Pa_dvd
  -- Establish L(P) = 5 * q^j for some 1 ≤ j ≤ 9.
  have hLP_pos : 0 < repunit5 P := by unfold repunit5; omega
  have hLP_mod25 : repunit5 P % 25 = 5 := repunit5_mod25_of_mod5 hP_mod5
  have hLP_fac5 : (repunit5 P).factorization 5 = 1 := by
    have h5d : 5 ∣ repunit5 P := by omega
    have h25nd : ¬ (5 ^ 2 ∣ repunit5 P) := by omega
    have hge : 1 ≤ (repunit5 P).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)).mp (by simpa using h5d)
    have hlt : (repunit5 P).factorization 5 < 2 := by
      by_contra hge2
      push Not at hge2
      exact h25nd ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)).mpr hge2)
    omega
  have hP_ndvd_LP : ¬ (P ∣ repunit5 P) := by
    intro hd
    have hLP_modP : repunit5 P % P = 1 := by
      unfold repunit5
      have h : 1 + P + P ^ 2 + P ^ 3 + P ^ 4 = P * (1 + P + P ^ 2 + P ^ 3) + 1 := by ring
      rw [h, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hP.one_lt]
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hLP_pf_sub : (repunit5 P).primeFactors ⊆ {5, q} := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ q ^ 9 * s := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hLP_dvd
    rcases hr_prime.dvd_mul.mp hr_dvd with hrq | hrs
    · have : r ∣ q := hr_prime.dvd_of_dvd_pow hrq
      have : r = q := ((Nat.dvd_prime hq).mp this).resolve_left hr_prime.ne_one
      simp [this]
    · have hr_mem : r ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hrs, hs_ne0⟩
      rw [hs_pf_eq] at hr_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl
      · simp
      · exact absurd (Nat.dvd_of_mem_primeFactors hr) hP_ndvd_LP
  set j := (repunit5 P).factorization q
  have hLP_eq : repunit5 P = 5 * q ^ j := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : repunit5 P ≠ 0)]
    rw [Finsupp.prod, Nat.support_factorization]
    have h5_mem_LP : 5 ∈ (repunit5 P).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by omega, by omega⟩
    by_cases hq_mem_LP : q ∈ (repunit5 P).primeFactors
    · have hpf_eq : (repunit5 P).primeFactors = {5, q} :=
        Finset.Subset.antisymm hLP_pf_sub (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h5_mem_LP
          · exact hq_mem_LP)
      rw [hpf_eq, Finset.prod_pair hq_ne5.symm, hLP_fac5, pow_one]
    · have hpf_eq : (repunit5 P).primeFactors = {5} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hx' := hLP_pf_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          exact hx'.resolve_right (fun hxq => hq_mem_LP (hxq ▸ hx))
        · rintro rfl; exact h5_mem_LP
      have hj0 : j = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hq_mem_LP (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩))
      rw [hpf_eq, Finset.prod_singleton, hLP_fac5, pow_one, hj0, pow_zero, mul_one]
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hLP_eq
    unfold repunit5 at hLP_eq
    omega
  -- Reduce L(P) = 5 * q^j modulo P and raise to the 5th power: (5 * (-1)^j)^5 ≡ 1 (mod P).
  have h5qj_modP : (5 : ZMod P) * (q : ZMod P) ^ j = 1 := by
    have h1 : ((repunit5 P : ℕ) : ZMod P) = 1 := by
      unfold repunit5
      push_cast
      simp
    rw [hLP_eq] at h1
    simpa using h1
  have h5_5 : (5 : ZMod P) ^ 5 * (-1 : ZMod P) ^ j = 1 := by
    calc (5 : ZMod P) ^ 5 * (-1 : ZMod P) ^ j
        = (5 : ZMod P) ^ 5 * ((q : ZMod P) ^ 5) ^ j := by rw [hq5_zmod]
      _ = ((5 : ZMod P) * (q : ZMod P) ^ j) ^ 5 := by ring
      _ = 1 ^ 5 := by rw [h5qj_modP]
      _ = 1 := by norm_num
  -- Split on parity of j.
  rcases Nat.even_or_odd j with hj_even | hj_odd
  · -- Case t = +1 (j even): 5^5 ≡ 1 (mod P), so P ∣ 781 = 11 * 71.
    have hneg1_j : (-1 : ZMod P) ^ j = 1 := hj_even.neg_one_pow
    rw [hneg1_j, mul_one] at h5_5
    have hP_dvd_3124 : P ∣ 3124 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : ((3124 : ℕ) : ZMod P) = (5 : ZMod P) ^ 5 - 1 := by norm_num
      rw [this, h5_5, sub_self]
    have hP_dvd_781 : P ∣ 781 := by
      have hcop4 : P.Coprime 4 := by
        rw [Nat.Prime.coprime_iff_not_dvd hP]
        intro hd
        have := Nat.le_of_dvd (by norm_num) hd
        omega
      exact hcop4.dvd_of_dvd_mul_left (by simpa [show 4 * 781 = 3124 by norm_num] using hP_dvd_3124)
    have hP_11_71 : P = 11 ∨ P = 71 := by
      have h781 : 781 = 11 * 71 := by norm_num
      rw [h781] at hP_dvd_781
      rcases hP.dvd_mul.mp hP_dvd_781 with h11 | h71
      · left; exact ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11).resolve_left hP.ne_one
      · right; exact ((Nat.dvd_prime (by norm_num : Nat.Prime 71)).mp h71).resolve_left hP.ne_one
    rcases hP_11_71 with rfl | rfl
    · have hqj : q ^ j = 3221 := by
        unfold repunit5 at hLP_eq
        omega
      exact not_even_pow_mod3_eq2 hj_even (by rw [hqj])
    · have hqj : q ^ j = 5154941 := by
        unfold repunit5 at hLP_eq
        omega
      exact not_even_pow_mod3_eq2 hj_even (by rw [hqj])
  · -- Case t = -1 (j odd): 5^5 ≡ -1 (mod P), so P ∣ 521, hence P = 521.
    have hneg1_j : (-1 : ZMod P) ^ j = -1 := hj_odd.neg_one_pow
    rw [hneg1_j] at h5_5
    have hP_dvd_3126 : P ∣ 3126 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : ((3126 : ℕ) : ZMod P) = (5 : ZMod P) ^ 5 + 1 := by norm_num
      rw [this]
      have h55 : (5 : ZMod P) ^ 5 = -1 := by
        have := congr_arg Neg.neg h5_5
        simpa using this
      rw [h55, neg_add_cancel]
    have hP_dvd_521 : P ∣ 521 := by
      have hcop6 : P.Coprime 6 := by
        rw [Nat.Prime.coprime_iff_not_dvd hP]
        intro hd
        have := Nat.le_of_dvd (by norm_num) hd
        omega
      exact hcop6.dvd_of_dvd_mul_left (by simpa [show 6 * 521 = 3126 by norm_num] using hP_dvd_3126)
    have hP521 : P = 521 :=
      ((Nat.dvd_prime (by norm_num : Nat.Prime 521)).mp hP_dvd_521).resolve_left hP.ne_one
    rw [hP521] at hLP_eq
    have hqj : q ^ j = 14764381841 := by
      unfold repunit5 at hLP_eq
      omega
    have h11_dvd_qj : 11 ∣ q ^ j := by rw [hqj]; norm_num
    have h121_ndvd_qj : ¬ (11 ^ 2 ∣ q ^ j) := by rw [hqj]; norm_num
    have h11_dvd_q : 11 ∣ q := (by norm_num : Nat.Prime 11).dvd_of_dvd_pow h11_dvd_qj
    have hq_eq11 : q = 11 := (((Nat.dvd_prime hq).mp h11_dvd_q).resolve_left (by norm_num)).symm
    have hj_eq1 : j = 1 := by
      by_contra hne1
      have hj2 : 2 ≤ j := by omega
      apply h121_ndvd_qj
      rw [hq_eq11]
      exact pow_dvd_pow 11 hj2
    rw [hq_eq11, hj_eq1, pow_one] at hqj
    omega

end Sublemma.NumberTheory
