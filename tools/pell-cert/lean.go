package main

import (
	"fmt"
	"math/big"
	"slices"
	"strings"
)

type ltePrimeInfo struct {
	Prime int64
	Rank  int
	Val   int
	Cap   *big.Int // p ^ Val
}

type lteTailGap struct {
	K   int
	Y   *big.Int
	M   *big.Int // S-smooth part of Y
	Rem *big.Int // cofactor > 1 coprime to all p in S
}

type lteDiscPlan struct {
	Primes []ltePrimeInfo
	CapC   *big.Int
	KBound int
	Gaps   []lteTailGap
}

// computePellXY computes (x_k, y_k) for k >= 0 using exact *big.Int arithmetic.
func computePellXY(d, x1, y1 *big.Int, k int) (*big.Int, *big.Int) {
	xk := big.NewInt(1)
	yk := big.NewInt(0)
	for i := 0; i < k; i++ {
		xNext := new(big.Int).Mul(x1, xk)
		tmp := new(big.Int).Mul(d, y1)
		tmp.Mul(tmp, yk)
		xNext.Add(xNext, tmp)

		yNext := new(big.Int).Mul(y1, xk)
		tmp2 := new(big.Int).Mul(x1, yk)
		yNext.Add(yNext, tmp2)

		xk, yk = xNext, yNext
	}
	return xk, yk
}

// computeLTEDiscPlan computes the exact p-adic rank of apparition omega(p),
// valuation v_p(y_{omega(p)}), constant C = prod p^{v_p(y_{omega(p)})},
// exponential crossover KBound, and explicit cofactor witnesses for K < k < KBound.
func computeLTEDiscPlan(dc discriminantCert, primes []int64, cutoffK int) (*lteDiscPlan, error) {
	if !dc.Y1.IsInt64() || dc.Y1.Int64() > maxLeanFundY {
		return nil, fmt.Errorf("D=%s has y1=%s exceeding Lean finite fundamentality bound %d", dc.D, dc.Y1, maxLeanFundY)
	}

	infos := make([]ltePrimeInfo, 0, len(primes))
	capC := big.NewInt(1)
	for _, p := range primes {
		bp := big.NewInt(p)
		rank := 0
		var yRank *big.Int
		xk := big.NewInt(1)
		yk := big.NewInt(0)
		rem := new(big.Int)
		for m := 1; m <= maxLeanRank; m++ {
			xNext := new(big.Int).Mul(dc.X1, xk)
			tmp := new(big.Int).Mul(dc.D, dc.Y1)
			tmp.Mul(tmp, yk)
			xNext.Add(xNext, tmp)

			yNext := new(big.Int).Mul(dc.Y1, xk)
			tmp2 := new(big.Int).Mul(dc.X1, yk)
			yNext.Add(yNext, tmp2)

			xk, yk = xNext, yNext
			if rem.Mod(yk, bp).Sign() == 0 {
				rank = m
				yRank = new(big.Int).Set(yk)
				break
			}
		}
		if rank == 0 {
			return nil, fmt.Errorf("D=%s prime=%d: rank of apparition exceeded %d", dc.D, p, maxLeanRank)
		}
		val := 0
		cur := new(big.Int).Set(yRank)
		q := new(big.Int)
		for {
			q.QuoRem(cur, bp, rem)
			if rem.Sign() != 0 {
				break
			}
			cur.Set(q)
			val++
		}
		pCap := new(big.Int).Exp(bp, big.NewInt(int64(val)), nil)
		capC.Mul(capC, pCap)
		infos = append(infos, ltePrimeInfo{
			Prime: p,
			Rank:  rank,
			Val:   val,
			Cap:   pCap,
		})
	}

	// Find smallest KBound >= cutoffK + 1 such that y1 * (x1 + 1)^(k - 1) > C * k.
	base := new(big.Int).Add(dc.X1, bigOne)
	kBound := cutoffK + 1
	for {
		if kBound-cutoffK-1 > maxLeanTailGap {
			return nil, fmt.Errorf("D=%s: LTE tail gap exceeds %d", dc.D, maxLeanTailGap)
		}
		lhs := new(big.Int).Exp(base, big.NewInt(int64(kBound-1)), nil)
		lhs.Mul(lhs, dc.Y1)
		rhs := new(big.Int).Mul(capC, big.NewInt(int64(kBound)))
		if lhs.Cmp(rhs) > 0 {
			break
		}
		kBound++
	}

	var gaps []lteTailGap
	for k := cutoffK + 1; k < kBound; k++ {
		_, yk := computePellXY(dc.D, dc.X1, dc.Y1, k)
		_, rem := factorSmooth(yk, primes)
		if rem.Cmp(bigOne) <= 0 {
			return nil, fmt.Errorf("D=%s k=%d > cutoff_k=%d unexpectedly S-smooth (y=%s)", dc.D, k, cutoffK, yk)
		}
		mPart := new(big.Int).Quo(yk, rem)
		gaps = append(gaps, lteTailGap{K: k, Y: yk, M: mPart, Rem: rem})
	}

	return &lteDiscPlan{
		Primes: infos,
		CapC:   capC,
		KBound: kBound,
		Gaps:   gaps,
	}, nil
}

const leanCorePrelude = `-- Unconditional standalone Lean 4 certificate emitted by tools/pell-cert.
-- Pure Lean 4 core (no external imports, no sorry/axiom/admit/native_decide/#eval).

namespace PellCert

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsSmooth (S : List Nat) (m : Nat) : Prop :=
  0 < m ∧ ∀ p : Nat, IsPrime p → p ∣ m → p ∈ S

def pellPair (D x1 y1 : Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | k + 1 =>
    let (x, y) := pellPair D x1 y1 k
    (x1 * x + D * y1 * y, y1 * x + x1 * y)

def pellX (D x1 y1 k : Nat) : Nat := (pellPair D x1 y1 k).1
def pellY (D x1 y1 k : Nat) : Nat := (pellPair D x1 y1 k).2

def subsetProds : List Nat → List Nat
  | [] => [1]
  | p :: ps => subsetProds ps ++ (subsetProds ps).map (p * ·)

def prodFactors : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => p ^ e * prodFactors rest

def padicValAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n =>
    if p ≥ 2 ∧ n > 0 ∧ n % p = 0 then
      1 + padicValAux fuel p (n / p)
    else
      0

def padicVal (p n : Nat) : Nat := padicValAux n p n
def padicPow (p n : Nat) : Nat := p ^ padicVal p n

private theorem not_dvd_one_of_prime {p : Nat} (hp : IsPrime p) (h : p ∣ 1) : False := by
  have := Nat.le_of_dvd (by decide) h
  have := hp.1
  omega

private theorem euclid_prime {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgd with h1 | hp'
  · right
    have h1' : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    rw [Nat.gcd_mul_right, h1, Nat.one_mul] at h1'
    exact h1'
  · left
    rw [← hp']
    exact Nat.gcd_dvd_right p a

private theorem prime_dvd_pow {p q e : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q ^ e) :
    p = q := by
  induction e with
  | zero => exact False.elim (not_dvd_one_of_prime hp h)
  | succ e ih =>
    rw [Nat.pow_succ] at h
    rcases euclid_prime hp h with h1 | h2
    · exact ih h1
    · rcases hq.2 p h2 with h1 | heq
      · have := hp.1; omega
      · exact heq

private theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hsearch : ∀ k ≤ n, (∃ d ≤ k, d ∣ n ∧ d ≠ 1 ∧ d ≠ n) ∨ (∀ d ≤ k, d ∣ n → d = 1 ∨ d = n) := by
      intro k
      induction k with
      | zero =>
        intro _
        right
        intro d hd hdvd
        have : d = 0 := by omega
        subst this
        rcases hdvd with ⟨q, hq⟩
        omega
      | succ k ihk =>
        intro hk
        rcases ihk (by omega) with ⟨d, hd, h1, h2, h3⟩ | hall
        · exact Or.inl ⟨d, by omega, h1, h2, h3⟩
        · by_cases hdvd : (k + 1) ∣ n
          · by_cases h1 : k + 1 = 1
            · right
              intro d hd hdn
              by_cases heq : d = k + 1
              · left; omega
              · exact hall d (by omega) hdn
            · by_cases h2 : k + 1 = n
              · right
                intro d hd hdn
                by_cases heq : d = k + 1
                · right; omega
                · exact hall d (by omega) hdn
              · exact Or.inl ⟨k + 1, Nat.le_refl _, hdvd, h1, h2⟩
          · right
            intro d hd hdn
            by_cases heq : d = k + 1
            · subst heq; contradiction
            · exact hall d (by omega) hdn
    rcases hsearch n (Nat.le_refl n) with ⟨d, _, hdvd, hne1, hnen⟩ | hall
    · have hdpos : 0 < d := by
        cases d with
        | zero => rcases hdvd with ⟨q, hq⟩; omega
        | succ d => exact Nat.succ_pos d
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      rcases ih d (by omega) (by omega) with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩
    · refine ⟨n, ⟨hn, fun d hd => hall d (Nat.le_of_dvd (by omega) hd) hd⟩, Nat.dvd_refl n⟩

private theorem isSmooth_of_prodFactors (S : List Nat) (fs : List (Nat × Nat))
    (hS : ∀ x ∈ fs, x.1 ∈ S ∧ IsPrime x.1) :
    IsSmooth S (prodFactors fs) := by
  induction fs with
  | nil =>
    refine ⟨by decide, fun p hp hdvd => False.elim (not_dvd_one_of_prime hp hdvd)⟩
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    have hq := hS (q, e) (List.mem_cons_self ..)
    have htl := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
    have hpos : 0 < q ^ e := Nat.pow_pos (by have := hq.2.1; omega)
    refine ⟨Nat.mul_pos hpos htl.1, fun p hp hdvd => ?_⟩
    rcases euclid_prime hp hdvd with h1 | h2
    · have heq := prime_dvd_pow hp hq.2 h1
      subst heq
      exact hq.1
    · exact htl.2 p hp h2

private theorem not_isSmooth_of_cofactor (S : List Nat) (m c r : Nat)
    (hm : m = c * r) (hr : 2 ≤ r) (hcop : ∀ p ∈ S, r % p ≠ 0) :
    ¬ IsSmooth S m := by
  intro hs
  rcases exists_prime_dvd r hr with ⟨q, hq, hqr⟩
  have hqm : q ∣ m := by rw [hm]; exact Nat.dvd_mul_left_of_dvd hqr c
  have hmem : q ∈ S := hs.2 q hq hqm
  have hmod : r % q = 0 := Nat.mod_eq_zero_of_dvd hqr
  exact hcop q hmem hmod

private theorem squarefree_decomp : ∀ m : Nat, 0 < m →
    ∃ D z : Nat, 0 < D ∧ 0 < z ∧ m = D * (z * z) ∧ ∀ p : Nat, IsPrime p → ¬ (p * p ∣ D) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hsearch : ∀ k ≤ m, (∃ p ≤ k, IsPrime p ∧ p * p ∣ m) ∨ (∀ p ≤ k, IsPrime p → ¬ (p * p ∣ m)) := by
      intro k
      induction k with
      | zero =>
        intro _; right; intro p hp hpr; have := hpr.1; omega
      | succ k ihk =>
        intro hk
        rcases ihk (by omega) with ⟨p, hp, h1, h2⟩ | hall
        · exact Or.inl ⟨p, by omega, h1, h2⟩
        · by_cases hdv : (k + 1) * (k + 1) ∣ m
          · by_cases hpr : IsPrime (k + 1)
            · exact Or.inl ⟨k + 1, Nat.le_refl _, hpr, hdv⟩
            · right
              intro p hp hpp
              by_cases heq : p = k + 1
              · subst heq; contradiction
              · exact hall p (by omega) hpp
          · right
            intro p hp hpp
            by_cases heq : p = k + 1
            · subst heq; exact hdv
            · exact hall p (by omega) hpp
    rcases hsearch m (Nat.le_refl m) with ⟨p, _, hp, ⟨m', hm'⟩⟩ | hall
    · have hp2 : 2 ≤ p := hp.1
      have hm'pos : 0 < m' := by
        cases m' with
        | zero => omega
        | succ m' => exact Nat.succ_pos m'
      have hm'lt : m' < m := by
        have : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have hlt_m : m' < p * p * m' := by
          calc m' = 1 * m' := (Nat.one_mul m').symm
            _ < 4 * m' := Nat.mul_lt_mul_of_pos_right (by decide) hm'pos
            _ ≤ p * p * m' := Nat.mul_le_mul_right m' this
        omega
      rcases ih m' hm'lt hm'pos with ⟨D, z, hD, hz, heq, hsfD⟩
      refine ⟨D, p * z, hD, Nat.mul_pos (by omega) hz, ?_, hsfD⟩
      grind
    · refine ⟨m, 1, hm, by decide, by omega, fun p hpp hdv => ?_⟩
      have hple : p ≤ m := Nat.le_of_dvd hm (Nat.dvd_trans (Nat.dvd_mul_right p p) hdv)
      exact hall p hple hpp hdv

private theorem mem_subsetProds (S : List Nat) :
    ∀ D : Nat, 0 < D → (∀ p : Nat, IsPrime p → ¬ (p * p ∣ D)) →
      (∀ p : Nat, IsPrime p → p ∣ D → p ∈ S) → D ∈ subsetProds S := by
  induction S with
  | nil =>
    intro D hD _ hsm
    by_cases hD1 : D = 1
    · subst hD1; exact List.mem_cons_self ..
    · rcases exists_prime_dvd D (by omega) with ⟨p, hp, hpd⟩
      cases hsm p hp hpd
  | cons p ps ih =>
    intro D hD hsf hsm
    by_cases hpd : p ∣ D
    · rcases hpd with ⟨D', hD'⟩
      have hD'pos : 0 < D' := by
        cases D' with
        | zero => omega
        | succ D' => exact Nat.succ_pos D'
      have hsf' : ∀ q : Nat, IsPrime q → ¬ (q * q ∣ D') := by
        intro q hq hqq
        exact hsf q hq (by rw [hD']; exact Nat.dvd_mul_left_of_dvd hqq p)
      have hsm' : ∀ q : Nat, IsPrime q → q ∣ D' → q ∈ ps := by
        intro q hq hqd
        have hmem := hsm q hq (by rw [hD']; exact Nat.dvd_mul_left_of_dvd hqd p)
        rcases List.mem_cons.mp hmem with rfl | hps
        · exfalso
          exact hsf q hq (by rw [hD']; exact Nat.mul_dvd_mul_left q hqd)
        · exact hps
      have hmem := ih D' hD'pos hsf' hsm'
      rw [subsetProds, List.mem_append]
      right
      rw [hD']
      exact List.mem_map_of_mem hmem
    · have hsm' : ∀ q : Nat, IsPrime q → q ∣ D → q ∈ ps := by
        intro q hq hqd
        rcases List.mem_cons.mp (hsm q hq hqd) with rfl | hps
        · contradiction
        · exact hps
      rw [subsetProds, List.mem_append]
      left
      exact ih D hD hsf hsm'

private theorem pell_d_partition (S : List Nat) (n : Nat) (hn : 0 < n) (hs : IsSmooth S (n * (n + 1))) :
    ∃ D z : Nat, D ∈ subsetProds S ∧ D ≠ 1 ∧ 0 < z ∧
      (2 * n + 1) * (2 * n + 1) = D * (2 * z) * (2 * z) + 1 ∧
      (2 ∈ S → IsSmooth S (2 * z)) := by
  rcases squarefree_decomp (n * (n + 1)) (Nat.mul_pos hn (Nat.succ_pos n)) with ⟨D, z, hD, hz, heq, hsf⟩
  have hDmem : D ∈ subsetProds S := by
    apply mem_subsetProds S D hD hsf
    intro p hp hpd
    exact hs.2 p hp (by rw [heq]; exact Nat.dvd_mul_right_of_dvd hpd (z * z))
  have hDne1 : D ≠ 1 := by
    intro h1
    subst h1
    rw [Nat.one_mul] at heq
    by_cases hzn : z ≤ n
    · have h1 : z * z ≤ n * n := Nat.mul_le_mul hzn hzn
      have h2 : n * n < n * (n + 1) := by rw [Nat.mul_succ]; omega
      omega
    · have h1 : (n + 1) * (n + 1) ≤ z * z := Nat.mul_le_mul (by omega) (by omega)
      have h2 : n * (n + 1) < (n + 1) * (n + 1) := by rw [Nat.succ_mul]; omega
      omega
  refine ⟨D, z, hDmem, hDne1, hz, by grind, ?_⟩
  intro h2S
  refine ⟨by omega, fun p hp hpd => ?_⟩
  rcases euclid_prime hp hpd with hp2 | hpz
  · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hge : 2 ≤ p := hp.1
    have hp_eq : p = 2 := by omega
    subst hp_eq
    exact h2S
  · exact hs.2 p hp (by rw [heq]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hpz z) D)

private theorem noSmallPell_sound (D y1 : Nat)
    (h : (List.range y1).all (fun y =>
      y == 0 ||
      (let m := D * y * y + 1; let s := Nat.sqrt m; s * s < m && m < (s + 1) * (s + 1))) = true) :
    ∀ x y : Nat, 0 < y → x * x = D * y * y + 1 → y1 ≤ y := by
  intro x y hy heq
  by_cases hlt : y < y1
  · exfalso
    have hmem : y ∈ List.range y1 := List.mem_range.mpr hlt
    have hchk := List.all_eq_true.mp h y hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with hy0 | ⟨hlo, hhi⟩
    · omega
    · by_cases hle : x ≤ Nat.sqrt (D * y * y + 1)
      · have := Nat.mul_le_mul hle hle; omega
      · have hge : Nat.sqrt (D * y * y + 1) + 1 ≤ x := by omega
        have := Nat.mul_le_mul hge hge; omega
  · omega

private theorem pell_eq (D x1 y1 : Nat) (h1 : x1 * x1 = D * y1 * y1 + 1) :
    ∀ k : Nat, pellX D x1 y1 k * pellX D x1 y1 k = D * pellY D x1 y1 k * pellY D x1 y1 k + 1 := by
  intro k
  induction k with
  | zero => simp [pellX, pellY, pellPair]
  | succ k ih =>
    simp only [pellX, pellY, pellPair] at ih ⊢
    generalize pellPair D x1 y1 k = p at ih ⊢
    rcases p with ⟨x, y⟩
    dsimp only at ih ⊢
    grind

private theorem pell_add (D x1 y1 : Nat) :
    ∀ b a : Nat,
      pellPair D x1 y1 (a + b) =
        (pellX D x1 y1 a * pellX D x1 y1 b + D * pellY D x1 y1 a * pellY D x1 y1 b,
         pellY D x1 y1 a * pellX D x1 y1 b + pellX D x1 y1 a * pellY D x1 y1 b) := by
  intro b
  induction b with
  | zero =>
    intro a
    simp [pellX, pellY, pellPair]
  | succ b ih =>
    intro a
    rw [Nat.add_succ]
    simp only [pellX, pellY, pellPair] at ih ⊢
    rw [ih a]
    generalize pellPair D x1 y1 a = pa
    generalize pellPair D x1 y1 b = pb
    rcases pa with ⟨xa, ya⟩
    rcases pb with ⟨xb, yb⟩
    dsimp only
    apply Prod.ext <;> grind

private theorem pell_mul (D x1 y1 m : Nat) :
    ∀ t : Nat, pellPair D x1 y1 (m * t) = pellPair D (pellX D x1 y1 m) (pellY D x1 y1 m) t := by
  intro t
  induction t with
  | zero => simp [pellPair]
  | succ t ih =>
    rw [Nat.mul_succ, pell_add, pellPair, ← ih]
    simp only [pellX, pellY]
    apply Prod.ext <;> grind

private theorem pell_descent (D x1 y1 : Nat) (hx1 : 2 ≤ x1)
    (h1 : x1 * x1 = D * y1 * y1 + 1)
    (hfund : ∀ x y : Nat, 0 < y → x * x = D * y * y + 1 → y1 ≤ y) :
    ∀ y x : Nat, 0 < y → x * x = D * y * y + 1 →
      ∃ k : Nat, 0 < k ∧ x = pellX D x1 y1 k ∧ y = pellY D x1 y1 k := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hy heq
    have hge : y1 ≤ y := hfund x y hy heq
    by_cases hyeq : y = y1
    · subst hyeq
      have hxeq : x = x1 := by
        have hsq : x * x = x1 * x1 := by rw [heq, h1]
        by_cases hlt : x < x1
        · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
        · by_cases hgt : x1 < x
          · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
          · omega
      exact ⟨1, by decide, by simp [pellX, pellPair, hxeq], by simp [pellY, pellPair]⟩
    · have hylt : y1 < y := by omega
      have hxy1 : y1 * x < x1 * y := by
        have hysq : y1 * y1 < y * y := Nat.mul_lt_mul_of_lt_of_lt hylt hylt
        have ha : (y1 * x) * (y1 * x) = D * y1 * y1 * (y * y) + y1 * y1 := by
          have : (y1 * x) * (y1 * x) = y1 * y1 * (x * x) := by grind
          rw [this, heq]; grind
        have hb : (x1 * y) * (x1 * y) = D * y1 * y1 * (y * y) + y * y := by
          have : (x1 * y) * (x1 * y) = (x1 * x1) * (y * y) := by grind
          rw [this, h1]; grind
        have hsq : (y1 * x) * (y1 * x) < (x1 * y) * (x1 * y) := by omega
        by_cases hge2 : x1 * y ≤ y1 * x
        · have := Nat.mul_le_mul hge2 hge2; omega
        · omega
      have hdx : D * y1 * y < x1 * x := by
        have ha : (x1 * x) * (x1 * x) = (D * y1 * y) * (D * y1 * y) + D * y1 * y1 + D * y * y + 1 := by
          have : (x1 * x) * (x1 * x) = (x1 * x1) * (x * x) := by grind
          rw [this, h1, heq]; grind
        have hsq : (D * y1 * y) * (D * y1 * y) < (x1 * x) * (x1 * x) := by omega
        by_cases hge2 : x1 * x ≤ D * y1 * y
        · have := Nat.mul_le_mul hge2 hge2; omega
        · omega
      let x' := x1 * x - D * y1 * y
      let y' := x1 * y - y1 * x
      have hy'pos : 0 < y' := by dsimp [y']; omega
      have hy'lt : y' < y := by
        dsimp [y']
        have hlt2 : (x1 - 1) * y < y1 * x := by
          have hysqpos : 0 < y * y := Nat.mul_pos hy hy
          have hsub : (x1 - 1) * (x1 - 1) < x1 * x1 - 1 := by
            have : x1 = (x1 - 1) + 1 := by omega
            have hsq1 : x1 * x1 = (x1 - 1) * (x1 - 1) + 2 * (x1 - 1) + 1 := by grind
            omega
          have h12 : (x1 - 1) * (x1 - 1) * (y * y) < (x1 * x1 - 1) * (y * y) :=
            Nat.mul_lt_mul_of_pos_right hsub hysqpos
          have ha : ((x1 - 1) * y) * ((x1 - 1) * y) = (x1 - 1) * (x1 - 1) * (y * y) := by grind
          have hb : (y1 * x) * (y1 * x) = (x1 * x1 - 1) * (y * y) + y1 * y1 := by
            have h1' : D * y1 * y1 = x1 * x1 - 1 := by omega
            have : (y1 * x) * (y1 * x) = D * y1 * y1 * (y * y) + y1 * y1 := by
              have : (y1 * x) * (y1 * x) = y1 * y1 * (x * x) := by grind
              rw [this, heq]; grind
            rw [this, h1']
          have hsq : ((x1 - 1) * y) * ((x1 - 1) * y) < (y1 * x) * (y1 * x) := by omega
          by_cases hge2 : y1 * x ≤ (x1 - 1) * y
          · have := Nat.mul_le_mul hge2 hge2; omega
          · omega
        have : (x1 - 1) * y + y = x1 * y := by
          have h1' : x1 = (x1 - 1) + 1 := by omega
          conv => rhs; rw [h1']
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hx'add : x' + D * y1 * y = x1 * x := by dsimp [x']; omega
      have hy'add : y' + y1 * x = x1 * y := by dsimp [y']; omega
      have hreconX : x = x1 * x' + D * y1 * y' := by grind
      have hreconY : y = y1 * x' + x1 * y' := by grind
      have hx'eq : x' * x' = D * y' * y' + 1 := by grind
      rcases ih y' hy'lt x' hy'pos hx'eq with ⟨k, hk, hkx, hky⟩
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · change x = x1 * pellX D x1 y1 k + D * y1 * pellY D x1 y1 k
        rw [← hkx, ← hky]; exact hreconX
      · change y = y1 * pellX D x1 y1 k + x1 * pellY D x1 y1 k
        rw [← hkx, ← hky]; exact hreconY

private theorem pellY_growth (D x1 y1 : Nat) (hD : 2 ≤ D) (hy1 : 1 ≤ y1)
    (h1 : x1 * x1 = D * y1 * y1 + 1) :
    ∀ k : Nat, 1 ≤ k → y1 * (x1 + 1) ^ (k - 1) ≤ pellY D x1 y1 k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp [pellY, pellPair]
    | succ k =>
      have hk := ih (by omega)
      have hpeq := pell_eq D x1 y1 h1 (k + 1)
      have hxgt : pellY D x1 y1 (k + 1) ≤ pellX D x1 y1 (k + 1) := by
        by_cases hlt : pellX D x1 y1 (k + 1) < pellY D x1 y1 (k + 1)
        · have h1' := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
          have h2' : pellY D x1 y1 (k + 1) * pellY D x1 y1 (k + 1) ≤ D * pellY D x1 y1 (k + 1) * pellY D x1 y1 (k + 1) := by
            rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
          omega
        · omega
      have hmul : y1 * ((x1 + 1) ^ k * (x1 + 1)) ≤ pellY D x1 y1 (k + 1) * (x1 + 1) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (x1 + 1) hk
      have hterm : pellY D x1 y1 (k + 1) ≤ y1 * pellX D x1 y1 (k + 1) :=
        Nat.le_trans hxgt (Nat.le_mul_of_pos_left _ (by omega))
      have hstep : pellY D x1 y1 (k + 1) * (x1 + 1) ≤ y1 * pellX D x1 y1 (k + 1) + x1 * pellY D x1 y1 (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (pellY D x1 y1 (k + 1)) x1]
        omega
      have hgoal : pellY D x1 y1 (k + 2) = y1 * pellX D x1 y1 (k + 1) + x1 * pellY D x1 y1 (k + 1) := rfl
      rw [Nat.add_sub_cancel, Nat.pow_succ, hgoal]
      exact Nat.le_trans hmul hstep

private theorem exp_beats_linear (y1 base C K0 : Nat) (hbase : 3 ≤ base) (hK0 : 1 ≤ K0)
    (hinit : C * K0 < y1 * base ^ (K0 - 1)) :
    ∀ k : Nat, K0 ≤ k → C * k < y1 * base ^ (k - 1) := by
  intro k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
  induction d with
  | zero => simpa using hinit
  | succ d ih =>
    have hpow : (K0 + (d + 1)) - 1 = (K0 + d - 1) + 1 := by omega
    rw [hpow, Nat.pow_succ, ← Nat.mul_assoc]
    have hmul : C * (K0 + d) * base < y1 * base ^ (K0 + d - 1) * base :=
      Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by omega)
    have hstep : C * (K0 + (d + 1)) ≤ C * (K0 + d) * base := by
      have h1 : C * (K0 + (d + 1)) = C * (K0 + d) + C := by rw [← Nat.add_assoc, Nat.mul_succ]
      have h2 : C ≤ C * (K0 + d) := Nat.le_mul_of_pos_right C (by omega)
      have h3 : C * (K0 + d) * 2 ≤ C * (K0 + d) * base := Nat.mul_le_mul_left (C * (K0 + d)) (by omega)
      omega
    omega

private theorem pell_mod_pow (D A B p e : Nat) (hB : p ^ e ∣ B) :
    ∀ t : Nat,
      pellX D A B t % p ^ (2 * e) = A ^ t % p ^ (2 * e) ∧
      pellY D A B t % p ^ (3 * e) = (t * A ^ (t - 1) * B) % p ^ (3 * e) := by
  intro t
  induction t with
  | zero => simp [pellX, pellY, pellPair]
  | succ t ih =>
    rcases ih with ⟨ihx, ihy⟩
    have h2e : p ^ e * p ^ e = p ^ (2 * e) := by rw [← Nat.pow_add, show e + e = 2 * e by omega]
    have h3e : p ^ e * p ^ (2 * e) = p ^ (3 * e) := by rw [← Nat.pow_add, show e + 2 * e = 3 * e by omega]
    have hy_dvd : p ^ e ∣ pellY D A B t := by
      have h3ge : p ^ e ∣ p ^ (3 * e) := Nat.pow_dvd_pow p (by omega)
      have hmod : pellY D A B t % p ^ e = (t * A ^ (t - 1) * B) % p ^ e := by
        have := congrArg (· % p ^ e) ihy
        rwa [Nat.mod_mod_of_dvd _ h3ge, Nat.mod_mod_of_dvd _ h3ge] at this
      have hr : (t * A ^ (t - 1) * B) % p ^ e = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hB _)
      exact Nat.dvd_of_mod_eq_zero (by omega)
    constructor
    · change (A * pellX D A B t + D * B * pellY D A B t) % p ^ (2 * e) = A ^ (t + 1) % p ^ (2 * e)
      have hDB : p ^ (2 * e) ∣ D * B * pellY D A B t := by
        rw [← h2e, Nat.mul_assoc]
        exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul hB hy_dvd) D
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hDB, Nat.add_zero, Nat.mod_mod]
      rw [Nat.mul_mod, ihx, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm (A ^ t) A]
    · change (B * pellX D A B t + A * pellY D A B t) % p ^ (3 * e) = ((t + 1) * A ^ (t + 1 - 1) * B) % p ^ (3 * e)
      have hBx : (B * pellX D A B t) % p ^ (3 * e) = (B * A ^ t) % p ^ (3 * e) := by
        rcases hB with ⟨b0, hb0⟩
        conv => lhs; rw [hb0]
        conv => rhs; rw [hb0]
        rw [Nat.mul_assoc, Nat.mul_assoc, ← h3e, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        congr 1
        rw [← hb0, Nat.mul_mod, ihx, ← Nat.mul_mod]
      rw [Nat.add_mod, hBx, Nat.mul_mod A (pellY D A B t), ihy, ← Nat.mul_mod, ← Nat.add_mod]
      cases t with
      | zero => simp
      | succ t =>
        simp only [Nat.add_sub_cancel]
        congr 1
        have hAt : A * ((t + 1) * A ^ t * B) = (t + 1) * A ^ (t + 1) * B := by
          rw [Nat.pow_succ]; grind
        rw [hAt]
        grind

private theorem padicValAux_spec (p : Nat) (hp : 2 ≤ p) :
    ∀ fuel n : Nat, 0 < n → n ≤ fuel →
      p ^ padicValAux fuel p n ∣ n ∧ ¬ (p ^ (padicValAux fuel p n + 1) ∣ n) := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle
    by_cases hd : n % p = 0
    · have hcond : p ≥ 2 ∧ n > 0 ∧ n % p = 0 := ⟨hp, hn, hd⟩
      simp only [padicValAux, hcond, and_self, ite_true]
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      rcases ih (n / p) hdiv_pos (by omega) with ⟨h1, h2⟩
      have hmul : n = p * (n / p) := by
        have := Nat.div_add_mod n p; omega
      constructor
      · rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ p]
        conv => rhs; rw [hmul]
        exact Nat.mul_dvd_mul_left p h1
      · intro hbad
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ p] at hbad
        have hbad' : p * p ^ (padicValAux fuel p (n / p) + 1) ∣ p * (n / p) := by
          rw [← hmul]; exact hbad
        exact h2 ((Nat.mul_dvd_mul_iff_left (by omega)).mp hbad')
    · have hcond : ¬ (p ≥ 2 ∧ n > 0 ∧ n % p = 0) := by omega
      simp only [padicValAux, hcond, ite_false]
      constructor
      · exact Nat.one_dvd n
      · intro hbad
        simp only [Nat.zero_add, Nat.pow_one] at hbad
        exact hd (Nat.mod_eq_zero_of_dvd hbad)

private theorem padicPow_dvd (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) : padicPow p n ∣ n :=
  (padicValAux_spec p hp n n hn (Nat.le_refl n)).1

private theorem padicPow_not_dvd_succ (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) :=
  (padicValAux_spec p hp n n hn (Nat.le_refl n)).2

private theorem padicVal_eq_of_dvd_not_dvd {p n e : Nat} (hp : 2 ≤ p) (hn : 0 < n)
    (h1 : p ^ e ∣ n) (h2 : ¬ (p ^ (e + 1) ∣ n)) : padicVal p n = e := by
  have hd := padicPow_dvd p n hp hn
  have hnd := padicPow_not_dvd_succ p n hp hn
  by_cases hlt : padicVal p n < e
  · exfalso; exact hnd (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) h1)
  · by_cases hgt : e < padicVal p n
    · exfalso; exact h2 (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hd)
    · omega

private theorem pell_padic_mul (D x1 y1 m p : Nat) (hp : IsPrime p)
    (h1 : x1 * x1 = D * y1 * y1 + 1) (hm : 0 < m) (hpm : p ∣ pellY D x1 y1 m)
    (hy1 : 1 ≤ y1) (hD : 2 ≤ D) :
    ∀ t : Nat, 0 < t → padicPow p (pellY D x1 y1 (m * t)) = padicPow p (pellY D x1 y1 m) * padicPow p t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    have hYpos : ∀ k, 0 < k → 0 < pellY D x1 y1 k := fun k hk => by
      have := pellY_growth D x1 y1 hD hy1 h1 k hk
      have hpow : 1 ≤ (x1 + 1) ^ (k - 1) := Nat.pow_pos (by omega)
      have := Nat.mul_le_mul hy1 hpow
      omega
    have hym_pos : 0 < pellY D x1 y1 m := hYpos m hm
    have hymt_pos : 0 < pellY D x1 y1 (m * t) := hYpos (m * t) (Nat.mul_pos hm ht)
    have hp2 : 2 ≤ p := hp.1
    have hpeq_m := pell_eq D x1 y1 h1 m
    have hxm_cop : ¬ (p ∣ pellX D x1 y1 m) := by
      intro hpx
      have h1d : p ∣ 1 := by
        have hpx2 : p ∣ pellX D x1 y1 m * pellX D x1 y1 m := Nat.dvd_mul_right_of_dvd hpx _
        have hpy2 : p ∣ D * pellY D x1 y1 m * pellY D x1 y1 m :=
          Nat.dvd_mul_left_of_dvd hpm _
        rw [hpeq_m] at hpx2
        exact (Nat.dvd_add_right hpy2).mp hpx2
      exact not_dvd_one_of_prime hp h1d
    have he_pos : 1 ≤ padicVal p (pellY D x1 y1 m) := by
      by_cases h0 : padicVal p (pellY D x1 y1 m) = 0
      · exfalso
        have hnd := padicPow_not_dvd_succ p (pellY D x1 y1 m) hp2 hym_pos
        rw [h0] at hnd; simp at hnd; exact hnd hpm
      · omega
    by_cases hpt : p ∣ t
    · rcases hpt with ⟨t', ht'⟩
      have ht'pos : 0 < t' := by
        cases t' with
        | zero => omega
        | succ t' => exact Nat.succ_pos t'
      have ht'lt : t' < t := by
        rw [ht']; calc t' = 1 * t' := (Nat.one_mul t').symm
          _ < p * t' := Nat.mul_lt_mul_of_pos_right (by omega) ht'pos
      have hmt'pos : 0 < m * t' := Nat.mul_pos hm ht'pos
      have hpmt' : p ∣ pellY D x1 y1 (m * t') := by
        have hstep := (pell_mod_pow D (pellX D x1 y1 m) (pellY D x1 y1 m) p 1 (by simpa using hpm) t').2
        have hmul_eq : pellY D x1 y1 (m * t') = pellY D (pellX D x1 y1 m) (pellY D x1 y1 m) t' := by
          simp [pellY, pell_mul]
        rw [hmul_eq]
        have h1d : p ∣ p ^ (3 * 1) := by
          have : p = p ^ 1 := (Nat.pow_one p).symm
          conv => lhs; rw [this]
          exact Nat.pow_dvd_pow p (by decide)
        have hmod : pellY D (pellX D x1 y1 m) (pellY D x1 y1 m) t' % p =
            (t' * pellX D x1 y1 m ^ (t' - 1) * pellY D x1 y1 m) % p := by
          have := congrArg (· % p) hstep
          rwa [Nat.mod_mod_of_dvd _ h1d, Nat.mod_mod_of_dvd _ h1d] at this
        have hr : (t' * pellX D x1 y1 m ^ (t' - 1) * pellY D x1 y1 m) % p = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpm _)
        exact Nat.dvd_of_mod_eq_zero (by omega)
      have hymt'_pos : 0 < pellY D x1 y1 (m * t') := hYpos (m * t') hmt'pos
      let e' := padicVal p (pellY D x1 y1 (m * t'))
      have he'pos : 1 ≤ e' := by
        by_cases h0 : e' = 0
        · exfalso
          have hnd := padicPow_not_dvd_succ p (pellY D x1 y1 (m * t')) hp2 hymt'_pos
          dsimp [e'] at h0; rw [h0] at hnd; simp at hnd; exact hnd hpmt'
        · omega
      have hstep_p := (pell_mod_pow D (pellX D x1 y1 (m * t')) (pellY D x1 y1 (m * t')) p e'
        (padicPow_dvd p (pellY D x1 y1 (m * t')) hp2 hymt'_pos) p).2
      have hmul_p : pellY D x1 y1 (m * t) = pellY D (pellX D x1 y1 (m * t')) (pellY D x1 y1 (m * t')) p := by
        rw [ht', show m * (p * t') = (m * t') * p by grind]
        simp [pellY, pell_mul]
      have hxmt'_cop : ¬ (p ∣ pellX D x1 y1 (m * t')) := by
        intro hpx
        have hpeq' := pell_eq D x1 y1 h1 (m * t')
        have h1d : p ∣ 1 := by
          have hpx2 : p ∣ pellX D x1 y1 (m * t') * pellX D x1 y1 (m * t') := Nat.dvd_mul_right_of_dvd hpx _
          have hpy2 : p ∣ D * pellY D x1 y1 (m * t') * pellY D x1 y1 (m * t') := Nat.dvd_mul_left_of_dvd hpmt' _
          rw [hpeq'] at hpx2
          exact (Nat.dvd_add_right hpy2).mp hpx2
        exact not_dvd_one_of_prime hp h1d
      have hpow_cop : ¬ (p ∣ pellX D x1 y1 (m * t') ^ (p - 1)) := by
        intro hbad
        have haux : ∀ r, p ∣ pellX D x1 y1 (m * t') ^ r → p ∣ pellX D x1 y1 (m * t') := by
          intro r; induction r with
          | zero => intro h; exact False.elim (not_dvd_one_of_prime hp h)
          | succ r ihr => intro h; rw [Nat.pow_succ] at h; rcases euclid_prime hp h with h1 | h2; exact ihr h1; exact h2
        exact hxmt'_cop (haux (p - 1) hbad)
      have hdvd_succ : p ^ (e' + 1) ∣ pellY D x1 y1 (m * t) := by
        rw [hmul_p]
        have h3ge : p ^ (e' + 1) ∣ p ^ (3 * e') := Nat.pow_dvd_pow p (by omega)
        have hmod : pellY D (pellX D x1 y1 (m * t')) (pellY D x1 y1 (m * t')) p % p ^ (e' + 1) =
            (p * pellX D x1 y1 (m * t') ^ (p - 1) * pellY D x1 y1 (m * t')) % p ^ (e' + 1) := by
          have := congrArg (· % p ^ (e' + 1)) hstep_p
          rwa [Nat.mod_mod_of_dvd _ h3ge, Nat.mod_mod_of_dvd _ h3ge] at this
        have hr : p ^ (e' + 1) ∣ p * pellX D x1 y1 (m * t') ^ (p - 1) * pellY D x1 y1 (m * t') := by
          rw [Nat.pow_succ, Nat.mul_comm (p ^ e') p, Nat.mul_assoc]
          exact Nat.mul_dvd_mul_left p (Nat.dvd_mul_left_of_dvd (padicPow_dvd p (pellY D x1 y1 (m * t')) hp2 hymt'_pos) _)
        exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd hr)
      have hndvd_succ2 : ¬ (p ^ (e' + 2) ∣ pellY D x1 y1 (m * t)) := by
        intro hbad
        rw [hmul_p] at hbad
        have h3ge : p ^ (e' + 2) ∣ p ^ (3 * e') := Nat.pow_dvd_pow p (by omega)
        have hmod : pellY D (pellX D x1 y1 (m * t')) (pellY D x1 y1 (m * t')) p % p ^ (e' + 2) =
            (p * pellX D x1 y1 (m * t') ^ (p - 1) * pellY D x1 y1 (m * t')) % p ^ (e' + 2) := by
          have := congrArg (· % p ^ (e' + 2)) hstep_p
          rwa [Nat.mod_mod_of_dvd _ h3ge, Nat.mod_mod_of_dvd _ h3ge] at this
        have hterm : p ^ (e' + 2) ∣ p * pellX D x1 y1 (m * t') ^ (p - 1) * pellY D x1 y1 (m * t') :=
          Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hbad)
        rw [show e' + 2 = (e' + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc] at hterm
        have hterm2 : p ^ (e' + 1) ∣ pellX D x1 y1 (m * t') ^ (p - 1) * pellY D x1 y1 (m * t') :=
          (Nat.mul_dvd_mul_iff_left (by omega)).mp hterm
        rcases padicPow_dvd p (pellY D x1 y1 (m * t')) hp2 hymt'_pos with ⟨q0, hq0⟩
        rw [hq0, Nat.pow_succ, Nat.mul_left_comm] at hterm2
        dsimp only [padicPow, e'] at hterm2
        have hterm3 : p ∣ pellX D x1 y1 (m * t') ^ (p - 1) * q0 :=
          (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega))).mp hterm2
        rcases euclid_prime hp hterm3 with h1 | h2
        · exact hpow_cop h1
        · apply padicPow_not_dvd_succ p (pellY D x1 y1 (m * t')) hp2 hymt'_pos
          rcases h2 with ⟨q1, hq1⟩
          refine ⟨q1, ?_⟩
          conv => lhs; rw [hq0, hq1]
          dsimp only [padicPow]
          rw [Nat.pow_succ, Nat.mul_assoc]
      have hval_eq : padicVal p (pellY D x1 y1 (m * t)) = e' + 1 :=
        padicVal_eq_of_dvd_not_dvd hp2 hymt_pos hdvd_succ hndvd_succ2
      have ht_val : padicVal p t = padicVal p t' + 1 := by
        have hd1 : p ^ (padicVal p t' + 1) ∣ t := by
          rw [ht', Nat.pow_succ, Nat.mul_comm _ p]
          exact Nat.mul_dvd_mul_left p (padicPow_dvd p t' hp2 ht'pos)
        have hnd1 : ¬ (p ^ (padicVal p t' + 2) ∣ t) := by
          intro hbad
          rw [ht', show padicVal p t' + 2 = (padicVal p t' + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ p] at hbad
          exact padicPow_not_dvd_succ p t' hp2 ht'pos ((Nat.mul_dvd_mul_iff_left (by omega)).mp hbad)
        exact padicVal_eq_of_dvd_not_dvd hp2 ht hd1 hnd1
      have hih := ih t' ht'lt ht'pos
      dsimp only [padicPow] at hih ⊢
      rw [hval_eq, ht_val, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
      congr 1
    · let e := padicVal p (pellY D x1 y1 m)
      have hstep := (pell_mod_pow D (pellX D x1 y1 m) (pellY D x1 y1 m) p e
        (padicPow_dvd p (pellY D x1 y1 m) hp2 hym_pos) t).2
      have hmul_eq : pellY D x1 y1 (m * t) = pellY D (pellX D x1 y1 m) (pellY D x1 y1 m) t := by
        simp [pellY, pell_mul]
      have hdvd_e : p ^ e ∣ pellY D x1 y1 (m * t) := by
        rw [hmul_eq]
        have h3ge : p ^ e ∣ p ^ (3 * e) := Nat.pow_dvd_pow p (by omega)
        have hmod : pellY D (pellX D x1 y1 m) (pellY D x1 y1 m) t % p ^ e =
            (t * pellX D x1 y1 m ^ (t - 1) * pellY D x1 y1 m) % p ^ e := by
          have := congrArg (· % p ^ e) hstep
          rwa [Nat.mod_mod_of_dvd _ h3ge, Nat.mod_mod_of_dvd _ h3ge] at this
        exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (padicPow_dvd p (pellY D x1 y1 m) hp2 hym_pos) _))
      have hndvd_e1 : ¬ (p ^ (e + 1) ∣ pellY D x1 y1 (m * t)) := by
        intro hbad
        rw [hmul_eq] at hbad
        have h3ge : p ^ (e + 1) ∣ p ^ (3 * e) := Nat.pow_dvd_pow p (by omega)
        have hmod : pellY D (pellX D x1 y1 m) (pellY D x1 y1 m) t % p ^ (e + 1) =
            (t * pellX D x1 y1 m ^ (t - 1) * pellY D x1 y1 m) % p ^ (e + 1) := by
          have := congrArg (· % p ^ (e + 1)) hstep
          rwa [Nat.mod_mod_of_dvd _ h3ge, Nat.mod_mod_of_dvd _ h3ge] at this
        have hterm : p ^ (e + 1) ∣ t * pellX D x1 y1 m ^ (t - 1) * pellY D x1 y1 m :=
          Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hbad)
        rcases padicPow_dvd p (pellY D x1 y1 m) hp2 hym_pos with ⟨q0, hq0⟩
        rw [hq0, Nat.pow_succ, Nat.mul_left_comm] at hterm
        dsimp only [padicPow, e] at hterm
        have hterm2 : p ∣ t * pellX D x1 y1 m ^ (t - 1) * q0 :=
          (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega))).mp hterm
        rcases euclid_prime hp hterm2 with h1 | h2
        · rcases euclid_prime hp h1 with h1a | h1b
          · exact hpt h1a
          · have haux : ∀ r, p ∣ pellX D x1 y1 m ^ r → p ∣ pellX D x1 y1 m := by
              intro r; induction r with
              | zero => intro h; exact False.elim (not_dvd_one_of_prime hp h)
              | succ r ihr => intro h; rw [Nat.pow_succ] at h; rcases euclid_prime hp h with ha | hb; exact ihr ha; exact hb
            exact hxm_cop (haux (t - 1) h1b)
        · apply padicPow_not_dvd_succ p (pellY D x1 y1 m) hp2 hym_pos
          rcases h2 with ⟨q1, hq1⟩
          refine ⟨q1, ?_⟩
          conv => lhs; rw [hq0, hq1]
          dsimp only [padicPow]
          rw [Nat.pow_succ, Nat.mul_assoc]
      have hval_eq : padicVal p (pellY D x1 y1 (m * t)) = e :=
        padicVal_eq_of_dvd_not_dvd hp2 hymt_pos hdvd_e hndvd_e1
      have ht_val : padicVal p t = 0 :=
        padicVal_eq_of_dvd_not_dvd hp2 ht (Nat.one_dvd t) (by simpa using hpt)
      dsimp only [padicPow]
      rw [hval_eq, ht_val, Nat.pow_zero, Nat.mul_one]

private theorem pell_rank_dvd (D x1 y1 p m : Nat) (hp : IsPrime p)
    (h1 : x1 * x1 = D * y1 * y1 + 1) (hm : 0 < m) (hpm : p ∣ pellY D x1 y1 m)
    (hmin : (List.range m).all (fun r => r == 0 || pellY D x1 y1 r % p != 0) = true) :
    ∀ k : Nat, p ∣ pellY D x1 y1 k → m ∣ k := by
  intro k hpk
  let q := k / m
  let r := k % m
  have hkr : k = m * q + r := by dsimp [q, r]; exact (Nat.div_add_mod k m).symm
  have hrlt : r < m := Nat.mod_lt k hm
  by_cases hr0 : r = 0
  · exact ⟨q, by omega⟩
  · exfalso
    have hpmq : p ∣ pellY D x1 y1 (m * q) := by
      have hstep := (pell_mod_pow D (pellX D x1 y1 m) (pellY D x1 y1 m) p 1 (by simpa using hpm) q).2
      have hmul_eq : pellY D x1 y1 (m * q) = pellY D (pellX D x1 y1 m) (pellY D x1 y1 m) q := by
        simp [pellY, pell_mul]
      rw [hmul_eq]
      have h1d : p ∣ p ^ (3 * 1) := by
        have : p = p ^ 1 := (Nat.pow_one p).symm
        conv => lhs; rw [this]
        exact Nat.pow_dvd_pow p (by decide)
      have hmod : pellY D (pellX D x1 y1 m) (pellY D x1 y1 m) q % p =
          (q * pellX D x1 y1 m ^ (q - 1) * pellY D x1 y1 m) % p := by
        have := congrArg (· % p) hstep
        rwa [Nat.mod_mod_of_dvd _ h1d, Nat.mod_mod_of_dvd _ h1d] at this
      have hr : (q * pellX D x1 y1 m ^ (q - 1) * pellY D x1 y1 m) % p = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpm _)
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hadd : pellY D x1 y1 k = pellY D x1 y1 (m * q) * pellX D x1 y1 r + pellX D x1 y1 (m * q) * pellY D x1 y1 r := by
      rw [hkr]; simp [pellY, pell_add]
    rw [hadd] at hpk
    have h2 : p ∣ pellX D x1 y1 (m * q) * pellY D x1 y1 r :=
      (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd hpmq _)).mp hpk
    rcases euclid_prime hp h2 with hpx | hpr
    · have hpeq := pell_eq D x1 y1 h1 (m * q)
      have h1d : p ∣ 1 := by
        have ha : p ∣ pellX D x1 y1 (m * q) * pellX D x1 y1 (m * q) := Nat.dvd_mul_right_of_dvd hpx _
        have hb : p ∣ D * pellY D x1 y1 (m * q) * pellY D x1 y1 (m * q) := Nat.dvd_mul_left_of_dvd hpmq _
        rw [hpeq] at ha
        exact (Nat.dvd_add_right hb).mp ha
      exact not_dvd_one_of_prime hp h1d
    · have hchk := List.all_eq_true.mp hmin r (List.mem_range.mpr hrlt)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
      rcases hchk with h0 | hne
      · exact hr0 h0
      · exact hne (Nat.mod_eq_zero_of_dvd hpr)

private theorem padicPow_le_of_rank (D x1 y1 p m cap : Nat) (hp : IsPrime p)
    (h1 : x1 * x1 = D * y1 * y1 + 1) (hm : 0 < m) (hpm : p ∣ pellY D x1 y1 m)
    (hcap : padicPow p (pellY D x1 y1 m) = cap)
    (hmin : (List.range m).all (fun r => r == 0 || pellY D x1 y1 r % p != 0) = true)
    (hy1 : 1 ≤ y1) (hD : 2 ≤ D) (k : Nat) (hk : 0 < k) :
    padicPow p (pellY D x1 y1 k) ≤ cap * padicPow p k := by
  by_cases hpk : p ∣ pellY D x1 y1 k
  · rcases pell_rank_dvd D x1 y1 p m hp h1 hm hpm hmin k hpk with ⟨t, ht⟩
    have htpos : 0 < t := by
      cases t with
      | zero => omega
      | succ t => exact Nat.succ_pos t
    rw [ht, pell_padic_mul D x1 y1 m p hp h1 hm hpm hy1 hD t htpos, hcap]
    have htle : padicPow p t ≤ padicPow p (m * t) := by
      have hdvd : padicPow p t ∣ m * t := Nat.dvd_mul_left_of_dvd (padicPow_dvd p t hp.1 htpos) m
      have hle : padicVal p t ≤ padicVal p (m * t) := by
        by_cases hlt : padicVal p (m * t) < padicVal p t
        · exfalso
          exact padicPow_not_dvd_succ p (m * t) hp.1 (Nat.mul_pos hm htpos)
            (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd)
        · omega
      exact Nat.pow_le_pow_right (by have := hp.1; omega) hle
    exact Nat.mul_le_mul_left cap htle
  · have hz : padicVal p (pellY D x1 y1 k) = 0 := by
      have hypos : 0 < pellY D x1 y1 k := by
        have := pellY_growth D x1 y1 hD hy1 h1 k hk
        have hpow : 1 ≤ (x1 + 1) ^ (k - 1) := Nat.pow_pos (by omega)
        have := Nat.mul_le_mul hy1 hpow
        omega
      exact padicVal_eq_of_dvd_not_dvd hp.1 hypos (Nat.one_dvd _) (by simpa using hpk)
    have hcap_pos : 1 ≤ cap := by
      rw [← hcap]; exact Nat.pow_pos (by have := hp.1; omega)
    have hpk_pos : 1 ≤ padicPow p k := Nat.pow_pos (by have := hp.1; omega)
    dsimp only [padicPow] at hpk_pos ⊢
    rw [hz, Nat.pow_zero]
    exact Nat.mul_le_mul hcap_pos hpk_pos

private theorem smooth_eq_prod_padicPow : ∀ S : List Nat,
    (∀ p ∈ S, IsPrime p) → S.Nodup →
    ∀ m : Nat, IsSmooth S m → m = (S.map (fun p => padicPow p m)).foldl (· * ·) 1 := by
  have hfold : ∀ (l : List Nat) (acc : Nat), l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, Nat.one_mul]
      rw [ih (acc * x), ih x, Nat.mul_assoc]
  intro S
  induction S with
  | nil =>
    intro _ _ m hm
    simp only [List.map_nil, List.foldl_nil]
    by_cases h1 : m = 1
    · exact h1
    · exfalso
      have hm2 : 2 ≤ m := by have := hm.1; omega
      rcases exists_prime_dvd m hm2 with ⟨p, hp, hpm⟩
      cases hm.2 p hp hpm
  | cons p ps ih =>
    intro hpr hnd m hm
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_ps⟩
    have hp : IsPrime p := hpr p (List.mem_cons_self ..)
    have hpr_ps : ∀ q ∈ ps, IsPrime q := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    rcases padicPow_dvd p m hp.1 hm.1 with ⟨m', hm'⟩
    have hm'pos : 0 < m' := by
      cases m' with
      | zero => have := hm.1; omega
      | succ m' => exact Nat.succ_pos m'
    have hpm' : ¬ (p ∣ m') := by
      intro ⟨q, hq⟩
      apply padicPow_not_dvd_succ p m hp.1 hm.1
      dsimp only [padicPow] at hm'
      refine ⟨q, ?_⟩
      conv => lhs; rw [hm', hq]
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hsm' : IsSmooth ps m' := by
      refine ⟨hm'pos, fun q hq hqm' => ?_⟩
      have hqm : q ∣ m := by rw [hm']; exact Nat.dvd_mul_left_of_dvd hqm' _
      rcases List.mem_cons.mp (hm.2 q hq hqm) with rfl | hmem
      · contradiction
      · exact hmem
    have hmap_eq : ps.map (fun q => padicPow q m) = ps.map (fun q => padicPow q m') := by
      apply List.map_congr_left
      intro q hq
      have hqpr := hpr_ps q hq
      have hqne : q ≠ p := fun h => hnotmem (h ▸ hq)
      have hcop : ∀ r, ¬ (q ∣ p ^ r) := fun r hbad => hqne (prime_dvd_pow hqpr hp hbad)
      have hval : padicVal q m = padicVal q m' := by
        apply padicVal_eq_of_dvd_not_dvd hqpr.1 hm.1
        · rw [hm']; exact Nat.dvd_mul_left_of_dvd (padicPow_dvd q m' hqpr.1 hm'pos) _
        · intro hbad
          rw [hm'] at hbad
          have haux : ∀ k a b : Nat, ¬ (q ∣ a) → q ^ k ∣ a * b → q ^ k ∣ b := by
            intro k
            induction k with
            | zero => intro _ _ _ _; exact Nat.one_dvd _
            | succ k ihk =>
              intro a b hna hd
              have hq1 : q ∣ a * b := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left q _) hd
              rcases euclid_prime hqpr hq1 with hqa | ⟨b', hb'⟩
              · exfalso; exact hna hqa
              · rw [hb', Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (q ^ k) q] at hd
                have hd' : q ^ k ∣ a * b' := (Nat.mul_dvd_mul_iff_left (by have := hqpr.1; omega)).mp hd
                rw [hb', Nat.pow_succ, Nat.mul_comm (q ^ k) q]
                exact Nat.mul_dvd_mul_left q (ihk a b' hna hd')
          exact padicPow_not_dvd_succ q m' hqpr.1 hm'pos (haux _ (padicPow p m) m' (hcop _) hbad)
      dsimp only [padicPow]; rw [hval]
    simp only [List.map_cons, List.foldl_cons, Nat.one_mul]
    rw [hfold, hmap_eq, ← ih hpr_ps hnd_ps m' hsm']
    exact hm'

private theorem prod_padicPow_le : ∀ S : List Nat,
    (∀ p ∈ S, IsPrime p) → S.Nodup →
    ∀ k : Nat, 0 < k → (S.map (fun p => padicPow p k)).foldl (· * ·) 1 ∣ k := by
  have hfold : ∀ (l : List Nat) (acc : Nat), l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, Nat.one_mul]
      rw [ih (acc * x), ih x, Nat.mul_assoc]
  intro S
  induction S with
  | nil => intro _ _ k _; exact Nat.one_dvd k
  | cons p ps ih =>
    intro hpr hnd k hk
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_ps⟩
    have hp := hpr p (List.mem_cons_self ..)
    have hpr_ps : ∀ q ∈ ps, IsPrime q := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.foldl_cons, Nat.one_mul]
    rw [hfold]
    have hd1 : padicPow p k ∣ k := padicPow_dvd p k hp.1 hk
    have hd2 : (ps.map (fun q => padicPow q k)).foldl (· * ·) 1 ∣ k := ih hpr_ps hnd_ps k hk
    have hcop : Nat.gcd (padicPow p k) ((ps.map (fun q => padicPow q k)).foldl (· * ·) 1) = 1 := by
      by_cases h1 : Nat.gcd (padicPow p k) ((ps.map (fun q => padicPow q k)).foldl (· * ·) 1) = 1
      · exact h1
      · exfalso
        have hpos : 0 < Nat.gcd (padicPow p k) ((ps.map (fun q => padicPow q k)).foldl (· * ·) 1) :=
          Nat.gcd_pos_of_pos_left _ (Nat.pow_pos (by have := hp.1; omega))
        rcases exists_prime_dvd (Nat.gcd (padicPow p k) ((ps.map (fun q => padicPow q k)).foldl (· * ·) 1)) (by omega) with ⟨r, hr, hrd⟩
        have hrp : r = p := prime_dvd_pow hr hp (Nat.dvd_trans hrd (Nat.gcd_dvd_left ..))
        subst hrp
        have hrps : r ∣ (ps.map (fun q => padicPow q k)).foldl (· * ·) 1 := Nat.dvd_trans hrd (Nat.gcd_dvd_right ..)
        have haux : ∀ l : List Nat, (∀ q ∈ l, IsPrime q ∧ q ≠ r) → ¬ (r ∣ (l.map (fun q => padicPow q k)).foldl (· * ·) 1) := by
          intro l
          induction l with
          | nil => intro _ h; exact not_dvd_one_of_prime hr h
          | cons q qs ihq =>
            intro hq h
            simp only [List.map_cons, List.foldl_cons, Nat.one_mul] at h
            rw [hfold] at h
            rcases euclid_prime hr h with h1 | h2
            · exact (hq q (List.mem_cons_self ..)).2 (prime_dvd_pow hr (hq q (List.mem_cons_self ..)).1 h1).symm
            · exact ihq (fun x hx => hq x (List.mem_cons_of_mem _ hx)) h2
        exact haux ps (fun q hq => ⟨hpr_ps q hq, fun heq => hnotmem (heq ▸ hq)⟩) hrps
    rcases hd1 with ⟨u, hu⟩
    have hd2' : (ps.map (fun q => padicPow q k)).foldl (· * ·) 1 ∣ padicPow p k * u := by
      rw [← hu]; exact hd2
    have hbu : (ps.map (fun q => padicPow q k)).foldl (· * ·) 1 ∣ u := by
      have h1 : (ps.map (fun q => padicPow q k)).foldl (· * ·) 1 ∣
          Nat.gcd (padicPow p k * u) ((ps.map (fun q => padicPow q k)).foldl (· * ·) 1 * u) :=
        Nat.dvd_gcd hd2' (Nat.dvd_mul_right _ u)
      rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
      exact h1
    conv => rhs; rw [hu]
    exact Nat.mul_dvd_mul_left _ hbu

`

func formatNatList(vals []int64) string {
	parts := make([]string, len(vals))
	for i, v := range vals {
		parts[i] = fmt.Sprintf("%d", v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatBigList(vals []*big.Int) string {
	parts := make([]string, len(vals))
	for i, v := range vals {
		parts[i] = v.String()
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatFactorList(fs []primePower) string {
	parts := make([]string, len(fs))
	for i, f := range fs {
		parts[i] = fmt.Sprintf("(%d, %d)", f.Prime, f.Exp)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// renderLean emits an unconditional standalone Lean 4 completeness proof for a
// verified certificate. Fails closed if any discriminant exceeds the Lean
// kernel verification bounds.
func renderLean(cert *certificate, specSHA256 string) (string, error) {
	if err := verifyCertificate(cert); err != nil {
		return "", err
	}
	if len(cert.Primes) > maxLeanPrimes {
		return "", fmt.Errorf("prime count %d exceeds Lean emission cap %d", len(cert.Primes), maxLeanPrimes)
	}

	hasTwo := slices.Contains(cert.Primes, 2)
	plans := make([]*lteDiscPlan, len(cert.Discriminants))
	if hasTwo {
		for i, dc := range cert.Discriminants {
			plan, err := computeLTEDiscPlan(dc, cert.Primes, cert.CutoffK)
			if err != nil {
				return "", fmt.Errorf("Lean emission bound exceeded: %w", err)
			}
			plans[i] = plan
		}
	}

	theoremName := cert.ID + "_complete"

	var out strings.Builder
	fmt.Fprintf(&out, "-- Certificate ID: %s\n-- Input SHA-256: %s\n", cert.ID, specSHA256)
	out.WriteString(leanCorePrelude)

	fmt.Fprintf(&out, "def certPrimes : List Nat := %s\n", formatNatList(cert.Primes))
	fmt.Fprintf(&out, "def certCutoffK : Nat := %d\n", cert.CutoffK)
	fmt.Fprintf(&out, "def certSolutions : List Nat := %s\n\n", formatBigList(cert.Solutions))

	// Prove primality of each prime in S (small primes checked by decidable divisor scan).
	out.WriteString(`private def checkPrime (p : Nat) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d ≤ 1 || p % d != 0)

private theorem isPrime_of_checkPrime (p : Nat) (h : checkPrime p = true) : IsPrime p := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  refine ⟨h.1, fun d hd => ?_⟩
  by_cases h1 : d ≤ 1
  · rcases hd with ⟨k, hk⟩
    have : d ≠ 0 := by intro h0; subst h0; omega
    omega
  · by_cases hlt : d < p
    · exfalso
      rcases h.2 d (List.mem_range.mpr hlt) with hle | hne
      · omega
      · exact hne (Nat.mod_eq_zero_of_dvd hd)
    · have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
      omega

`)

	out.WriteString("private theorem certPrimes_all_prime : ∀ p ∈ certPrimes, IsPrime p := by\n")
	out.WriteString("  intro p hp\n  apply isPrime_of_checkPrime\n")
	out.WriteString("  have h : certPrimes.all checkPrime = true := by decide +kernel\n")
	out.WriteString("  exact List.all_eq_true.mp h p hp\n\n")

	out.WriteString("private theorem certPrimes_nodup : certPrimes.Nodup := by decide +kernel\n\n")

	// Soundness direction: every n in certSolutions satisfies n > 0 ∧ IsSmooth certPrimes (n * (n + 1)).
	if len(cert.Solutions) == 0 {
		out.WriteString("private theorem solutions_sound : ∀ n ∈ certSolutions, 0 < n ∧ IsSmooth certPrimes (n * (n + 1)) := by\n  intro n hn; cases hn\n\n")
	} else {
		// Collect one verified hit factorization per solution n.
		hitByN := make(map[string]lucasEntry, len(cert.Solutions))
		for _, dc := range cert.Discriminants {
			for _, le := range dc.Lucas {
				if le.Status == "hit" {
					hitByN[le.N.String()] = le
				}
			}
		}
		for idx, sol := range cert.Solutions {
			le := hitByN[sol.String()]
			merged := mergeFactorPowers(le.NFactors, le.NPlusFactors)
			fmt.Fprintf(&out, "private theorem sol_sound_%d : 0 < %s ∧ IsSmooth certPrimes (%s * (%s + 1)) := by\n",
				idx, sol, sol, sol)
			fmt.Fprintf(&out, "  refine ⟨by decide, ?_⟩\n")
			fmt.Fprintf(&out, "  have hprod : %s * (%s + 1) = prodFactors %s := by decide +kernel\n",
				sol, sol, formatFactorList(merged))
			out.WriteString("  rw [hprod]\n")
			fmt.Fprintf(&out, "  exact isSmooth_of_prodFactors certPrimes %s (fun x hx => by\n", formatFactorList(merged))
			out.WriteString("    have hmem : x.1 ∈ certPrimes := by\n")
			fmt.Fprintf(&out, "      have h : (%s).all (fun y => decide (y.1 ∈ certPrimes)) = true := by decide +kernel\n", formatFactorList(merged))
			out.WriteString("      exact of_decide_eq_true (List.all_eq_true.mp h x hx)\n")
			out.WriteString("    exact ⟨hmem, certPrimes_all_prime x.1 hmem⟩)\n\n")
		}
		out.WriteString("private theorem solutions_sound : ∀ n ∈ certSolutions, 0 < n ∧ IsSmooth certPrimes (n * (n + 1)) := by\n")
		out.WriteString("  intro n hn\n  simp only [certSolutions, List.mem_cons, List.not_mem_nil, or_false] at hn\n")
		if len(cert.Solutions) == 1 {
			out.WriteString("  subst hn; exact sol_sound_0\n\n")
		} else {
			out.WriteString("  rcases hn with ")
			names := make([]string, len(cert.Solutions))
			for i := range cert.Solutions {
				names[i] = fmt.Sprintf("rfl")
			}
			out.WriteString(strings.Join(names, " | ") + "\n")
			for i := range cert.Solutions {
				fmt.Fprintf(&out, "  · exact sol_sound_%d\n", i)
			}
			out.WriteString("\n")
		}
	}

	// Completeness direction.
	if !hasTwo {
		// If 2 is not in S, no positive n can have n*(n+1) S-smooth since 2 ∣ n*(n+1).
		out.WriteString(`private theorem solutions_complete : ∀ n : Nat, 0 < n → IsSmooth certPrimes (n * (n + 1)) → n ∈ certSolutions := by
  intro n _ hs
  exfalso
  have h2dvd : 2 ∣ n * (n + 1) := by
    by_cases hev : n % 2 = 0
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero hev) (n + 1)
    · have hodd : (n + 1) % 2 = 0 := by omega
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hodd) n
  have h2p : IsPrime 2 := isPrime_of_checkPrime 2 (by decide)
  have h2not : 2 ∉ certPrimes := by decide
  exact h2not (hs.2 2 h2p h2dvd)

`)
	} else {
		// Emit per-discriminant fundamentality, LTE tail cutoff, and finite branch elimination.
		for i, dc := range cert.Discriminants {
			plan := plans[i]
			emitDiscriminantTheorems(&out, i, dc, plan, cert.Primes, cert.CutoffK)
		}

		// Combine all 2^|S| - 1 discriminant branches via pell_d_partition.
		discVals := make([]*big.Int, len(cert.Discriminants))
		for i, dc := range cert.Discriminants {
			discVals[i] = dc.D
		}
		fmt.Fprintf(&out, "def certDiscriminants : List Nat := %s\n\n", formatBigList(discVals))
		out.WriteString(`private theorem subsetProds_in_discriminants (D : Nat) (hmem : D ∈ subsetProds certPrimes) (hne : D ≠ 1) :
    D ∈ certDiscriminants := by
  have hall : (subsetProds certPrimes).all (fun d => d == 1 || decide (d ∈ certDiscriminants)) = true := by decide +kernel
  have h := List.all_eq_true.mp hall D hmem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h1 | h2
  · exact absurd h1 hne
  · exact h2

private theorem solutions_complete : ∀ n : Nat, 0 < n → IsSmooth certPrimes (n * (n + 1)) → n ∈ certSolutions := by
  intro n hn hs
  rcases pell_d_partition certPrimes n hn hs with ⟨D, z, hDmem, hDne1, hz, hpeq, hsm2z⟩
  have h2S : 2 ∈ certPrimes := by decide
  have hysmooth : IsSmooth certPrimes (2 * z) := hsm2z h2S
  have hDlist : D ∈ certDiscriminants := subsetProds_in_discriminants D hDmem hDne1
  simp only [certDiscriminants, List.mem_cons, List.not_mem_nil, or_false] at hDlist
`)
		if len(cert.Discriminants) == 1 {
			out.WriteString("  subst hDlist\n  exact disc_branch_0 n z hz hpeq hs hysmooth\n\n")
		} else {
			rfls := make([]string, len(cert.Discriminants))
			for i := range cert.Discriminants {
				rfls[i] = "rfl"
			}
			out.WriteString("  rcases hDlist with " + strings.Join(rfls, " | ") + "\n")
			for i := range cert.Discriminants {
				fmt.Fprintf(&out, "  · exact disc_branch_%d n z hz hpeq hs hysmooth\n", i)
			}
			out.WriteString("\n")
		}
	}

	fmt.Fprintf(&out, "theorem %s : ∀ n : Nat, (0 < n ∧ IsSmooth certPrimes (n * (n + 1))) ↔ n ∈ certSolutions := by\n", theoremName)
	out.WriteString("  intro n\n  constructor\n  · rintro ⟨hn, hs⟩; exact solutions_complete n hn hs\n  · intro h; exact solutions_sound n h\n\n")
	out.WriteString("end PellCert\n")

	return out.String(), nil
}

func emitDiscriminantTheorems(out *strings.Builder, idx int, dc discriminantCert, plan *lteDiscPlan, primes []int64, cutoffK int) {
	dStr, x1Str, y1Str := dc.D.String(), dc.X1.String(), dc.Y1.String()

	// 1. Fundamental solution theorem via kernel-checked Nat.sqrt brackets.
	fmt.Fprintf(out, "private theorem disc_eq_%d : %s * %s = %s * %s * %s + 1 := by decide +kernel\n",
		idx, x1Str, x1Str, dStr, y1Str, y1Str)
	fmt.Fprintf(out, "private theorem disc_fund_%d : ∀ x y : Nat, 0 < y → x * x = %s * y * y + 1 → %s ≤ y :=\n",
		idx, dStr, y1Str)
	fmt.Fprintf(out, "  noSmallPell_sound %s %s (by decide +kernel)\n\n", dStr, y1Str)

	// 2. LTE exponential tail cutoff for k >= KBound.
	fmt.Fprintf(out, "private theorem disc_lte_tail_%d (k : Nat) (hk : %d ≤ k) : ¬ IsSmooth certPrimes (pellY %s %s %s k) := by\n",
		idx, plan.KBound, dStr, x1Str, y1Str)
	out.WriteString("  intro hs\n")
	fmt.Fprintf(out, "  have hk1 : 1 ≤ k := by omega\n")
	fmt.Fprintf(out, "  have hgrow := pellY_growth %s %s %s (by decide) (by decide) disc_eq_%d k hk1\n",
		dStr, x1Str, y1Str, idx)
	fmt.Fprintf(out, "  have hexp := exp_beats_linear %s (%s + 1) %s %d (by decide) (by decide) (by decide +kernel) k hk\n",
		y1Str, x1Str, plan.CapC.String(), plan.KBound)
	// Bound each prime's padicPow(p, pellY k) <= C_p * padicPow(p, k).
	for j, pi := range plan.Primes {
		fmt.Fprintf(out, "  have hp_%d : padicPow %d (pellY %s %s %s k) ≤ %s * padicPow %d k :=\n",
			j, pi.Prime, dStr, x1Str, y1Str, pi.Cap.String(), pi.Prime)
		fmt.Fprintf(out, "    padicPow_le_of_rank %s %s %s %d %d %s (isPrime_of_checkPrime %d (by decide +kernel)) disc_eq_%d (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) k hk1\n",
			dStr, x1Str, y1Str, pi.Prime, pi.Rank, pi.Cap.String(), pi.Prime, idx)
	}
	// Combine product of padicPow bounds <= CapC * k.
	out.WriteString("  have heq_y := smooth_eq_prod_padicPow certPrimes certPrimes_all_prime certPrimes_nodup _ hs\n")
	out.WriteString("  have hdvd_k := prod_padicPow_le certPrimes certPrimes_all_prime certPrimes_nodup k hk1\n")
	out.WriteString("  have hle_k : (certPrimes.map (fun p => padicPow p k)).foldl (· * ·) 1 ≤ k := Nat.le_of_dvd hk1 hdvd_k\n")
	// Unfold foldl on certPrimes and multiply the hp_j inequalities.
	out.WriteString("  simp only [certPrimes, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.one_mul] at heq_y hle_k\n")
	emitProductBound(out, dStr, x1Str, y1Str, plan)
	out.WriteString("  omega\n\n")

	// 3. Full Lehmer tail cutoff: ∀ k, cutoffK < k → ¬ IsSmooth certPrimes (pellY D x1 y1 k).
	fmt.Fprintf(out, "private theorem disc_tail_%d (k : Nat) (hk : %d < k) : ¬ IsSmooth certPrimes (pellY %s %s %s k) := by\n",
		idx, cutoffK, dStr, x1Str, y1Str)
	if len(plan.Gaps) == 0 {
		fmt.Fprintf(out, "  exact disc_lte_tail_%d k (by omega)\n\n", idx)
	} else {
		fmt.Fprintf(out, "  by_cases hbig : %d ≤ k\n", plan.KBound)
		fmt.Fprintf(out, "  · exact disc_lte_tail_%d k hbig\n", idx)
		out.WriteString("  · ")
		for gi, gap := range plan.Gaps {
			if gi > 0 {
				out.WriteString("    ")
			}
			fmt.Fprintf(out, "have hcase_%d : k = %d ∨ %d < k := by omega\n", gi, gap.K, gap.K)
			fmt.Fprintf(out, "    rcases hcase_%d with rfl | hk\n", gi)
			fmt.Fprintf(out, "    · exact not_isSmooth_of_cofactor certPrimes (pellY %s %s %s %d) %s %s (by decide +kernel) (by decide) (by decide +kernel)\n",
				dStr, x1Str, y1Str, gap.K, gap.M.String(), gap.Rem.String())
		}
		out.WriteString("    omega\n\n")
	}

	// 4. Branch completeness theorem for D: every smooth (n, n+1) in branch D is in certSolutions.
	hasRejected := false
	for _, le := range dc.Lucas {
		if le.Status == "rejected" {
			hasRejected = true
			break
		}
	}
	hsBinder := "_hs"
	if hasRejected {
		hsBinder = "hs"
	}
	fmt.Fprintf(out, "private theorem disc_branch_%d (n z : Nat) (hz : 0 < z)\n", idx)
	fmt.Fprintf(out, "    (hpeq : (2 * n + 1) * (2 * n + 1) = %s * (2 * z) * (2 * z) + 1)\n", dStr)
	fmt.Fprintf(out, "    (%s : IsSmooth certPrimes (n * (n + 1))) (hys : IsSmooth certPrimes (2 * z)) : n ∈ certSolutions := by\n", hsBinder)
	fmt.Fprintf(out, "  rcases pell_descent %s %s %s (by decide) disc_eq_%d disc_fund_%d (2 * z) (2 * n + 1) (by omega) hpeq with ⟨k, hkpos, hkx, hky⟩\n",
		dStr, x1Str, y1Str, idx, idx)
	fmt.Fprintf(out, "  have hkle : k ≤ %d := by\n", cutoffK)
	fmt.Fprintf(out, "    by_cases hgt : %d < k\n", cutoffK)
	fmt.Fprintf(out, "    · exact False.elim (disc_tail_%d k hgt (hky ▸ hys))\n", idx)
	out.WriteString("    · omega\n")
	// Finite case split for k = 1 .. cutoffK.
	for _, le := range dc.Lucas {
		fmt.Fprintf(out, "  by_cases hk_%d : k = %d\n", le.K, le.K)
		fmt.Fprintf(out, "  · subst hk_%d\n", le.K)
		switch le.Status {
		case "even_x":
			fmt.Fprintf(out, "    have hev : pellX %s %s %s %d %% 2 = 0 := by decide +kernel\n", dStr, x1Str, y1Str, le.K)
			out.WriteString("    omega\n")
		case "hit":
			fmt.Fprintf(out, "    have hxv : pellX %s %s %s %d = %s := by decide +kernel\n", dStr, x1Str, y1Str, le.K, le.X.String())
			fmt.Fprintf(out, "    have hnv : n = %s := by omega\n", le.N.String())
			out.WriteString("    rw [hnv]; decide +kernel\n")
		case "rejected":
			fmt.Fprintf(out, "    have hxv : pellX %s %s %s %d = %s := by decide +kernel\n", dStr, x1Str, y1Str, le.K, le.X.String())
			fmt.Fprintf(out, "    have hnv : n = %s := by omega\n", le.N.String())
			out.WriteString("    rw [hnv] at hs\n")
			// Use cofactor witness on n*(n+1) so even large witness primes never trigger a large divisor scan in Lean.
			nn1 := new(big.Int).Mul(le.N, new(big.Int).Add(le.N, bigOne))
			_, rem := factorSmooth(nn1, primes)
			mPart := new(big.Int).Quo(nn1, rem)
			fmt.Fprintf(out, "    exact absurd hs (not_isSmooth_of_cofactor certPrimes (%s * (%s + 1)) %s %s (by decide +kernel) (by decide) (by decide +kernel))\n",
				le.N.String(), le.N.String(), mPart.String(), rem.String())
		}
	}
	out.WriteString("  omega\n\n")
}

// emitProductBound emits a step-by-step Nat.mul_le_mul chain proving
// pellY(D, x1, y1, k) <= CapC * k from heq_y, hle_k, and hp_0 .. hp_{n-1}.
func emitProductBound(out *strings.Builder, dStr, x1Str, y1Str string, plan *lteDiscPlan) {
	n := len(plan.Primes)
	capCStr := plan.CapC.String()
	if n == 1 {
		fmt.Fprintf(out, "  have hprod_le : pellY %s %s %s k ≤ %s * k := by\n", dStr, x1Str, y1Str, capCStr)
		out.WriteString("    rw [heq_y]\n    exact Nat.le_trans hp_0 (Nat.mul_le_mul_left _ hle_k)\n")
		return
	}
	out.WriteString("  have hacc_0 := hp_0\n")
	for j := 1; j < n; j++ {
		fmt.Fprintf(out, "  have hacc_%d := Nat.mul_le_mul hacc_%d hp_%d\n", j, j-1, j)
	}
	capTerms := make([]string, n)
	kTerms := make([]string, n)
	for j, pi := range plan.Primes {
		capTerms[j] = pi.Cap.String()
		kTerms[j] = fmt.Sprintf("padicPow %d k", pi.Prime)
	}
	capExpr := strings.Join(capTerms, " * ")
	kExpr := strings.Join(kTerms, " * ")
	fmt.Fprintf(out, "  have hcap_eq : %s = %s := by decide +kernel\n", capExpr, capCStr)
	fmt.Fprintf(out, "  have hprod_le : pellY %s %s %s k ≤ %s * k := by\n", dStr, x1Str, y1Str, capCStr)
	out.WriteString("    rw [heq_y]\n")
	fmt.Fprintf(out, "    have hrearr : (%s) * (%s) = %s * (%s) := by\n", capExpr, kExpr, capCStr, kExpr)
	out.WriteString("      rw [hcap_eq]\n")
	fmt.Fprintf(out, "    have hstep : pellY %s %s %s k ≤ %s * (%s) := by\n", dStr, x1Str, y1Str, capCStr, kExpr)
	out.WriteString("      rw [heq_y, ← hrearr]\n")
	fmt.Fprintf(out, "      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hacc_%d\n", n-1)
	out.WriteString("    rw [← heq_y]\n")
	fmt.Fprintf(out, "    exact Nat.le_trans hstep (Nat.mul_le_mul_left %s hle_k)\n", capCStr)
}

func mergeFactorPowers(a, b []primePower) []primePower {
	m := make(map[int64]int, len(a)+len(b))
	for _, f := range a {
		m[f.Prime] += f.Exp
	}
	for _, f := range b {
		m[f.Prime] += f.Exp
	}
	out := make([]primePower, 0, len(m))
	for p, e := range m {
		out = append(out, primePower{Prime: p, Exp: e})
	}
	slices.SortFunc(out, func(x, y primePower) int {
		if x.Prime < y.Prime {
			return -1
		}
		if x.Prime > y.Prime {
			return 1
		}
		return 0
	})
	return out
}
