module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Submonoid.Basic

@[expose] public section

namespace Sublemma.NumberTheory.IntervalSemigroup

/-- If an additive submonoid `S` of `ℕ` contains every integer in `[a, b]` (`a ≤ b`), then for
every `k ≥ 1` it contains every integer in `[k * a, k * b]`. -/
theorem mem_mul_interval {S : AddSubmonoid ℕ} {a b : ℕ} (hab : a ≤ b)
    (hgen : ∀ n, a ≤ n → n ≤ b → n ∈ S) :
    ∀ k ≥ 1, ∀ n, k * a ≤ n → n ≤ k * b → n ∈ S := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro n hlo hhi
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hgen n (by simpa using hlo) (by simpa using hhi)
    · rw [Nat.succ_mul] at hlo hhi
      by_cases hsplit : n ≤ k * b + a
      · have h1 : k * a ≤ n - a := by omega
        have h2 : n - a ≤ k * b := by omega
        have hmem : n - a ∈ S := ih hkpos (n - a) h1 h2
        have ha : a ∈ S := hgen a le_rfl hab
        have heq : (n - a) + a = n := by omega
        rw [← heq]
        exact S.add_mem hmem ha
      · have hrem_lo : a ≤ n - k * b := by omega
        have hrem_hi : n - k * b ≤ b := by omega
        have hkb : k * b ∈ S := ih hkpos (k * b) (Nat.mul_le_mul_left k hab) le_rfl
        have hrem : n - k * b ∈ S := hgen (n - k * b) hrem_lo hrem_hi
        have heq : k * b + (n - k * b) = n := by omega
        rw [← heq]
        exact S.add_mem hkb hrem

/-- Frobenius threshold for an interval-generated additive submonoid of `ℕ`: if `S` contains
`[a, b]` with `0 < a < b` and `k ≥ 1` satisfies `a ≤ k * (b - a) + 1`, then `S` contains every
integer `n ≥ k * a`. -/
theorem mem_of_ge_frobenius {S : AddSubmonoid ℕ} {a b k : ℕ}
    (ha : 0 < a) (hab : a < b) (hk : 1 ≤ k) (hoverlap : a ≤ k * (b - a) + 1)
    (hgen : ∀ n, a ≤ n → n ≤ b → n ∈ S) :
    ∀ n, k * a ≤ n → n ∈ S := by
  have hcover : ∀ m ≥ k, ∀ n, m * a ≤ n → n ≤ m * b → n ∈ S :=
    fun m hm => mem_mul_interval hab.le hgen m (le_trans hk hm)
  intro n hn
  have hdiv_ge : k ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr hn
  have hlo : (n / a) * a ≤ n := Nat.div_mul_le_self n a
  have hlt : n < (n / a) * a + a := by
    have h := Nat.lt_div_mul_add ha (a := n)
    omega
  have hgap : (n / a) * a + a ≤ (n / a) * b + 1 := by
    have hmul : k * (b - a) ≤ (n / a) * (b - a) := Nat.mul_le_mul_right (b - a) hdiv_ge
    have hdist : (n / a) * (b - a) = (n / a) * b - (n / a) * a := Nat.mul_sub_left_distrib _ _ _
    have hle : (n / a) * a ≤ (n / a) * b := Nat.mul_le_mul_left _ hab.le
    omega
  have hhi : n ≤ (n / a) * b := by omega
  exact hcover (n / a) hdiv_ge n hlo hhi

end Sublemma.NumberTheory.IntervalSemigroup
