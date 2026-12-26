module

public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace Sublemma.NumberTheory

/-- A modulus chosen from the non-unit divisors of `M` divides `M`. -/
lemma divisor_of_mem {M d : ℕ} (hd : d ∈ M.divisors.erase 1) : d ∣ M :=
  Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2

/-- Every integer has a representative in `Fin M` modulo a positive `M`. -/
lemma representative {M : ℕ} (hM : 0 < M) (z : ℤ) :
    ∃ x : Fin M, (M : ℤ) ∣ z - (x.val : ℤ) := by
  have hpos : (0 : ℤ) < M := by exact_mod_cast hM
  have hnonneg := Int.emod_nonneg z hpos.ne'
  refine ⟨⟨(z % M).toNat, (Int.toNat_lt hnonneg).mpr (Int.emod_lt_of_pos z hpos)⟩, ?_⟩
  simpa only [Int.toNat_of_nonneg hnonneg] using
    (Int.dvd_self_sub_emod (x := z) (m := (M : ℤ)))

/-- A residue class modulo a divisor of `M` covers every integer whose
representative modulo `M` it covers. -/
lemma lift_cover {M d : ℕ} {z r : ℤ} {x : Fin M}
    (hz : (M : ℤ) ∣ z - (x.val : ℤ)) (hd : d ∣ M)
    (hx : (d : ℤ) ∣ (x.val : ℤ) - r) : (d : ℤ) ∣ z - r := by
  simpa only [sub_add_sub_cancel] using
    dvd_add ((Int.natCast_dvd_natCast.mpr hd).trans hz) hx

end Sublemma.NumberTheory
