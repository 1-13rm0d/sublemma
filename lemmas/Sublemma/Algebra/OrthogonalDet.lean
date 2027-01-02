module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Sublemma.Algebra.OrthogonalDet

/-- Over any commutative ring `R` and finite index type `n`, an orthogonal matrix
(`Mᵀ * M = 1`) satisfies `(det M)² = 1`, so `c * det M = 1` is impossible whenever `c² ≠ 1`. -/
theorem orthogonal_det_scaled_ne_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (c : R) (orth : M.transpose * M = 1) (hc : c ^ 2 ≠ 1) :
    c * M.det ≠ 1 := by
  intro hvol
  have hdet : M.det * M.det = 1 := by
    have h := congrArg Matrix.det orth
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  have hsq : c ^ 2 = 1 := by
    calc c ^ 2 = c ^ 2 * (M.det * M.det) := by rw [hdet, mul_one]
      _ = (c * M.det) * (c * M.det) := by ring
      _ = 1 := by rw [hvol, one_mul]
  exact hc hsq

end Sublemma.Algebra.OrthogonalDet
