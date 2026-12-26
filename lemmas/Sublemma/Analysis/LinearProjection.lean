module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Sublemma.Analysis.LinearProjection

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Drop the last coordinate of a Euclidean vector. -/
noncomputable def proj (x : EuclideanSpace 𝕜 (Fin (n + 1))) : EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 (fun i => x i.castSucc)

/-- Append a zero coordinate to a Euclidean vector. -/
noncomputable def lift (v : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace 𝕜 (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i => v i) 0)

theorem proj_lip : LipschitzWith 1 (proj (𝕜 := 𝕜) (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

@[simp] theorem norm_lift (v : EuclideanSpace 𝕜 (Fin n)) : ‖lift v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [lift]

@[simp] theorem proj_lift (v : EuclideanSpace 𝕜 (Fin n)) : proj (lift v) = v := by
  ext i
  simp [proj, lift]

theorem proj_add (x y : EuclideanSpace 𝕜 (Fin (n + 1))) : proj (x + y) = proj x + proj y :=
  rfl

end Sublemma.Analysis.LinearProjection
