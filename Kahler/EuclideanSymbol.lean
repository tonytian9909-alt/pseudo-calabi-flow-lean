module

public import Kahler.EuclideanMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! # The sign of the real principal part at a spatial maximum

Rank-one ellipticity yields positivity of the symmetrized coefficient
matrix. Its Gram decomposition then tests the Hessian on real vectors.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder
open Matrix
open scoped MatrixOrder

variable {d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin d)

/-- Nonnegative rank-one tests suffice. No continuity in the base
point or strictly positive lower ellipticity bound is used. -/
theorem matrixCoeff_posSemidef {L : Hess W →L[ℝ] ℝ}
    (pos : ∀ ξ : W →L[ℝ] ℝ, 0 ≤ L (ξ.smulRight ξ)) :
    (Matrix.of (matrixCoeff L)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    rw [conjTranspose_apply, star_trivial]
    exact matrixCoeff_symm L j i
  have h := matrixCoeff_elliptic (A := L) (c := 0)
    (fun ξ => by rw [zero_mul]; exact pos ξ) (WithLp.toLp 2 v)
  rw [zero_mul] at h
  simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial, of_apply, Finset.mul_sum,
    WithLp.ofLp_toLp, mul_assoc, mul_left_comm, mul_comm] using h

/-- Contracting with a positive semidefinite matrix is a sum of
directional tests, including when the matrix is singular. -/
theorem contraction_nonpos {M : Matrix (Fin d) (Fin d) ℝ} (hm : M.PosSemidef)
    (H : Hess W) (neg : ∀ v, H v v ≤ 0) :
    ∑ i, ∑ j, M i j * H (axis i) (axis j) ≤ 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  have row (k : Fin d) : ∑ i, ∑ j, R k i * R k j * H (axis i) (axis j) ≤ 0 := by
    have h := neg (WithLp.toLp 2 (R k))
    rw [hess_eq_sum H] at h
    simpa only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, coordTensor_apply,
      WithLp.ofLp_toLp, mul_assoc, mul_left_comm, mul_comm] using h
  rw [hR]
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ k, ∑ j, R k i * R k j * H (axis i) (axis j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_nonpos fun k _ => row k

theorem Uniform.nonpos {A : W → Hess W →L[ℝ] ℝ} {β : ℝ} (ha : Uniform β A)
    (x : W) (H : Hess W) (hs : ∀ a b, H a b = H b a) (neg : ∀ v, H v v ≤ 0) :
    A x H ≤ 0 := by
  obtain ⟨c, hc, lower⟩ := ha.1
  have pos (ξ : W →L[ℝ] ℝ) : 0 ≤ A x (ξ.smulRight ξ) :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (lower x ξ)
  rw [apply_eq_matrixCoeff _ _ hs]
  exact contraction_nonpos (matrixCoeff_posSemidef pos) H neg

end Kahler.Schauder
