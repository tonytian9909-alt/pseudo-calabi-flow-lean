module

public import Kahler.FundamentalForm
import Kahler.ComplexJacobian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-! # Factoring a semipositive fundamental form through the standard form

For row vectors the Gram decomposition A = B Bᴴ acts on vectors by
right multiplication by B. Its real Jacobian is det A, including for
singular A. This records the orientation as well as the density.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open Matrix MatrixCalculus
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

theorem fundamental_factor {A : Matrix ι ι ℂ} (h : A.PosSemidef) :
    ∃ L : W →ₗ[ℝ] W, L.det = A.det.re ∧ ∀ v w, fundamental A ![v,w] =
      2 * ∑ i, ((L v i).re * (L w i).im - (L w i).re * (L v i).im) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.nonneg
  change A = B * Bᴴ at hB
  refine ⟨Bᵀ.mulVecLin.restrictScalars ℝ, ?_, ?_⟩
  · have gram : A = B * 1 * Bᴴ := by rwa [Matrix.mul_one]
    rw [det_restrictScalars, Matrix.det_mulVecLin, det_transpose, Complex.normSq_eq_norm_sq,
      gram, det_congruence, det_one, mul_one, Complex.ofReal_re]
  · intro v w
    rw [fundamental_apply_dot h.isHermitian, hB, ← mulVec_mulVec, dotProduct_mulVec,
      ← star_vecMul]
    simp only [LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_transpose,
      dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_im, Complex.conj_re, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Kahler.ComplexCoordinates
