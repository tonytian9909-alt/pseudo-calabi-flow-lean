module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # Mixed variations in a fixed diagonal frame

The two orders of multiplication by A and its adjoint give the row
and column squares of A. No symmetry of A or diagonalization of the
matrix curve away from the base point is used.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix Finset
open scoped Matrix.Norms.Operator

variable {ι : Type*} [DecidableEq ι]

/-- Complex diagonal matrix with real diagonal. -/
def weights (w : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (w i : ℂ))

variable [Fintype ι]

theorem weights_inv {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (weights a)⁻¹ = weights (fun i => (a i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  simp only [weights, diagonal_mul_diagonal, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ha _).ne', Complex.ofReal_one, diagonal_one]

theorem det_slitPlane {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    (weights a).det ∈ Complex.slitPlane := by
  rw [weights, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_mem_slitPlane]
  exact prod_pos fun i _ => ha i

private theorem weights_mul_re (w : ι → ℝ) (A : Matrix ι ι ℂ) (i : ι) :
    ((weights w * A) i i).re = w i * (A i i).re := by
  simp [weights, diagonal_mul, Complex.mul_re]

private theorem mul_weights_re (w : ι → ℝ) (A : Matrix ι ι ℂ) (i : ι) :
    ((A * weights w) i i).re = (A i i).re * w i := by
  simp [weights, mul_diagonal, Complex.mul_re]

/-- A weighted Hermitian square contributes the norm squares of one row. -/
theorem weighted_row_sq (w : ι → ℝ) (A : Matrix ι ι ℂ) (i : ι) :
    ((weights w * A * weights w * Aᴴ) i i).re =
      w i * ∑ j, w j * ‖A i j‖^2 := by
  rw [Matrix.mul_assoc (weights w) A, Matrix.mul_assoc (weights w), weights_mul_re,
    Matrix.mul_apply, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [weights, mul_diagonal, conjTranspose_apply, Complex.star_def, mul_comm (A i j),
    mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real diagonal entries of the mixed derivative of the inverse. -/
theorem mixed_inv_diag (w : ι → ℝ) (A H : Matrix ι ι ℂ) (i : ι) :
    ((weights w * A * weights w * Aᴴ * weights w +
        weights w * Aᴴ * weights w * A * weights w - weights w * H * weights w) i i).re =
      -w i^2 * (H i i).re + ∑ j, w i^2 * w j * (‖A i j‖^2 + ‖A j i‖^2) := by
  have col := weighted_row_sq w Aᴴ i
  simp only [conjTranspose_conjTranspose, conjTranspose_apply, norm_star] at col
  simp only [Matrix.sub_apply, Matrix.add_apply, Complex.sub_re, Complex.add_re, mul_weights_re,
    weighted_row_sq, col, weights_mul_re]
  simp only [mul_add, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

/-- Real part of the trace in the mixed derivative of the log determinant. -/
theorem mixed_logdet_diag (w : ι → ℝ) (A H : Matrix ι ι ℂ) :
    (weights w * H - weights w * A * weights w * Aᴴ).trace.re =
      ∑ k, w k * ((H k k).re - ∑ j, w j * ‖A k j‖^2) := by
  simp only [Matrix.trace, diag_apply, Complex.re_sum, Matrix.sub_apply, Complex.sub_re,
    weights_mul_re, weighted_row_sq, mul_sub]

end Kahler.MatrixCalculus
