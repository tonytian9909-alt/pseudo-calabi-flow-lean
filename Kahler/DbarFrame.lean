module

public import Kahler.SpeedDual
import Kahler.SimultaneousFrame
import Kahler.CofactorChange

/-! # Norms of top forms in a unitary frame

The columns of `e` are tangent vectors, so the row Jacobian for
holomorphic covectors is `eᵀ`. Evaluation on the holomorphic top
degree contributes the determinant, and the additional antiholomorphic
slot conjugates the entries of the frame.
-/

@[expose] public section
namespace Kahler.MatrixCalculus
open Matrix
open scoped ComplexOrder ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A e : Matrix ι ι ℂ}

theorem exists_dbar_frame (h : A.PosDef) :
    ∃ e : Matrix ι ι ℂ, eᵀ * A * e.map star = 1 := by
  obtain ⟨B,_,hb⟩ := normalizing_frame h
  exact ⟨Bᵀ, by rw [transpose_transpose]; exact hb⟩

variable (frame : eᵀ * A * e.map star = 1)
include frame

/-- Squared norm of the coordinate holomorphic volume form. -/
theorem dbar_frame_det : ‖e.det‖ ^ 2 = (A⁻¹).det.re := by
  have h : eᵀ * A * eᵀᴴ = 1 := frame
  rw [← inv_congruence (unit_of_normalized h) A, h, inv_one, mul_one,
    det_mul, det_conjTranspose, det_transpose, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Squared norm of a (0,1)-covector. The conjugate belongs on the
frame entries, while the given coefficients `p` remain unchanged. -/
theorem dbarSquare_frame (p : ι → ℂ) :
    (∑ j, ‖∑ i, star (e i j) * p i‖ ^ 2) = dbarSquare A p := by
  have h : eᵀ * A * eᵀᴴ = 1 := frame
  have eq := MixedGradient.norm_change (v := star p) (unit_of_normalized h) h.symm rfl
  rw [inv_one, mul_one, MixedGradient.trace_tensor] at eq
  rw [dbarSquare, ← eq, Complex.ofReal_re, MixedGradient.mass]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.norm_conj (∑ i, star (e i j) * p i)]
  simp [mulVec, dotProduct]

/-- For an (n,1)-form the two evaluations contribute independent factors. -/
theorem dbar_frame_norm (p : ι → ℂ) :
    ‖e.det‖ ^ 2 * (∑ j, ‖∑ i, star (e i j) * p i‖ ^ 2) =
      (A⁻¹).det.re * dbarSquare A p := by
  rw [dbar_frame_det frame, dbarSquare_frame frame]

theorem dbar_frame_det_apply (g : ℂ) :
    ‖e.det * g‖ ^ 2 = (A⁻¹).det.re * ‖g‖ ^ 2 := by
  rw [norm_mul, mul_pow, dbar_frame_det frame]

theorem dbar_frame_norm_apply (p : ι → ℂ) :
    (∑ j, ‖e.det * (∑ i, star (e i j) * p i)‖ ^ 2) =
      (A⁻¹).det.re * dbarSquare A p := by
  simp only [norm_mul, mul_pow, ← Finset.mul_sum]
  exact dbar_frame_norm frame p

end Kahler.MatrixCalculus
