module

public import Kahler.EvolvingGradient

/-! # Relative trace of a variable form along a metric variation

The matrix acts on the left. Neither the derivative nor the exact
two-point difference formula needs diagonal coordinates.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B D E : Matrix ι ι ℂ} {g h : ℝ → Matrix ι ι ℂ} {t : ℝ}

/-- Real part of the trace after raising one index. -/
def relativeReal (A D : Matrix ι ι ℂ) : ℝ := (A⁻¹ * D).trace.re

/-- The contraction of two forms using two copies of the inverse metric. -/
def relativePair (A D E : Matrix ι ι ℂ) : ℝ := (A⁻¹ * D * A⁻¹ * E).trace.re

theorem relativeReal_sub (A D E : Matrix ι ι ℂ) :
    relativeReal A (D - E) = relativeReal A D - relativeReal A E := by
  rw [relativeReal, mul_sub, trace_sub, Complex.sub_re]
  rfl

theorem relativePair_sub (A D E H : Matrix ι ι ℂ) :
    relativePair A D (E - H) = relativePair A D E - relativePair A D H := by
  rw [relativePair, mul_sub, trace_sub, Complex.sub_re]
  rfl

/-- Jacobi's formula for the real log-determinant on a curve. -/
theorem real_log_det_deriv (dg : HasDerivAt g D t) (hu : (g t).det ∈ Complex.slitPlane) :
    HasDerivAt (fun s => (Complex.log (g s).det).re) (relativeReal (g t) D) t := by
  have h := (det_hasDerivAt dg (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero hu))).clog_real hu
  rw [mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero hu)] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem relativeReal_deriv (dg : HasDerivAt g D t) (dh : HasDerivAt h E t)
    (hu : IsUnit (g t).det) :
    HasDerivAt (fun s => relativeReal (g s) (h s))
      (relativeReal (g t) E - relativePair (g t) D (h t)) t := by
  have z := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (trace_hasDerivAt ((inverse_hasDerivAt dg hu).mul dh))
  rw [neg_mul, neg_add_eq_sub, trace_sub] at z
  exact z

theorem inv_difference (ha : IsUnit A.det) (hb : IsUnit B.det) :
    A⁻¹ - B⁻¹ = -(A⁻¹ * (A-B) * B⁻¹) := by
  have hu : IsUnit A ↔ IsUnit B :=
    iff_of_true ((isUnit_iff_isUnit_det _).mpr ha) ((isUnit_iff_isUnit_det _).mpr hb)
  rw [Matrix.inv_sub_inv hu, ← neg_sub A B, mul_neg, neg_mul]

/-- The resolvent identity gives exact endpoint coefficients without
integrating inverses along a segment. -/
theorem relativeReal_change (ha : IsUnit A.det) (hb : IsUnit B.det) (T : Matrix ι ι ℂ) :
    relativeReal A T - relativeReal B T = -(A⁻¹ * (A-B) * B⁻¹ * T).trace.re := by
  unfold relativeReal
  rw [← Complex.sub_re, ← trace_sub, ← sub_mul, inv_difference ha hb, neg_mul, trace_neg,
    Complex.neg_re]

/-- Exact second-order remainder of the inverse. -/
theorem inverse_remainder (ha : IsUnit A.det) (hb : IsUnit B.det) :
    A⁻¹ - B⁻¹ + B⁻¹ * (A-B) * B⁻¹ = A⁻¹ * (A-B) * B⁻¹ * (A-B) * B⁻¹ := by
  calc
    _ = -(A⁻¹ - B⁻¹) * (A-B) * B⁻¹ := by
      rw [neg_sub, sub_mul, sub_mul, inv_difference ha hb, neg_add_eq_sub]
    _ = _ := by rw [inv_difference ha hb, neg_neg]

theorem abs_real_trace (A : Matrix ι ι ℂ) :
    |A.trace.re| ≤ Fintype.card ι * ‖A‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : ι) _ =>
    (Matrix.norm_apply_le_norm A (i := i) (j := i)).trans (Matrix.norm_le_linfty_opNorm A))

theorem abs_trace_four (A D B T : Matrix ι ι ℂ) :
    |(A * D * B * T).trace.re| ≤ Fintype.card ι * (‖A‖ * ‖D‖ * ‖B‖ * ‖T‖) := by
  apply (abs_real_trace _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    (norm_nonneg _))

end Kahler.MatrixCalculus
