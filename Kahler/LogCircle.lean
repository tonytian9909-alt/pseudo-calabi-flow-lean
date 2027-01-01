module

public import Mathlib.Analysis.Complex.JensenFormula

/-! # A regularized logarithmic submean inequality

The boundary of the disc may contain zeros. At a zero the real-valued
`Real.log 0` is zero, so direct pointwise comparison to the regularization
can fail. We lower the integrand at those isolated points before applying
monotonicity of the circle average.
-/

@[expose] public section
namespace Kahler
open Filter Metric Real MeromorphicOn

/-- On a unit disc Jensen's correction is nonnegative. -/
theorem log_norm_le_circleAverage {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (nz : f 0 ≠ 0) : log ‖f 0‖ ≤ circleAverage (fun z => log ‖f z‖) 0 1 := by
  have reg : AnalyticOnNhd ℂ f (closedBall 0 |(1 : ℝ)|) := by simpa using h
  rw [reg.circleAverage_log_norm nz]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall (0 : ℂ) |(1 : ℝ)|
  · refine mul_nonneg (by exact_mod_cast reg.divisor_nonneg z) ?_
    by_cases zero : z = 0
    · simp [zero]
    rw [one_mul, zero_sub, norm_neg]
    exact log_nonneg ((one_le_inv₀ (norm_pos_iff.mpr zero)).mpr (by simpa using hz))
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]

theorem log_sq_le_circleAverage {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1))
    (nz : f 0 ≠ 0) {ε : ℝ} (he : 0 < ε) :
    log (‖f 0‖ ^ 2) ≤ circleAverage (fun z => log (‖f z‖ ^ 2 + ε)) 0 1 := by
  let g := fun z => log (‖f z‖ ^ 2)
  let r := fun z => log (‖f z‖ ^ 2 + ε)
  have reg : AnalyticOnNhd ℂ f (closedBall 0 |(1 : ℝ)|) := by simpa using h
  have jensen : log (‖f 0‖ ^ 2) ≤ circleAverage g 0 1 := by
    simpa only [g, Pi.pow_apply, norm_pow] using
      log_norm_le_circleAverage (h.pow 2) (pow_ne_zero 2 nz)
  have ig : CircleIntegrable g 0 1 := by
    simpa only [g, Pi.pow_apply, norm_pow] using
      ((reg.pow 2).mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have ir : CircleIntegrable r 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact (((h.continuousOn.mono sphere_subset_closedBall).norm.pow 2).add continuousOn_const).log
      fun z _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) he).ne'
  have away := (reg.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_closedBall _ _).isPreconnected).resolve_left fun eq => nz (eq (by simp))
  have eq : g =ᶠ[codiscreteWithin (sphere 0 |(1 : ℝ)|)] fun z => min (g z) (r z) := by
    filter_upwards [codiscreteWithin_mono sphere_subset_closedBall away] with z hz
    exact (min_eq_left (log_le_log (pow_pos (norm_pos_iff.mpr hz) 2)
      (le_add_of_nonneg_right he.le))).symm
  refine jensen.trans ((circleAverage_congr_codiscreteWithin eq one_ne_zero).le.trans ?_)
  exact circleAverage_mono (ig.congr_codiscreteWithin eq) ir fun _ _ => min_le_right _ _

end Kahler
