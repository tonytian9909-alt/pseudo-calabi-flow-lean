module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! # Lower bound for the length of a product curve

Pair the speed in the first factor with the signed velocity in the
real factor. The norm of the integral bounds the endpoint distance
from above, retaining the cancellation in the second component.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

theorem integral_plane_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v w : X → ℝ} (hv : Integrable v μ) (hw : Integrable w μ) :
    Real.sqrt ((∫ t, v t ∂μ)^2 + (∫ t, w t ∂μ)^2) ≤
      ∫ t, Real.sqrt (v t ^ 2 + w t ^ 2) ∂μ := by
  have h := norm_integral_le_integral_norm
    (μ := μ) (fun t => (v t : ℂ) + (w t : ℂ) * Complex.I)
  rw [integral_add hv.ofReal (hw.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal] at h
  simpa [Complex.norm_eq_sqrt_sq_add_sq] using h

theorem product_length_bound {v σ : ℝ → ℝ} {d : ℝ}
    (hv : ContinuousOn v (Icc 0 1)) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t)
    (hs : ContDiffOn ℝ 1 σ (Icc 0 1)) (hd : 0 ≤ d)
    (hle : d ≤ ∫ t in Icc (0:ℝ) 1, v t) :
    Real.sqrt (d^2 + (σ 1 - σ 0)^2) ≤
      ∫ t in Icc (0:ℝ) 1, Real.sqrt (v t ^ 2 + derivWithin σ (Icc 0 1) t ^ 2) := by
  have cw := (hs.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)).continuousOn
  have ft := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hs zero_le_one
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at ft
  have hi : 0 ≤ ∫ t in Icc (0:ℝ) 1, v t := setIntegral_nonneg measurableSet_Icc hn
  rw [← ft]
  refine le_trans ?_ (integral_plane_norm hv.integrableOn_Icc cw.integrableOn_Icc)
  exact Real.sqrt_le_sqrt (add_le_add_left ((sq_le_sq₀ hd hi).mpr hle) _)

end Kahler
