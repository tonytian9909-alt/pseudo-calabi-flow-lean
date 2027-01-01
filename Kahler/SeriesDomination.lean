module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Domination of a signed integral by a positive series -/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal

/-- Pointwise summability suffices. No summability or a priori bound
on the integrals of the summands is required. -/
theorem integral_le_series {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f c : X → ℝ} {v : ℕ → X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ci : Integrable c μ) (cn : ∀ x, 0 ≤ c x)
    (vi : ∀ j, Integrable (v j) μ) (vn : ∀ j x, 0 ≤ v j x)
    (summ : ∀ x, Summable fun j => v j x)
    (dom : ∀ x, |f x| ≤ L * (c x + ∑' j, v j x)) :
    ENNReal.ofReal |∫ x, f x ∂μ| ≤ ENNReal.ofReal L *
      (ENNReal.ofReal (∫ x, c x ∂μ) + ∑' j, ENNReal.ofReal (∫ x, v j x ∂μ)) := by
  by_cases hf : Integrable f μ
  · refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ (fun _ => abs_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal ci (ae_of_all _ cn)]
    simp_rw [fun j => ofReal_integral_eq_lintegral_ofReal (vi j) (ae_of_all _ (vn j))]
    rw [← lintegral_tsum (fun j => (vi j).aemeasurable.ennreal_ofReal),
      ← lintegral_add_left' ci.aemeasurable.ennreal_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (dom x)).trans_eq (by
      rw [ENNReal.ofReal_mul hL,ENNReal.ofReal_add (cn x) (tsum_nonneg (fun i => vn i x)),
        ENNReal.ofReal_tsum_of_nonneg (fun i => vn i x) (summ x)])
  · simp [integral_undef hf]

end Kahler
