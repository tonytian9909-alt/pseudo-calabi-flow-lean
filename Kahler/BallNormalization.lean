module

public import Mathlib.MeasureTheory.Integral.Average

/-! # Change of volume unit for relative volume and local Poincaré bounds

The two integration regions may differ. The centering average uses the
first region before and after normalization. No restriction on either
region's mass is needed for the identities of real integrals.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem setAverage_smul_volume (μ : Measure X) {c : ℝ≥0∞} (hc : 0 < c.toReal)
    (D : Set X) (f : X → ℝ) :
    (⨍ x in D, f x ∂c • μ) = ⨍ x in D, f x ∂μ := by
  rw [setAverage_eq, setAverage_eq, measureReal_ennreal_smul_apply, Measure.restrict_smul,
    integral_smul_measure, mul_inv_rev, mul_smul, inv_smul_smul₀ hc.ne']

theorem poincare_smul_volume (μ : Measure X) {c : ℝ≥0∞} (hc : 0 < c.toReal)
    {D E : Set X} {g h : X → ℝ} {C : ℝ}
    (est : (∫ x in D, |g x - (⨍ y in D, g y ∂μ)| ∂μ) ≤ C * ∫ x in E, h x ∂μ) :
    (∫ x in D, |g x - (⨍ y in D, g y ∂c • μ)| ∂c • μ) ≤
      C * ∫ x in E, h x ∂c • μ := by
  rw [setAverage_smul_volume μ hc, Measure.restrict_smul, Measure.restrict_smul,
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left est hc.le

theorem relative_smul_volume (μ : Measure X) (c : ℝ≥0∞) {D E : Set X} {C : ℝ}
    (est : μ.real D ≤ C * μ.real E) :
    (c • μ).real D ≤ C * (c • μ).real E := by
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left est ENNReal.toReal_nonneg

end Kahler
