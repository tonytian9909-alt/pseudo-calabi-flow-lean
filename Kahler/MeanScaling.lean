module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Change of volume units in a mean value bound

The unnormalized inequality scales by the same positive factor on both
sides. No division by the volume of the integration set is needed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal

theorem mean_bound_of_smul {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {V : X → ℝ} {B : Set X}
    (hscale : ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ ν = c • μ)
    (hi : IntegrableOn V B ν) {a C : ℝ}
    (h : IntegrableOn V B μ → μ.real B * a ≤ C * ∫ p in B, V p ∂μ) :
    ν.real B * a ≤ C * ∫ p in B, V p ∂ν := by
  obtain ⟨c,hc,fin,rfl⟩ := hscale
  rw [IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc.ne' fin] at hi
  rw [measureReal_ennreal_smul_apply, Measure.restrict_smul, integral_smul_measure,
    smul_eq_mul, mul_assoc, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h hi) ENNReal.toReal_nonneg

end Kahler
