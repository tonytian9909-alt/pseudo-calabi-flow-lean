module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Normalization and transfer for nonnegative real weights

The reference measure may have infinite mass. The weight can vanish.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}

def weightMeasure (μ : Measure X) (w : X → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (w x)

theorem weightMeasure_probability (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (unit : (∫ x, w x ∂μ) = 1) : IsProbabilityMeasure (weightMeasure μ w) := by
  constructor
  rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hw), unit, ENNReal.ofReal_one]

theorem weightMeasure_transfer (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    {f : X → ℝ} (hf : Measurable f) (int : Integrable f (weightMeasure μ w)) :
    Integrable (fun x => f x * w x) μ ∧
      (∫ x, f x * w x ∂μ) = ∫ x, f x ∂weightMeasure μ w := by
  have meas := hi.aemeasurable.ennreal_ofReal
  have fin := ae_of_all μ fun x => ENNReal.ofReal_lt_top (r := w x)
  have eq (x : X) : (ENNReal.ofReal (w x)).toReal • f x = f x * w x := by
    rw [ENNReal.toReal_ofReal (hw x), smul_eq_mul, mul_comm]
  refine ⟨⟨hf.aestronglyMeasurable.mul hi.1,?_⟩,?_⟩
  · simpa only [eq] using ((integrable_withDensity_iff_integrable_smul₀' meas fin).mp int).2
  · rw [weightMeasure, integral_withDensity_eq_integral_toReal_smul₀ meas fin]
    simp only [eq]

end Kahler
