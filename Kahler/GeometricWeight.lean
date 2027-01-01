module

public import Kahler.WeightedProbability
import Mathlib.Analysis.MeanInequalities

/-! # Finite measures from geometric interpolation of densities -/
@[expose] public section
namespace Kahler
open MeasureTheory Set

/-- The weights may vanish. The upper bound is a convex combination
of the two original densities, including at the endpoint exponents. -/
theorem finite_weight_geometric {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : Integrable f μ) (hh : Integrable h μ) (pf : ∀ x, 0 ≤ f x) (ph : ∀ x, 0 ≤ h x) :
    IsFiniteMeasure (weightMeasure μ (fun x => f x ^ s * h x ^ (1-s))) := by
  have ps := sub_nonneg.mpr hs.2
  let w := fun x => s * f x + (1-s) * h x
  have hw : Integrable w μ := (hf.const_mul _).add (hh.const_mul _)
  have nn : ∀ x, 0 ≤ w x := fun x =>
    add_nonneg (mul_nonneg hs.1 (pf x)) (mul_nonneg ps (ph x))
  constructor
  rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply lt_of_le_of_lt (b := ∫⁻ x, ENNReal.ofReal (w x) ∂μ)
  · exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (Real.geom_mean_le_arith_mean2_weighted hs.1 ps (pf x) (ph x) (by rw [add_comm, sub_add_cancel]))
  rw [← ofReal_integral_eq_lintegral_ofReal hw (ae_of_all μ nn)]
  exact ENNReal.ofReal_lt_top

end Kahler
