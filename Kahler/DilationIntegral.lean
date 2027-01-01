module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Dilation of an integrable density on a measurable set

The inverse dilation of the integrand compensates the dilation of
the domain. No assumptions on boundary values are needed.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {D : ℝ} {U : Set E} {f : E → ℝ}

theorem integral_dilation (hd : 0 < D) (hu : MeasurableSet U)
    (hf : IntegrableOn f {y | D • y ∈ U} ν) :
    IntegrableOn (fun z => f (D⁻¹ • z)) U ν ∧
      (∫ z in U, f (D⁻¹ • z) ∂ν) =
        D ^ Module.finrank ℝ E * ∫ y in {y | D • y ∈ U}, f y ∂ν := by
  let V := {y | D • y ∈ U}
  have hv : MeasurableSet V := (measurable_const.smul measurable_id) hu
  have eq : U.indicator (fun z => f (D⁻¹ • z)) =
      fun z => V.indicator f (D⁻¹ • z) := by
    funext z
    have mem : D⁻¹ • z ∈ V ↔ z ∈ U := by
      change D • D⁻¹ • z ∈ U ↔ _
      rw [smul_inv_smul₀ hd.ne']
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem (mem.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt mem.mp hz)]
  constructor
  · rw [← integrable_indicator_iff hu, eq]
    exact ((integrable_indicator_iff hv).mpr hf).comp_smul (inv_ne_zero hd.ne')
  · rw [← integral_indicator hu, eq, Measure.integral_comp_inv_smul_of_nonneg ν _ hd.le,
      smul_eq_mul, integral_indicator hv]

end Kahler
