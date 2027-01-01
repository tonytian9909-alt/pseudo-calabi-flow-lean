module

public import Kahler.Mollify
public import Kahler.WeightedProbability

/-! # Mollification as a probability average of translates

Use the closed kernel ball as the index space so every translation lies
in the prescribed range. The probability depends only on the Haar measure
and the bump, independently of the center and the function being smoothed.
-/
@[expose] public section
namespace Kahler.Mollify
open MeasureTheory Metric ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ν : Measure E) [ν.IsAddHaarMeasure] (b : ContDiffBump (0 : E))

/-- The normalized kernel on its compact ball of translations. -/
noncomputable def averageMeasure : Measure (↥(closedBall (0 : E) b.rOut)) :=
  weightMeasure (ν.comap Subtype.val) (fun y => b.normed ν y.val)

private theorem kernel_integrable :
    Integrable (fun y : closedBall (0 : E) b.rOut => b.normed ν y.val) (ν.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp b.integrable_normed.integrableOn

private theorem kernel_off (y : E) (hy : y ∉ closedBall (0 : E) b.rOut) :
    b.normed ν y = 0 := by
  rw [← Function.notMem_support, b.support_normed_eq]
  exact fun h => hy (ball_subset_closedBall h)

instance averageMeasure_probability : IsProbabilityMeasure (averageMeasure ν b) := by
  refine weightMeasure_probability (fun y => b.nonneg_normed y.val) (kernel_integrable ν b) ?_
  exact (integral_subtype_comap measurableSet_closedBall (b.normed ν)).trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero (kernel_off ν b)).trans b.integral_normed)

/-- Local integrability of the original function suffices for the
translated values to be integrable against the kernel probability. -/
theorem integrable_translate {f : E → F} (hf : LocallyIntegrable f ν) (x : E) :
    Integrable (fun y => f (x - y.val)) (averageMeasure ν b) := by
  have hi := ((b.hasCompactSupport_normed (μ := ν)).convolutionExists_left (lsmul ℝ ℝ)
    b.continuous_normed hf x).integrable
  rw [averageMeasure, weightMeasure, integrable_withDensity_iff_integrable_smul₀'
    (kernel_integrable ν b).aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (b.nonneg_normed _)]
  exact (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp hi.integrableOn

/-- The identity of Bochner integrals also applies to vector-valued data. -/
theorem smooth_eq_average (f : E → F) (x : E) :
    smooth ν b f x = ∫ y, f (x - y.val) ∂averageMeasure ν b := by
  rw [smooth, convolution_def, averageMeasure, weightMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ (kernel_integrable ν b).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (b.nonneg_normed _), lsmul_apply]
  refine ((integral_subtype_comap measurableSet_closedBall
    (fun y => b.normed ν y • f (x - y))).trans ?_).symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [kernel_off ν b y hy, zero_smul]

theorem exists_probability :
    ∃ ρ : Measure (↥(closedBall (0 : E) b.rOut)), IsProbabilityMeasure ρ ∧
      ∀ f : E → ℝ, Integrable f ν → ∀ x : E, smooth ν b f x = ∫ y, f (x - y.val) ∂ρ :=
  ⟨averageMeasure ν b, inferInstance, fun f _ x => smooth_eq_average ν b f x⟩

end Kahler.Mollify
