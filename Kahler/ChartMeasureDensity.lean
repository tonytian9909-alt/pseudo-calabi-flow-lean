module

public import Kahler.ChartMeasure

/-! # Additional weights in a coordinate volume

Restricting the chart to its source gives a measurable embedding.
This permits an arbitrary nonnegative integrand, including a weight
whose regularity is known only on the set under consideration.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Measure Set
open scoped ENNReal

variable {V M : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] (e : OpenPartialHomeomorph V M)

theorem lintegral_map_chart (μ : Measure V) (g : M → ℝ≥0∞) :
    ∫⁻ x, g x ∂(μ.restrict e.source).map e = ∫⁻ y in e.source, g (e y) ∂μ := by
  have hs := e.open_source.measurableSet
  have he : MeasurableEmbedding (e ∘ (Subtype.val : e.source → V)) :=
    (MeasurableEmbedding.subtypeVal e.open_target.measurableSet).comp
      e.toHomeomorphSourceTarget.measurableEmbedding
  have ha := e.continuousOn.aemeasurable (μ := μ) hs
  rw [← map_comap_subtypeVal hs] at ha ⊢
  rw [ha.map_map_of_aemeasurable measurable_subtypeVal.aemeasurable, he.lintegral_map,
    (MeasurableEmbedding.subtypeVal hs).lintegral_map]
  rfl

variable (ν : Measure V) (f : V → ℝ)

theorem lintegral_chartMeasure (hf : ContinuousOn f e.source) (g : M → ℝ≥0∞) :
    ∫⁻ x, g x ∂chartMeasure ν e f =
      ∫⁻ y in e.source, ENNReal.ofReal (f y) * g (e y) ∂ν := by
  have hs := e.open_source.measurableSet
  rw [chartMeasure, ← restrict_withDensity hs, lintegral_map_chart, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
      (hf.aemeasurable hs).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

theorem chartMeasure_weight_on (hf : ContinuousOn f e.source) {g : V → ℝ}
    {w : M → ℝ≥0∞} {S : Set M} (hs : MeasurableSet S)
    (eq : ∀ y ∈ e.source, e y ∈ S →
      ENNReal.ofReal (g y) = ENNReal.ofReal (f y) * w (e y)) :
    (chartMeasure ν e g).restrict S = ((chartMeasure ν e f).restrict S).withDensity w := by
  ext T ht
  have hm := ht.inter hs
  rw [restrict_apply ht, chartMeasure_apply _ _ _ hm, withDensity_apply _ ht,
    restrict_restrict ht, ← lintegral_indicator hm, lintegral_chartMeasure e ν f hf,
    ← restrict_restrict_of_subset (inter_subset_left (s := e.source) (t := e ⁻¹' (T ∩ S))),
    ← lintegral_indicator (chart_preimage_measurable e hm)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with y hy
  by_cases hx : e y ∈ T ∩ S
  · rw [indicator_of_mem (show y ∈ e.source ∩ e ⁻¹' (T ∩ S) from ⟨hy,hx⟩),
      indicator_of_mem hx, eq y hy hx.2]
  · rw [indicator_of_notMem (show y ∉ e.source ∩ e ⁻¹' (T ∩ S) from fun h => hx h.2),
      indicator_of_notMem hx, mul_zero]

end Kahler
