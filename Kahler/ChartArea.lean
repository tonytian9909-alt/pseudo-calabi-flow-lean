module

public import Kahler.CoverProbability

/-! # Chart area dominated by normalized background volume

The chart density need only have a lower bound on the chosen region.
The common normalization factor is the total mass of the background
volume for the given Haar measure.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Measure Set
open scoped ENNReal

/-- Unnormalized comparison on a measurable subset of a single chart.
The chart and its density can be arbitrary outside the source. -/
theorem chartMeasure_dominates {E X : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure E) (e : OpenPartialHomeomorph E X) {ρ : E → ℝ} {Ω : Set E}
    (ho : MeasurableSet Ω) (sub : Ω ⊆ e.source) {m : ℝ} (hm : 0 ≤ m)
    (lower : ∀ z ∈ Ω, 1 ≤ m * ρ z) {s : Set X} (hs : MeasurableSet s) :
    (ν.restrict Ω).map e s ≤ ENNReal.ofReal m * chartMeasure ν e ρ s := by
  have meas : MeasurableSet (e ⁻¹' s ∩ Ω) := by
    rw [← inter_eq_self_of_subset_right sub, ← inter_assoc, inter_comm _ e.source]
    exact (chart_preimage_measurable e hs).inter ho
  rw [Measure.map_apply_of_aemeasurable ((e.continuousOn.mono sub).aemeasurable ho) hs,
    restrict_apply' ho, chartMeasure_apply ν e ρ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ _ in e ⁻¹' s ∩ Ω, (1 : ℝ≥0∞) ∂ν := by rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ z in e ⁻¹' s ∩ Ω, ENNReal.ofReal m * ENNReal.ofReal (ρ z) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem meas] with z hz
      rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (lower z hz.2)
    _ ≤ _ := lintegral_mono_set (show e ⁻¹' s ∩ Ω ⊆ e.source ∩ e ⁻¹' s from
      fun _ hz => ⟨sub hz.2,hz.1⟩)

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X}

/-- The density factor m is local. The total mass L is fixed before
choosing a chart, its subdomain and the measurable test set. -/
theorem Potential.area_le (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    ∃ L : ℝ, 0 < L ∧ ∀ (i : κ) (Ω : Set (ι → ℂ)), IsOpen Ω → Ω ⊆ (a.e i).source →
      ∀ m : ℝ, 0 < m → (∀ z ∈ Ω, 1 ≤ m * b.density i z) → ∀ s, MeasurableSet s →
        ((ν.restrict Ω).map (a.e i)).real s ≤ (L * m) * (b.probability ν).real s := by
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  have pos : 0 < (b.volume ν univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)
  refine ⟨_,pos,?_⟩
  intro i Ω ho sub m hm lower s hs
  have bound := chartMeasure_dominates ν (a.e i) ho.measurableSet sub hm.le lower hs
  rw [← b.volume_chart ν i] at bound
  have cmp := bound.trans (mul_le_mul_right (restrict_apply_le _ _) _)
  have real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) cmp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le] at real
  rw [measureReal_def, measureReal_def, Potential.probability, _root_.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm _ m, mul_assoc m,
    ← mul_assoc (b.volume ν univ).toReal, mul_inv_cancel₀ pos.ne', one_mul]
  exact real

end ComplexCover
end Kahler
