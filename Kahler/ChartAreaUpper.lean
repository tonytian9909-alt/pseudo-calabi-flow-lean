module

public import Kahler.ChartArea

/-! # Normalized background volume dominated by chart area

An upper bound for the density gives an inequality in extended measures.
To pass to real masses, the chart region must have finite area. A positive
lower bound on the same density is one way to obtain this finiteness.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Measure Set
open scoped ENNReal

/-- The image condition ensures every point in the integration region
has its unique chart representative in Ω. -/
theorem chartMeasure_le_area {E X : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure E) (e : OpenPartialHomeomorph E X) {ρ : E → ℝ} {Ω : Set E}
    (ho : MeasurableSet Ω) (sub : Ω ⊆ e.source) {m : ℝ} (upper : ∀ z ∈ Ω, ρ z ≤ m)
    {s : Set X} (hs : MeasurableSet s) (inside : s ⊆ e '' Ω) :
    chartMeasure ν e ρ s ≤ ENNReal.ofReal m * (ν.restrict Ω).map e s := by
  have eq : e.source ∩ e ⁻¹' s = e ⁻¹' s ∩ Ω := by
    refine Subset.antisymm ?_ fun _ hz => ⟨sub hz.2,hz.1⟩
    intro z hz
    obtain ⟨y,hy,he⟩ := inside hz.2
    exact ⟨hz.2,e.injOn (sub hy) hz.1 he ▸ hy⟩
  rw [chartMeasure_apply ν e ρ hs, eq,
    Measure.map_apply_of_aemeasurable ((e.continuousOn.mono sub).aemeasurable ho) hs,
    restrict_apply' ho, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (upper z hz.2)

namespace ComplexCover
variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [CompactSpace X]
  {a : ComplexCover ι κ X}

theorem Potential.area_finite (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {i : κ} {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (sub : Ω ⊆ (a.e i).source)
    {m : ℝ} (hm : 0 ≤ m) (lower : ∀ z ∈ Ω, 1 ≤ m * b.density i z) :
    ν Ω ≠ ⊤ := by
  let := b.volume_finite ν
  have bound := chartMeasure_dominates ν (a.e i) ho.measurableSet sub hm lower MeasurableSet.univ
  rw [Measure.map_apply_of_aemeasurable
    (((a.e i).continuousOn.mono sub).aemeasurable ho.measurableSet) MeasurableSet.univ,
    preimage_univ, restrict_apply_univ, ← b.volume_chart ν i, restrict_apply_univ] at bound
  exact (bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne

/-- The common factor L is the reciprocal of the total background mass.
The density upper bound m can vary with the chart and region. -/
theorem Potential.probability_le_area [Nonempty X] (b : a.Potential)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    ∃ L : ℝ, 0 < L ∧ ∀ (i : κ) (Ω : Set (ι → ℂ)), IsOpen Ω → Ω ⊆ (a.e i).source →
      ν Ω ≠ ⊤ → ∀ m : ℝ, 0 < m → (∀ z ∈ Ω, b.density i z ≤ m) →
      ∀ s, MeasurableSet s → s ⊆ a.e i '' Ω →
        (b.probability ν).real s ≤ (L * m) * ((ν.restrict Ω).map (a.e i)).real s := by
  let := b.volume_finite ν
  let := b.volume_open_pos ν
  have pos : 0 < (b.volume ν univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)
  refine ⟨_,inv_pos.mpr pos,?_⟩
  intro i Ω ho sub finite m hm upper s hs inside
  have target : s ⊆ (a.e i).target :=
    inside.trans (image_subset_iff.mpr fun _ hz => (a.e i).map_source (sub hz))
  have cmp := chartMeasure_le_area ν (a.e i) ho.measurableSet sub upper hs inside
  rw [← b.volume_chart ν i, restrict_apply hs, inter_eq_self_of_subset_left target] at cmp
  have fin : (ν.restrict Ω).map (a.e i) s ≠ ⊤ := by
    rw [Measure.map_apply_of_aemeasurable
      (((a.e i).continuousOn.mono sub).aemeasurable ho.measurableSet) hs,
      restrict_apply' ho.measurableSet]
    exact ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  have bound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) cmp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le] at bound
  rw [measureReal_def, measureReal_def, Potential.probability, _root_.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (inv_pos.mpr pos).le

end ComplexCover
end Kahler
