module

public import Kahler.ChartAreaUpper
public import Kahler.VolumeUnits

/-! # Coordinate volume of a measurable set and probability of its image

The same local density bound works in both directions. The total mass
is measured in the Haar unit used for the chart, including when this
unit is chosen as a product measure for integration along fibers.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Measure Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] [Fintype κ] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X}

/-- The lower density bound also ensures finiteness of the coordinate
volume. No relative compactness assumption on U is required. -/
theorem chart_set_volume (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {m : ℝ} {i : κ} {U : Set (ι → ℂ)} (hm : 0 < m) (op : IsOpen U)
    (sub : U ⊆ (a.e i).source)
    (bounds : ∀ z ∈ U, 1 ≤ m * b.density i z ∧ b.density i z ≤ m)
    (s : Set (ι → ℂ)) (hs : MeasurableSet s) (inc : s ⊆ U) :
    ν.real s ≤ (m * b.referenceMass ν) * (b.probability ν).real (a.e i '' s) ∧
      (b.probability ν).real (a.e i '' s) ≤ (m / b.referenceMass ν) * ν.real s := by
  let := b.volume_finite ν
  have src := inc.trans sub
  have meas : MeasurableSet (a.e i '' s) := by
    rw [(a.e i).image_eq_target_inter_inv_preimage src]
    exact chart_preimage_measurable (a.e i).symm hs
  have target : a.e i '' s ⊆ (a.e i).target :=
    image_subset_iff.mpr fun _ hz => (a.e i).map_source (src hz)
  have area : (ν.restrict s).map (a.e i) (a.e i '' s) = ν s := by
    rw [Measure.map_apply_of_aemeasurable (((a.e i).continuousOn.mono src).aemeasurable hs)
      meas, restrict_apply' hs, inter_eq_self_of_subset_right (subset_preimage_image _ _)]
  have volume : chartMeasure ν (a.e i) (b.density i) (a.e i '' s) = b.volume ν (a.e i '' s) := by
    rw [← b.volume_chart ν i, restrict_apply meas, inter_eq_self_of_subset_left target]
  have lower := chartMeasure_dominates ν (a.e i) hs src hm.le
    (fun z hz => (bounds z (inc hz)).1) meas
  have upper := chartMeasure_le_area ν (a.e i) hs src
    (fun z hz => (bounds z (inc hz)).2) meas Subset.rfl
  rw [area,volume] at lower upper
  have fin := ne_top_of_le_ne_top (b.area_finite ν op sub hm.le
    (fun z hz => (bounds z hz).1)) (measure_mono inc)
  have lo := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) lower
  have hi := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) upper
  have units := b.inVolumeUnits_real ν (b.probability ν) (a.e i '' s)
  rw [b.inVolumeUnits_probability] at units
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le, ← measureReal_def, ← measureReal_def,
    units] at lo hi
  constructor
  · rwa [mul_assoc]
  · rw [div_mul_eq_mul_div, le_div_iff₀' (b.referenceMass_pos ν)]
    exact hi

end Kahler.ComplexCover.Potential
