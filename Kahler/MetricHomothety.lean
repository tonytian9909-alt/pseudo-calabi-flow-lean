module

public import Kahler.Pluripotential.ContactUnits
public import Kahler.VolumeScale

/-! # Volume and probability under a positive homothety

Only the metric coefficients on the chart domains need to agree up
to scale. No comparison of local primitives or PDE input is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} {b k : a.Potential}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {c : ℝ}

theorem volume_scale_metric (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    k.volume ν = ENNReal.ofReal (c ^ Fintype.card ι) • b.volume ν := by
  rw [b.volume_eq_scaled_formVolume ν k hc.le eq,
    ← b.volume_eq_inVolumeUnits_formVolume ν b (fun _ _ _ => rfl)]

theorem probability_scale_metric (hc : 0 < c)
    (eq : ∀ i y, y ∈ (a.e i).source → k.metric i y = (c : ℂ) • b.metric i y) :
    k.probability ν = b.probability ν := by
  rw [probability, probability, volume_scale_metric ν hc eq]
  exact normalize_smul _ (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne' ENNReal.ofReal_ne_top

end Kahler.ComplexCover.Potential
