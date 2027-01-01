module

public import Kahler.MovingReferences
public import Kahler.BackgroundConnected

/-! # Moving inequalities on the full represented class -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- Extend both estimates from the same centered inequality on smooth
metrics. Only the higher-dimensional case needs smooth approximation. -/
theorem SobolevReference.full (ref : b.SobolevReference) (w : a.Partition)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hd : b.BackgroundDistance) (hb : b.Smooth)
    {n : ℕ} (card : Fintype.card ι = n) (hn : 0 < n) :
    UniformMovingPoincare (b.energyFamily w ν) ∧ UniformMovingSobolev n (b.energyFamily w ν) := by
  let := hd.connected
  by_cases one : n = 1
  · rw [one]
    exact b.curve_estimates (card.trans one) w ν
  obtain ⟨p,s⟩ := ref.estimates w ν hb card hn
  exact ⟨b.extend_poincare w ν hd hb p, b.extend_sobolev w ν hd hb s⟩

end Kahler.ComplexCover.Potential
