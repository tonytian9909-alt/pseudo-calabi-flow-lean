module

public import Kahler.UnitTopPower
import Kahler.PerturbedVolume

/-! # The mass and the probability associated to a top exterior power -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set
open scoped ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem wedge_mass (b : a.Potential) :
    a.wedgeMeasure b.metric univ univ = ENNReal.ofReal b.topMass := by
  let := b.topPower_finite
  rw [b.wedgeMeasure_eq_topPower,topMass,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The exterior and probability normalizations differ by exactly the
geometric mass, independently of the coordinate Haar measure. -/
theorem wedge_probability (b : a.Potential) :
    a.wedgeMeasure b.metric univ = ENNReal.ofReal b.topMass • b.probability ν := by
  obtain ⟨d,_,fin,scale⟩ := a.exists_wedgeScale ν
  rw [scale.metric, topMass_of_wedgeScale scale, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal fin, ← smul_smul]
  exact congrArg (d • ·) (b.inVolumeUnits_probability ν).symm

end Kahler.ComplexCover.Potential
