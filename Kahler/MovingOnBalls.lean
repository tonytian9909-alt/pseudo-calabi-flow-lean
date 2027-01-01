module

public import Kahler.MovingClass
public import Kahler.BallRefinement
public import Kahler.CoverPartition
import Kahler.RechartInequalities

/-! # The moving estimates on the ball refinement of a fixed atlas -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential}

/-- The original background is the only one used by the citation. -/
theorem SobolevReference.onBalls (ref : b.SobolevReference)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (hd : b.BackgroundDistance) (hb : b.Smooth)
    {n : ℕ} (card : Fintype.card ι = n) (hn : 0 < n) :
    UniformMovingPoincare (b.onBalls.energyFamily a.ballRefinement.cutoffs ν) ∧
    UniformMovingSobolev n (b.onBalls.energyFamily a.ballRefinement.cutoffs ν) := by
  let r := a.ballRechart
  obtain ⟨p,s⟩ := ref.full a.cutoffs ν hd hb card hn
  exact ⟨(r.poincare_iff ν a.cutoffs r.atlas.cutoffs b).mpr p,
    (r.sobolev_iff ν a.cutoffs r.atlas.cutoffs b n).mpr s⟩

end Kahler.ComplexCover.Potential
