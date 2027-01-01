module

public import Kahler.CoverSegment
public import Kahler.CoverVolume

/-! # Testing the volume of a sum of two Kähler forms -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [Countable κ] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}

/-- For nonnegative `t`, the volume of `b + t u` tested against `f`.
The exponent restores the homogeneity lost by taking a convex combination. -/
def volumePencil (b u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (f : M → ℝ) (t : ℝ) : ℝ :=
  (1+t)^Fintype.card ι * ∫ x, f x ∂(b.segment u (t/(1+t))).volume ν

end Kahler.ComplexCover.Potential
