module

public import Kahler.SliceApproximation
public import Kahler.MovingSliceClosure

/-! # From the smooth Kähler class to all represented slices

The reference metric stays fixed. For a target moment at most B the
constants are taken from the smooth estimates at 2B. The scalar lift is
not normalized, so adding a constant to the perturbation is harmless.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover I κ X} (b : a.Potential) (w : a.Partition)
  (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]

/-- Only smooth metrics in the original class occur in this family. -/
def smoothEnergyFamily :=
  Set.domRestrict {v : b.SameClass | v.val.Smooth} (b.energyFamily w ν)

theorem energy_approximation (hd : b.BackgroundDistance) (hb : b.Smooth) :
    MovingSlice.Approximation (b.energyFamily w ν)
      (Approximation.slice (b := b) (w := w)) {v | v.val.Smooth} where
  onto := Approximation.surjective b w hd
  dense := Approximation.dense b w hd hb
  domain _ _ := rfl
  density := Approximation.continuous_ratio b w hd
  grad _ _ hf := Approximation.continuous_length b w hf

theorem extend_poincare (hd : b.BackgroundDistance) (hb : b.Smooth)
    (h : UniformMovingPoincare (b.smoothEnergyFamily w ν)) :
    UniformMovingPoincare (b.energyFamily w ν) :=
  (b.energy_approximation w ν hd hb).uniform_poincare h

theorem extend_sobolev (hd : b.BackgroundDistance) (hb : b.Smooth) {n : ℕ}
    (h : UniformMovingSobolev n (b.smoothEnergyFamily w ν)) :
    UniformMovingSobolev n (b.energyFamily w ν) :=
  (b.energy_approximation w ν hd hb).uniform_sobolev h

end Kahler.ComplexCover.Potential
