module

public import Kahler.PotentialVolume
public import Kahler.VolumeTransfer
public import Kahler.Density

/-! # Change the volume and the normal frame of a potential atlas

A single coordinate realization of the reference volume suffices. A
second choice of pointwise normal frames requires only the two matrix
congruences in the original fixed charts. There is no derivative of a
chosen eigenframe and no second change-of-variables assumption.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {M E V ι κ : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure M} {ν : Measure V} {s r : M → NormalPair ι E} {χ : M → ℝ}

namespace PotentialAtlas

def otherVolume (μ : Measure M) (s : M → NormalPair ι E) : Measure M :=
  μ.withDensity fun x => ENNReal.ofReal (Real.exp (s x).reverseLogAt)

end PotentialAtlas

namespace PotentialChart
open PotentialAtlas
variable (c : PotentialChart μ ν s χ)

theorem other_volume (h : Continuous fun x => (s x).reverseLogAt) :
    (otherVolume μ s).restrict c.region =
      ((ν.restrict c.U).withDensity fun y => ENNReal.ofReal (c.baseDensity y)).map c.param :=
  restrict_map_density c.isOpen.measurableSet (c.cont.aemeasurable c.isOpen.measurableSet)
    h.measurable c.measurable c.volume c.density_ratio

def swap (h : Continuous fun x => (s x).reverseLogAt) (m : c.Swap r) :
    PotentialChart (otherVolume μ s) ν r χ where
  U := c.U
  isOpen := c.isOpen
  region := c.region
  param := c.param
  cont := c.cont
  X := c.X
  Y := c.Y
  moving := c.base
  base := c.moving
  smooth := c.baseSmooth
  baseSmooth := c.smooth
  change := m
  volume := c.other_volume h
  outside := c.outside
  cutoff := c.cutoff
  compact := c.compact
  interior := c.interior

end PotentialChart

namespace PotentialAtlas
variable [Fintype κ] (a : PotentialAtlas κ μ ν s) (h : a.HasSections)
  (m : ∀ i, (a.chart i).Swap r)

include h m in
def swap : PotentialAtlas κ (otherVolume μ s) ν r where
  χ := a.χ
  chart i := (a.chart i).swap (a.continuous_reverseLog h) (m i)
  continuous := a.continuous
  one := a.one

theorem swap_sections : (a.swap h m).HasSections := h

include h m in
omit [BorelSpace M] [BorelSpace V] in
theorem otherVolume_eq :
    otherVolume μ s = μ.withDensity (fun x => ENNReal.ofReal
      (Real.exp ((r x).F (r x).x).re)) := by
  unfold otherVolume
  simp_rw [a.reverseLog_eq h m]

include h in
omit [BorelSpace V] in
theorem otherVolume_finite [CompactSpace M] [IsFiniteMeasure μ] :
    IsFiniteMeasure (otherVolume μ s) :=
  finite_exp_density (ν := μ) (a.continuous_reverseLog h) rfl

include h m in
omit [BorelSpace V] in
theorem swap_twice : otherVolume (otherVolume μ s) r = μ := by
  have he : (fun x => (r x).reverseLogAt) = fun x => -(s x).reverseLogAt := by
    funext x
    rw [a.reverseLog_eq h m, NormalPair.reverseLogAt, NormalPair.reverseLogDensity_eq,
      Complex.neg_re]
  change ((otherVolume μ s).withDensity fun x =>
    ENNReal.ofReal (Real.exp ((fun x => (r x).reverseLogAt) x))) = μ
  rw [he]
  exact (exp_density_inv (ν := μ) (μ := otherVolume μ s) (a.continuous_reverseLog h) rfl).symm

end PotentialAtlas
end Kahler
