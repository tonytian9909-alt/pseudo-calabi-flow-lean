module

public import Kahler.SwapAtlas
public import PCF.W1pEstimate.Static.MetricAtlas
public import PCF.W1pEstimate.Static.PressureRegular

/-! # One reference volume for both normal frames

Start with frames s normal for the moving metric. In this direction the
diagonal member represents the reference metric and its measure μ. Both
the pressure atlas and the background-normal trace atlas use the same
partition, the same fixed coordinates and the same new volume.
-/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static
open Kahler MeasureTheory Measure RealFlux PotentialAtlas

variable {X E V ι κ : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
  {μ : Measure X} {ν : Measure V} {s : X → NormalPair ι E} {q : X → E → X}

namespace Pressure
variable [TopologicalSpace X] [BorelSpace X] {χ : X → ℝ} (a : PotentialAtlas κ μ ν s)

/-- Coordinate formula for a supplied measure of the normal member.
The measure already carried by c belongs to the diagonal member. -/
def Chart.BaseVolume (c : PotentialChart μ ν s χ) (ρ : Measure X) : Prop :=
  ρ.restrict c.region =
    ((ν.restrict c.U).withDensity fun y => ENNReal.ofReal (c.baseDensity y)).map c.param

def Chart.of_volume (c : PotentialChart μ ν s χ) {ρ : Measure X}
    (hv : Chart.BaseVolume c ρ) : Chart ρ ν s χ where
  U := c.U
  isOpen := c.isOpen
  region := c.region
  param := c.param
  cont := c.cont
  X := c.X
  Y := c.Y
  moving := c.base
  smooth := c.baseSmooth.of_le (by norm_num)
  change y hy := MetricChange.of_metric (c.change y hy).unit (c.change y hy).background
  volume := hv
  outside := c.outside
  cutoff := c.cutoff
  compact := c.compact
  interior := c.interior

def Chart.of_reference (c : PotentialChart μ ν s χ)
    (hf : Continuous fun x => (s x).reverseLogAt) : Chart (otherVolume μ s) ν s χ :=
  Chart.of_volume c (c.other_volume hf)

namespace Atlas

section
variable {ρ : Measure X} (hv : ∀ i, Chart.BaseVolume (a.chart i) ρ)

/-- Reuse the fixed charts while choosing the measure of the normal member
directly. This also applies when the measure was glued from a cover. -/
def of_volume : Atlas κ ρ ν s where
  χ := a.χ
  chart i := Chart.of_volume (a.chart i) (hv i)
  continuous := a.continuous
  one := a.one

omit [BorelSpace X] [BorelSpace V] in
theorem of_volume_background : (of_volume a hv).Background := by
  refine Background.of_potentials (fun i => (a.chart i).moving)
    (fun i => (a.chart i).smooth.of_le (by norm_num)) ?_
  intro i c y hy
  exact ((a.chart i).change y hy).metric

omit [BorelSpace X] [BorelSpace V] in
theorem of_volume_cutoffs (cut : a.Cutoffs q) : (of_volume a hv).Cutoffs q :=
  ⟨cut.center, cut.cont, cut.diff, cut.support, cut.sections, cut.change⟩

end

variable (h : a.HasSections)

def of_reference : Atlas κ (otherVolume μ s) ν s :=
  of_volume a (fun i => (a.chart i).other_volume (a.continuous_reverseLog h))

theorem of_reference_background : (of_reference a h).Background :=
  of_volume_background a _

theorem of_reference_cutoffs (cut : a.Cutoffs q) :
    (of_reference a cut.sections).Cutoffs q :=
  of_volume_cutoffs a _ cut

end Atlas
end Pressure

open Trace
variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ]
  [FiniteDimensional ℝ V] [IsAddHaarMeasure ν]
  {n : ℕ} {r s : X → NormalPair (Fin n) E} {p A K : ℝ}

/-- The change of volume required in the metric comparison now follows
from the coordinate realization of μ and the change of normal frame. -/
theorem MetricSlice.of_reference (a : PotentialAtlas κ μ ν s) (h : a.HasSections)
    (m : ∀ i, (a.chart i).Swap r)
    (ha : ∀ x, |((r x).phi (r x).x).re| ≤ A) (hr : ∀ x i j, -K ≤ (r x).R i j)
    (cut : (a.swap h m).Cutoffs q) (ht : ChartTests (a.swap h m) p (traceLambda n K)) :
    MetricSlice μ (otherVolume μ s) p A K r :=
  MetricSlice.of_atlas ha hr (a.otherVolume_eq h m) cut ht

end PCF.ContinuationEstimates.Static
