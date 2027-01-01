module

public import PCF.Continuation.CoverAnalysis
public import LCMA.SmoothFamily
public import PCF.C0Estimate.CoverDensityMoments
public import PCF.W1pEstimate.Static.CoverPotential
public import PCF.C0Estimate.CoverWaiting
public import PCF.Continuation.CoverAuxiliary

/-! # The finite-time argument over one probability volume

A single additive constant b is used for the static comparisons and
the energy estimate. The exponential integrability inputs are applied
to the actual pair of normalized envelopes.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}

/-- The high-dimensional spatial inputs are supplied separately so that
the background heat trajectory can be used before pressure is defined. -/
structure Estimates (c : CoverModel H a ν (P.evolution ι log)) : Prop
    extends StaticEstimates c where
  spatial : n ≠ 1 → LCMA.SpatialInputs a

namespace Estimates
variable (e : c.Estimates)

include e in
/-- Chen–He and Yau use the same smooth background and class of states. -/
theorem auxiliary (one : n ≠ 1) : c.AuxiliaryData := e.auxiliarySolver one

variable [CompleteSpace E] [CompleteSpace F] (r : c.Analysis)

include e r in
theorem resolventEstimates : LCMA.CoverEstimates c.model.toFamily c.slice :=
  .of_smooth a.cutoffs ν c.distance c.smoothGeometry.background c.dim r.poincare r.sobolev
    (fun _ hB => ContinuationEstimates.Static.uniform_cover_potential a.cutoffs ν r.poincare r.sobolev hB)
    e.spatial e.auxiliary (fun _ => AuxiliaryData.class_tests r.geometry.spaces r.geometry.unit)
    c.smooth_slice (fun _ => rfl) (fun _ _ => rfl)

variable [CompleteSpace Y]

def inputs (energy : EnergyInputs c.model c.constant) :
    CompactInputs c.model (c.family.b.probability ν) c.constant where
  mean := c.mean
  lcma := c.tested r.poincare (r.geometry.spaces.resolvent r.geometry.unit (e.resolventEstimates r))
  criterion := r.criterion
  energy := energy
  geometry := c.geometryAt r.normalized (r.data.endpoints r.theory) one_lt_two
  envelopes := e.envelopeInputs r.normalized ((c.geometryAt r.normalized (r.data.endpoints r.theory) one_lt_two).of_volume _ c.mean)
  waiting := c.charts.waiting ν (haar := haar) c.mean r.normalized c.trace
    (r.data.endpoints r.theory) r.poincare r.sobolev
  continuous φ I sol _ _ sub :=
    ((r.data.endpoints r.theory).density φ I sol.1).mono
      (prod_mono sub (Subset.refl _))

end Estimates
end PCF.Flow.CoverModel
