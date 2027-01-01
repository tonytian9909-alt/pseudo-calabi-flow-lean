module

public import Kahler.Pluripotential.EnvelopeReferences
public import PCF.C0Estimate.StaticReferences

/-! # Eliminate the flow model from the envelope hypotheses

Both directions are proved. In particular changing to the fixed
background formulation adds no references for other metrics or scales.
-/
@[expose] public section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν G)

omit [Nonempty X] in
theorem contactBackground_eq (i : Bool) :
    c.contactBackground i = c.family.b.ricciBackground c.smoothGeometry.background i :=
  (c.family.b.ricciBackground_eq c.smoothGeometry.background i ν).symm

/-- The geometric form of unit top power is independent of the
preliminary unit-mass normalization in chart units. -/
theorem unitBackground_eq :
    c.unitBackground.unitWedge =
      (c.family.b.ricciBackground c.smoothGeometry.background true).unitWedge := by
  rw [← c.contactBackground_eq]
  exact c.size.unitWedge_scaledBasePotential c.smoothGeometry.background true
    (by simpa using c.dim) c.scale_pos

omit [Nonempty X] in
theorem contactEstimates_iff :
    c.ContactEstimates ↔ c.family.b.ContactReferences c.smoothGeometry.background := by
  constructor
  · intro r
    refine ⟨fun i => ?_⟩
    rw [← c.contactBackground_eq]
    exact r.penalty i
  · intro r
    refine ⟨fun i => ?_⟩
    rw [c.contactBackground_eq]
    exact r.penalty i

omit [Nonempty X] in
theorem staticEstimates_iff :
    c.StaticEstimates ↔ c.family.b.EnvelopeReferences c.smoothGeometry.background := by
  constructor
  · intro r
    exact ⟨c.contactEstimates_iff.mp r.toContactEstimates,fun hn => r.yau (by simpa using hn)⟩
  · intro r
    exact ⟨c.contactEstimates_iff.mpr r.toContactReferences,fun hn => r.auxiliary (by simpa using hn)⟩

end PCF.Flow.CoverModel
