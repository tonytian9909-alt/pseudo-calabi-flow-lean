module

public import PCF.C0Estimate.CoverEnvelope
public import Kahler.UpperComparison
public import Kahler.Pluripotential.ContactEnergy
public import Kahler.Pluripotential.ContactEnergyTransfer
public import Kahler.GeometricAlpha
public import Kahler.MongeAmpere.PositiveSlopeEquation

/-! # Fixed background inputs to the cover estimates

The two contact forms are determined before choosing a flow or a time
slice. Their volume operator is defined by uniform approximation. Only
the positive branch is used in the unit-volume energy inequality.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory Set
open Kahler.ComplexCover.Potential
open scoped ComplexOrder

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F} (c : CoverModel H a ν G)

def contactBackground (i : Bool) : a.Potential :=
  c.size.basePotential c.smoothGeometry.background i

omit [Nonempty X] in
theorem contact_metric (i : Bool) :
    ∀ j y, y ∈ (a.e j).source → (c.contactBackground i).metric j y = c.backgroundForm i j y :=
  c.size.basePotential_metric c.smoothGeometry.background i

theorem unit_volume : c.unitBackground.volume ν = c.scaledMeasure :=
  c.family.b.volume_eq_withDensity_detRatio ν _ c.unit_metric

theorem unit_mass : (c.unitBackground.volume ν).real univ = 1 :=
  c.size.scaledBasePotential_unit ν c.smoothGeometry.background true c.scale_pos
    (by simpa only [Fintype.card_fin,envelopeMass,theta,backgroundForm] using c.scale_unit)

/-- Inputs for the contact estimates only. They work in every
positive dimension and are independent of the LCMA solver. -/
structure ContactEstimates : Prop where
  penalty : ∀ i, (ComplexCover.Form.metric (c.contactBackground i)).YauEquation

/-- The spatial estimate in the long-time problem additionally uses
Yau's equation on the original metric in higher dimension. -/
structure StaticEstimates : Prop extends c.ContactEstimates where
  yau : n ≠ 1 → (ComplexCover.Form.metric c.family.b).YauEquation

namespace StaticEstimates
variable {c} (e : c.StaticEstimates)

include e in
theorem auxiliarySolver (one : n ≠ 1) : c.family.b.AffineMA := by
  let := c.distance.connected
  exact (e.yau one).affine (by simpa only [Fintype.card_fin] using c.dim)
    c.smoothGeometry.background

end StaticEstimates

/-- This estimate on the original background uses the local Levi
criterion. Its proof needs neither of the penalty equations. -/
theorem invariant : AlphaInvariant c.model.mean (a.UpperTest c.family.b.metric) := by
  let := c.distance.connected
  rw [funext c.mean]
  exact c.family.b.upperAlphaInvariant ν

/-- Changing the reference volume costs only the upper determinant
ratio. The two contact backgrounds already have a common form bound. -/
theorem scaledAlpha :
    AlphaInvariant (fun f => ∫ x, f x ∂c.unitBackground.volume ν)
      c.unitBackground.ContinuousPSH := by
  let B := c.A + c.family.b.contactL
  have hB : 0 < B := add_pos_of_pos_of_nonneg c.positive c.size.nonneg
  have hc := c.scale_pos
  have h : AlphaInvariant (fun f => ∫ x, f x ∂c.family.b.probability ν)
      (a.UpperTest (c.backgroundForm true)) := by
    rw [← funext c.mean]
    exact c.invariant.compare hB (c.size.form_upper true)
  apply alpha_of_detRatio_le c.family.b c.unitBackground ν c.unit_metric
    (mul_pos (pow_pos hc (Fintype.card (Fin n))) (pow_pos hB (Fintype.card (Fin n))))
  · intro x
    unfold scaledForm
    rw [c.family.b.detRatio_scale]
    exact mul_le_mul_of_nonneg_left (c.size.det_upper true x) (pow_pos hc _).le
  · apply h.compare hc
    intro i y _
    rw [scaledForm,sub_self]
    exact Matrix.PosSemidef.zero

namespace ContactEstimates
variable {c} (e : c.ContactEstimates)

include e in
theorem penaltySolver (i : Bool) : (c.contactBackground i).AffineMA := by
  let := c.distance.connected
  exact (e.penalty i).affine (by simpa only [Fintype.card_fin] using c.dim)
    (c.size.basePotential_smooth c.smoothGeometry.background i)

/-- Both backgrounds and their solvers are fixed before a slice is chosen. -/
def obstacles : c.Obstacles where
  background := c.contactBackground
  metric := c.contact_metric
  solve := e.penaltySolver

include e in
theorem scaledSolver : c.unitBackground.AffineMA :=
  (e.penaltySolver true).scale c.scale_pos (fun i y hy => by
    rw [c.unit_metric i y hy, c.contact_metric true i y hy]
    rfl)

include e in
/-- The continuous energy inequality follows from the same positive
penalty solver and envelope domination used for the two mass estimates. -/
theorem trudinger : ExponentialEnergy n c.scaledMean (a.UpperTest c.scaledForm)
    c.scaledEnergy := by
  have dim : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using c.dim
  have h := e.scaledSolver.unitEnergy dim c.scaledAlpha
  unfold UnitEnergy at h
  rw [c.unit_volume,Fintype.card_fin] at h
  intro one
  obtain ⟨A,B,hA,hB,est⟩ := h one
  refine ⟨A,B,hA,hB,fun k hk u test cu top => ?_⟩
  exact est k hk u ((continuousPSH_iff_of_metric c.unit_metric).mpr ⟨cu,test⟩) cu top

end ContactEstimates
end PCF.Flow.CoverModel
