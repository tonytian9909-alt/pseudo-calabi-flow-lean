module

public import Kahler.Pluripotential.ContactPiEnergy
public import Kahler.ContactRestriction
public import PCF.C0Estimate.CoverReferences

/-! # Two independent consequences for the signed Ricci backgrounds

The common static inputs already imply the continuous, energy-one
specialization used in Tian–Zheng §6. The flow itself uses the direct
real-exponent proof in chart volume units. The stronger equality
in (6.20) is recorded separately with its own literature input.
-/
@[expose] public section
namespace PCF.Flow.CoverModel
open Kahler MeasureTheory

variable {H X κ E F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {G : PCF.ParabolicTheory.Operator E F} {c : CoverModel H a ν G}

/-- Normalize the top power of the original positive branch, with no
dependence on the intermediate normalization of the chart volume. -/
theorem ContactEstimates.diNezzaGuedjLu (e : c.ContactEstimates) :
    (c.family.b.ricciBackground c.smoothGeometry.background true).unitWedge.DiNezzaGuedjLu := by
  rw [← c.unitBackground_eq]
  exact e.scaledSolver.diNezzaGuedjLu
    (c.size.scaledBasePotential_smooth c.smoothGeometry.background true c.scale_pos)
    c.unit_mass c.scaledAlpha

/-- The equality in (6.20) can be recovered independently if one
wants the exact obstacle density on the contact set. -/
theorem ContactEstimates.contact_eq (e : c.ContactEstimates) (i : Bool)
    (ref : (c.contactBackground i).DiNezzaTrapani) (h : H) :
    e.obstacles.σ i h = (c.family.u h).formVolume ν (c.form i h) (e.obstacles.D i h) := by
  let := c.distance.connected
  have dim : 0 < Fintype.card (Fin n) := by simpa using c.dim
  have res := ref.contactRestriction (ν := ν) dim
    (c.size.basePotential_smooth c.smoothGeometry.background i) (e.penaltySolver i)
  have law := c.family.b.contactLaw_of_restriction ν _ (e.penaltySolver i) (c.contact_metric i) res
  have eq := law.toContactIdentity.formula (c.obstacle_twice i h) (e.obstacles.envelope i h)
  change c.family.b.normalizedMA ν (c.contactBackground i).metric (e.obstacles.w i h) = _
  have same := ComplexCover.Potential.mongeAmpere_congr ν (c.contact_metric i) (e.obstacles.w i h)
  unfold ComplexCover.Potential.normalizedMA at eq ⊢
  rw [same, eq]
  exact (c.family.b.formVolume_congr ν _ (e.obstacles.D i h) fun _ _ hy =>
    c.form_eq i h hy).trans ((c.family.represents h).formVolume_eq a.cutoffs ν _
      (e.obstacles.measurable i h))

end PCF.Flow.CoverModel
