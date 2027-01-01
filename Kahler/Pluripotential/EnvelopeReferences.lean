module

public import Kahler.UnitHomothety
public import Kahler.Energy.CoverMabuchi
public import Kahler.MongeAmpere.PositiveSlopeEquation

/-! # Static references for the two Ricci backgrounds

All external statements are applied to the original form, the two
signed forms, or their canonical unit top powers. The choice of chart
Haar measure and the intermediate chart-volume normalization are absent.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
  {a : ComplexCover ι κ X} (b : a.Potential)

omit [CompactSpace X] [Nonempty X] in
/-- The average scalar curvature agrees for any coordinate Haar units. -/
theorem meanScalar_haar (ν μ : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] [μ.IsAddHaarMeasure] :
    b.meanScalar ν = b.meanScalar μ := by
  rw [meanScalar, meanScalar, b.probability_eq_riemannian ν, b.probability_eq_riemannian μ]

/-- The sign is fixed before any obstacle is specified. -/
def ricciBackground (hb : b.Smooth) (i : Bool) : a.Potential :=
  (b.contactSize (b.meanScalar MeasureTheory.volume)).basePotential hb i

omit [Nonempty X] in
theorem ricciBackground_eq (hb : b.Smooth) (i : Bool)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    b.ricciBackground hb i = (b.contactSize (b.meanScalar ν)).basePotential hb i := by
  exact congrArg (fun r => (b.contactSize r).basePotential hb i)
    (b.meanScalar_haar MeasureTheory.volume ν)

/-- Only the equations on the two fixed signed backgrounds are needed
for the density moments. The α-invariant is proved separately. -/
structure ContactReferences (hb : b.Smooth) : Prop where
  penalty : ∀ i, (Form.metric (b.ricciBackground hb i)).YauEquation

/-- The high-dimensional auxiliary equation on the original background
is added only for the spatial LCMA estimate. -/
structure EnvelopeReferences (hb : b.Smooth) : Prop extends b.ContactReferences hb where
  auxiliary : Fintype.card ι ≠ 1 → (Form.metric b).YauEquation

end Kahler.ComplexCover.Potential
