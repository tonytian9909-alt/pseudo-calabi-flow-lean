module

public import PCF.StaticEstimates.SmoothProjection
public import PCF.ShortTime.ChartHeat
public import PCF.W1pEstimate.Static.CoverPotential
public import LCMA.SmoothEstimates
public import Kahler.MovingClass
public import Kahler.MongeAmpere.PositiveSlopeEquation
public import Kahler.ClosedManifold
public import Kahler.LocalKahlerRegularity
public import Kahler.Parabolic.ParabolicSchauderReference
import Kahler.SmoothMetric

/-! # The weak LCMA estimates from a single compact Kähler background

The chart is used only for the projected Poisson problem. In particular
there is no continuation estimate, envelope, trajectory, or initial datum.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory

section
variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

/-- Static references on the original atlas. A single interior
exponent suffices for the construction of the projected solver. -/
structure LCMAReferences (b : a.Potential) : Prop where
  spatial : n ≠ 1 → LCMA.SpatialInputs a
  curve : n = 1 → b.RiemannianHeat
  schauder : Schauder.Lunardi (2*n) (1/2)
  sobolev : b.SobolevReference
  auxiliary : n ≠ 1 → (ComplexCover.Form.metric b).YauEquation

namespace NormalizedChart

theorem weak_lcma (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1) (sol : (chart b ν hd hb hn pos lt).Solvable ν)
    (pi : UniformMovingPoincare (b.energyFamily a.cutoffs ν))
    (sob : UniformMovingSobolev n (b.energyFamily a.cutoffs ν))
    (spatial : n ≠ 1 → LCMA.SpatialInputs a) (aux : n ≠ 1 → b.AffineMA) :
    LCMA.UniformWeakEstimates b a.cutoffs ν := by
  let c := chart b ν hd hb hn pos lt
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := ‹Nonempty X›
  have sm := smoothGeometry ν b hd hb hn pos lt
  exact LCMA.SmoothClass.regularity b a.cutoffs ν hd hb hn pi sob
    (fun _ hB => ContinuationEstimates.Static.uniform_cover_potential a.cutoffs ν pi sob hB)
    spatial aux (fun i => c.smoothProjection ν x sm sol i.val i.property)

end NormalizedChart

open NormalizedChart

/-- The same static Schauder solve is used for every projected
Poisson problem, including the logarithmic endpoint. -/
theorem LCMAReferences.chart_solvable (ref : LCMAReferences b)
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (pos : (0:ℝ) < 1/2) (lt : (1:ℝ)/2 < 1) :
    (chart b ν hd hb hn pos lt).Solvable ν := by
  let := hd.connected
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  have heat : b.RiemannianHeat := by
    by_cases one : n = 1
    · exact ref.curve one
    exact (ref.spatial one).heat.solve b
  let c := chart b ν hd hb hn pos lt
  have frozen := c.frozen_of_schauder (heat.existence hd.connected dim hb.metricRegular)
    (ref.schauder.complex hn pos lt)
  exact c.solvable_of_heat ν frozen

theorem LCMAReferences.regularity (ref : LCMAReferences b)
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n) :
    LCMA.UniformWeakEstimates b a.cutoffs ν := by
  let := hd.connected
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  have pos : (0:ℝ) < 1/2 := by norm_num
  have lt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨pi,sob⟩ := ref.sobolev.full a.cutoffs ν hd hb (Fintype.card_fin n) hn
  exact weak_lcma ν hd hb hn pos lt (ref.chart_solvable ν hd hb hn pos lt) pi sob ref.spatial
    (fun high => (ref.auxiliary high).affine dim hb)

end

open scoped Manifold ContDiff

/-- The distance in the two moduli comes from the input metric. -/
theorem manifold_lcma {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → LCMA.UniformWeakEstimates b h.atlas.cutoffs volume := by
  intro h b
  let := b.chartMetric
  intro ref
  exact ref.regularity volume b.chartMetric_background h.smooth hn

end PCF.Flow
