module

public import Kahler.MongeAmpere.W3MeanGauge
public import Kahler.BackgroundConnected
public import Kahler.External
public import Kahler.SmoothStep
public import PCF.Equation.Charts.NormalizedChart
public import PCF.W1pEstimate.Static.CoverBounds

/-! # Static input shared by the Chen–He and Yau applications

The weak exponent is part of the initial coordinates. The Sobolev
order and the strong exponent may be fixed before any estimate on F.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F}

structure CoverChart.SmoothGeometry (c : CoverChart H a ι) : Prop where
  background : c.family.b.Smooth
  smooth : ∀ h, a.SmoothScalar (c.family.φ h)

omit [CompactSpace X] in
theorem CoverChart.SmoothGeometry.density {c : CoverChart H a ι} (s : c.SmoothGeometry)
    (h : H) : a.SmoothScalar (c.family.F h) :=
  s.background.ratio (s.background.of_represents (c.family.represents h) (s.smooth h))

variable [MeasurableSpace X] [BorelSpace X] (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

theorem NormalizedChart.smoothGeometry [Nonempty X] (b : a.Potential)
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    {β : ℝ} (pos : 0 < β) (lt : β < 1) :
    (NormalizedChart.chart b ν hd hb hn pos lt).SmoothGeometry :=
  ⟨hb, fun h => h.property.1⟩

namespace CoverChart
variable (c : CoverChart H a ι)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem orders : ∃ q α : ℝ, 2 * (n : ℝ) < q ∧ c.lower.β < α ∧ α < 1 ∧
    α = 1 - 2 * (n : ℝ) / q :=
  ComplexCover.morrey_orders c.dim c.lower.pos c.lower.lt

/-- Read the scalar, its gradient and its Hessian on the actual pieces
used by the restart coordinates. -/
noncomputable def potentialNorm (α : ℝ) (h : H) : ℝ :=
  ComplexCover.Partition.holderNorm c.distance.chartBiLip (c.potential_c3 h)
    c.coordinates.pieces α

-- The external statement is an interface to the criterion. In
-- dimension one the bound comes from the scalar Poisson equation.
theorem chenHe {q α : ℝ}
    (norm : ∀ h, c.family.b.aubinMabuchi ν (c.family.u h) (c.family.φ h) = 0)
    (sm : c.SmoothGeometry)
    (gain : c.family.b.PotentialEstimate ν q α c.distance.chartBiLip c.coordinates.pieces) :
    Kahler.External.ChenHe n q α (c.family.background ν) c.potentialNorm := by
  intro _ C
  obtain ⟨L,_,bound⟩ := gain C
  refine ⟨L,fun h cap => bound _ _ (c.family.represents h) (sm.smooth h) (norm h) ?_
    (c.potential_c3 h)⟩
  rw [ContinuationEstimates.Static.length_density_fixed]
  exact cap

end CoverChart
end PCF.Flow
