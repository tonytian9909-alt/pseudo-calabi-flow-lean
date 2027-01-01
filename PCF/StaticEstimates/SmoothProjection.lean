module

public import PCF.Equation.Poisson.CanonicalFlow
public import Kahler.PoissonGauge
public import LCMA.SliceShift

/-! # The projected LCMA operator at every smooth potential

The fixed Banach spaces and transverse functional are independent of
the metric. Returning to the chart's prescribed normalization changes
neither the density nor the Laplacian. No path of solutions is used.
-/
@[expose] public section
noncomputable section
namespace PCF
open Kahler MeasureTheory

namespace Flow.CoverChart
variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (x₀ : X)

/-- Resolve at the original metric, with no normalization imposed on
its input potential. The projected range is fixed before choosing g. -/
def smoothProjection (smooth : c.SmoothGeometry) (sol : c.Solvable ν)
    (g : c.family.b.SameClass) (hg : g.val.Smooth) :
    LCMA.SlicePoisson g E (c.ev x₀).ker := by
  let := c.completeStrong
  have rep : c.family.b.Represents g.val g.property.choose := g.property.choose_spec
  have cover := c.complete _ (ComplexCover.Potential.Represents.smoothScalar rep smooth.background hg) ⟨_, rep⟩
  have h := c.family.represents cover.choose
  rw [cover.choose_spec.choose_spec] at h
  exact LCMA.SlicePoisson.of_shift
    ((c.flowSpaces ν x₀ smooth sol).projected c.ev_unit cover.choose)
    (h.zero_of_same (ComplexCover.Potential.Represents.shift rep cover.choose_spec.choose))

end Flow.CoverChart
end PCF
