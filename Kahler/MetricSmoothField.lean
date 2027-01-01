module

public import Kahler.SmoothPotential
public import Kahler.CoverRicci

/-! # Smooth metric and Ricci matrices in a fixed chart

Both fields use the matrix operator norm. All differentiability statements
are local to the open chart source.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open ComplexHessian
open scoped ContDiff Matrix.Norms.Operator

variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X]
  {a : ComplexCover I κ X} {b : a.Potential} {i : κ} {z : I → ℂ}

theorem Smooth.chart_metric (hb : b.Smooth) (hz : z ∈ (a.e i).source) :
    ContDiffAt ℝ ∞ (b.metric i) z :=
  contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y
    ((PotentialChart.smooth_complexify (hb i)).contDiffAt ((a.e i).open_source.mem_nhds hz))
    (by simp)

theorem Smooth.chart_ricci (hb : b.Smooth) (hz : z ∈ (a.e i).source) :
    ContDiffAt ℝ ∞ (b.chartRicci i) z :=
  (contDiff_gram ComplexCoordinates.X ComplexCoordinates.Y
    (b.smooth_logDet_of (m := ∞) (by simp) hz (hb i)) (m := ∞) (by simp)).neg

end Kahler.ComplexCover.Potential
