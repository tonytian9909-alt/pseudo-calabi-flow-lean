module

public import Kahler.MetricRegularity
public import Kahler.SmoothPotential
public import Kahler.AtlasSmooth

/-! # Smooth potentials give smooth Riemannian metrics -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus
open scoped Manifold ContDiff Matrix.Norms.Operator

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential}

/-- All orders in every local potential suffice for smoothness of the
intrinsic bilinear form, with no additional atlas hypothesis. -/
theorem Smooth.metricRegular (h : k.Smooth) : k.MetricRegular ∞ := by
  refine k.metricRegular_of_local ?_ a.contMDiffOn_coord_smooth
  intro i y hy
  have d := (PotentialChart.smooth_complexify (h i)).contDiffAt ((a.e i).open_source.mem_nhds hy)
  exact realMetricForm_contDiffAt (contDiffAt_entries.mp
    (ComplexHessian.contDiff_gram (m := ∞) ComplexCoordinates.X ComplexCoordinates.Y d (by simp)))

end Kahler.ComplexCover.Potential
