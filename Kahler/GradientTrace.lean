module

public import Kahler.SpeedDual

/-! # The complex Dirichlet integrand in arbitrary holomorphic coordinates

The trace of the rank-one tensor uses the inverse of the metric in
the same chart as the derivative. There is no real-metric factor two.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (u : a.Potential) (f : M → ℝ)

theorem gradEnergy_in_chart {i : κ} {y : ι → ℂ} (hy : y ∈ (a.e i).source) :
    u.gradEnergy f (a.e i y) = u.localGradientSq (f ∘ a.e i) i y := by
  rw [← u.length_energy, u.length_chart f hy]
  exact Real.sq_sqrt (u.localGradientSq_nonneg hy (f ∘ a.e i))

/-- One representative for the coordinate trace. Its value is independent
of the chart by `gradEnergy_in_chart`. -/
theorem gradEnergy_eq_trace (x : M) :
    u.gradEnergy f x = (u.chartNormSq f (a.index x) (a.point x)).re := by
  have e := u.gradEnergy_in_chart f (a.point_mem x)
  rwa [a.point_eq, u.localGradientSq_eq_chartNormSq] at e

end Kahler.ComplexCover.Potential
