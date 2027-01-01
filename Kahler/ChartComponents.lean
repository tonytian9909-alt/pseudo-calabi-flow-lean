module

public import Kahler.ChartFormRegular

/-! # Components of a tangent field in a preferred chart

Trivialize the field before composing with the chart parametrization.
This gives an ordinary vector-valued function whose associated local
field agrees with the original one on the whole chart source.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Manifold
open scoped Manifold Topology ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

def chartComponents (x : M) (V : ∀ y : M, TangentSpace I y) : E → E :=
  (fun y => (trivializationAt E (TangentSpace I) x (V y)).2) ∘ (extChartAt I x).symm

theorem chartVector_components_of_mem {x y : M} (hy : y ∈ (chartAt H x).source)
    (V : ∀ t : M, TangentSpace I t) :
    chartVector I x (chartComponents I x V) y = V y := by
  have mem : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := hy
  have src : y ∈ (extChartAt I x).source := by simpa using hy
  apply ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ y mem).injective
  exact (chartVector_trivialization I hy _).trans
    (congrArg (fun t => (trivializationAt E (TangentSpace I) x (V t)).2)
      ((extChartAt I x).left_inv src))

theorem chartVector_components (x : M) (V : ∀ y : M, TangentSpace I y) :
    ∀ᶠ y in 𝓝 x, chartVector I x (chartComponents I x V) y = V y :=
  ((chartAt H x).open_source.eventually_mem (mem_chart_source H x)).mono
    fun _ h => chartVector_components_of_mem I h V

theorem chartComponents_self (x : M) (V : ∀ y : M, TangentSpace I y) :
    chartComponents I x V (extChartAt I x x) = tangentSpaceCastModel I x (V x) := by
  rw [← chartVector_self I x (chartComponents I x V), (chartVector_components I x V).self_of_nhds]

variable [I.Boundaryless] {x : M} {V : ∀ y : M, TangentSpace I y}

theorem differentiableAt_chartComponents (h : MDiffAt (T% V) x) :
    DifferentiableAt ℝ (chartComponents I x V) (extChartAt I x x) := by
  rw [mdifferentiableAt_section_iff,
    mdifferentiableAt_iff_source_of_mem_source (mem_chart_source H x), I.range_eq_univ,
    mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt] at h
  exact h

theorem contDiffAt_chartComponents {n : ℕ∞ω}
    (h : ContMDiffAt I (I.prod 𝓘(ℝ,E)) n (T% V) x) :
    ContDiffAt ℝ n (chartComponents I x V) (extChartAt I x x) := by
  rw [contMDiffAt_section_iff, contMDiffAt_iff_source, I.range_eq_univ,
    contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_univ] at h
  exact h

end Kahler
