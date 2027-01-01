module

public import Kahler.ChartInner
public import Kahler.MetricGradient
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Tangent gradient in a fixed chart

The gradient is defined by the inner product on each tangent space.
Its chart description holds near the center, so the vector field itself
can be differentiated. No derivatives of the metric enter this step.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [g : RiemannianBundle (fun x : M => TangentSpace I x)]

/-- Raise the differential on the actual tangent fiber. -/
def tangentGradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  metricGradient (g.g.inner x) (mvfderiv I f x)

variable [I.Boundaryless] [IsManifold I 1 M] {x : M} {z : E} {f : M → ℝ}

omit g [I.Boundaryless] in
theorem mdifferentiableAt_of_param (hz : z ∈ (extChartAt I x).target)
    (h : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) z) :
    MDifferentiableAt I 𝓘(ℝ) f ((extChartAt I x).symm z) := by
  let e := extChartAt I x
  have src := e.map_target hz
  have h' : DifferentiableAt ℝ (f ∘ e.symm) (e (e.symm z)) := by rwa [e.right_inv hz]
  have c := (mdifferentiableAt_iff_differentiableAt.mpr h').comp (e.symm z)
    (mdifferentiableAt_extChartAt (I := I) (x := x) (by simpa [e] using src))
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds' src] with y hy
  exact congrArg f (e.left_inv hy).symm

omit g in
theorem param_differential (hz : z ∈ (extChartAt I x).target)
    (h : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) z) (u : E) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) z u =
      mvfderiv I f ((extChartAt I x).symm z)
        (mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z ((tangentSpaceCastModel 𝓘(ℝ,E) z).symm u)) := by
  have d := mdifferentiableWithinAt_extChartAt_symm hz
  rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at d
  rw [← mvfderiv_comp_apply z (mdifferentiableAt_of_param I hz h) d, mvfderiv_eq_fderiv]
  rfl

variable [FiniteDimensional ℝ E]

theorem tangentGradient_param (hz : z ∈ (extChartAt I x).target)
    (h : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) z) :
    tangentGradient I f ((extChartAt I x).symm z) =
      chartVector I x (fun w => metricGradient (chartForm I x w)
        (fderiv ℝ (f ∘ (extChartAt I x).symm) w)) ((extChartAt I x).symm z) := by
  rw [tangentGradient, chartVector_param I hz]
  apply metricGradient_eq (fun _ hv => real_inner_self_pos.mpr hv)
  have inv := isInvertible_mfderivWithin_extChartAt_symm hz
  rw [I.range_eq_univ, mfderivWithin_univ] at inv
  intro v
  obtain ⟨w,rfl⟩ := inv.surjective v
  obtain ⟨u,rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ,E) z).symm.surjective w
  rw [← param_differential I hz h]
  exact metricGradient_apply (chartForm_pos I hz) _ _

theorem tangentGradient_in_chart
    (h : ∀ᶠ z in 𝓝 (extChartAt I x x), DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) z) :
    ∀ᶠ y in 𝓝 x, tangentGradient I f y =
      chartVector I x (fun w => metricGradient (chartForm I x w)
        (fderiv ℝ (f ∘ (extChartAt I x).symm) w)) y := by
  have near := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).continuousAt
  filter_upwards [extChartAt_source_mem_nhds (I := I) x, near.tendsto.eventually h] with y hy dy
  have eq := tangentGradient_param I ((extChartAt I x).map_source hy) dy
  rwa [(extChartAt I x).left_inv hy] at eq

end Kahler
