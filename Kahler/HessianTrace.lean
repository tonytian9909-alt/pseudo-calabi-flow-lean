module

public import Kahler.Covariant.CovariantDivergence
public import Kahler.IntrinsicGradient
public import Kahler.CoordinateLaplacian
import Kahler.MetricGradientRegular
import Mathlib.Tactic.NormNum

/-! # The trace of the covariant Hessian equals the coordinate Laplacian

Differentiate the metric gradient using mathlib's Levi-Civita connection
on the tangent bundle. The trace is independent of the real basis used
to compute the volume density. Only local C² regularity is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [g : RiemannianBundle (fun x : M => TangentSpace I x)]

open CovariantDerivative
variable [I.Boundaryless] [IsManifold I 2 M] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- The raised Hessian, as an endomorphism of a single tangent space. -/
def raisedHessian (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  leviCivitaConnection I M (tangentGradient I f) x

def hessianTrace (f : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (raisedHessian I f x).toLinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M} {f : M → ℝ}

theorem tangentGradient_chart_regular
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    let V z := metricGradient (chartForm I x z) (fderiv ℝ (f ∘ (extChartAt I x).symm) z)
    DifferentiableAt ℝ V (extChartAt I x x) ∧
      ∀ᶠ y in 𝓝 x, tangentGradient I f y = chartVector I x V y := by
  let V z := metricGradient (chartForm I x z) (fderiv ℝ (f ∘ (extChartAt I x).symm) z)
  have hv : DifferentiableAt ℝ V (extChartAt I x x) :=
    differentiableAt_metricGradient
      ((eventually_mem_set.mpr (extChartAt_target_mem_nhds (I := I) x)).mono
        fun _ hz => chartForm_pos I hz)
      (differentiableAt_chartForm I x)
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have germ := tangentGradient_in_chart I (x := x) (f := f)
    ((hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num))
  exact ⟨hv, germ⟩

theorem mdifferentiableAt_tangentGradient
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    MDiffAt (T% (tangentGradient I f)) x := by
  obtain ⟨hv,germ⟩ := tangentGradient_chart_regular I hf
  exact (mdifferentiableAt_chartVector I hv).congr_of_eventuallyEq
    (germ.mono fun _ h => by simp only [h])

theorem hessianTrace_eq_coordinateLaplacian (b : Module.Basis ι ℝ E)
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    hessianTrace I f x =
      coordinateLaplacian (chartForm I x) (gramDensity b (chartForm I x))
        (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  obtain ⟨hv,germ⟩ := tangentGradient_chart_regular I hf
  have dV := mdifferentiableAt_chartVector I hv
  have dg := mdifferentiableAt_tangentGradient I hf
  have eq := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    dg dV univ_mem germ
  rw [hessianTrace, raisedHessian, eq]
  exact trace_covariant_chartVector I b (isLeviCivitaConnection_leviCivitaConnection I) hv

end Kahler
