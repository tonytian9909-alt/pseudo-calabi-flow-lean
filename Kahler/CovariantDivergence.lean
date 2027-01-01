module

public import Kahler.ChartConnection
public import Kahler.GramPositive
public import Kahler.FluxTrace

/-! # Divergence from a Levi-Civita connection

In any fixed real basis the Gram density converts the trace of the
covariant derivative into the ordinary trace of a weighted flux.
This applies to every differentiable model field, including fields
that are not gradients.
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
variable [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem chartForm_density_pos [IsManifold I 1 M] (b : Module.Basis ι ℝ E) (x : M) :
    0 < gramDensity b (chartForm I x) (extChartAt I x x) := by
  apply gramDensity_pos b _ (chartForm_pos I (mem_extChartAt_target x))
  intro u v
  obtain ⟨w,rfl⟩ := (tangentSpaceCastModel I x).surjective u
  obtain ⟨a,rfl⟩ := (tangentSpaceCastModel I x).surjective v
  rw [chartForm_self, chartForm_self, real_inner_comm]

variable [IsManifold I 2 M] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

theorem trace_covariant_chartVector (b : Module.Basis ι ℝ E)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hc : cov.IsLeviCivitaConnection) {x : M} {V : E → E}
    (hv : DifferentiableAt ℝ V (extChartAt I x x)) :
    let ρ := gramDensity b (chartForm I x)
    let z := extChartAt I x x
    LinearMap.trace ℝ (TangentSpace I x) (cov (chartVector I x V) x).toLinearMap =
      LinearMap.trace ℝ E (fderiv ℝ (fun y => ρ y • V y) z).toLinearMap / ρ z := by
  have hp := chartForm_density_pos I b x
  obtain ⟨dρ, variation⟩ := gramDensity_variation b (differentiableAt_chartForm I x)
    hp (chartForm_variation I hc hv)
  rw [← trace_chartEndomorphism I x]
  exact (weighted_divergence_eq_trace dρ hp hv variation).symm

end Kahler
