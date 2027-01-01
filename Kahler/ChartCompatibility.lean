module

public import Kahler.ChartFormRegular
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-! # Differentiating the metric in the coordinate frame

Metric compatibility controls the derivative of the pairing on two
fixed coordinate vectors. The frame itself generally varies on M.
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

theorem chartForm_deriv (x : M) (u w : E) (v : TangentSpace I x) :
    fderiv ℝ (chartForm I x) (extChartAt I x x) (tangentSpaceCastModel I x v) u w =
    mvfderiv I (fun y =>
      ⟪chartVector I x (fun _ => u) y, chartVector I x (fun _ => w) y⟫) x v := by
  let X (a : E) := chartVector I x (fun _ => a)
  have d (a : E) := mdifferentiableAt_chartVector I (x := x) (differentiableAt_const a)
  have h : MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪X u y, X w y⟫) x :=
    MDifferentiableAt.inner_bundle (E := fun y : M => TangentSpace I y) (d u) (d w)
  have e : (fun y => ⟪X u y, X w y⟫) ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
      fun z => chartForm I x z u w := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    exact chartVector_inner I hz (fun _ => u) (fun _ => w)
  have db := differentiableAt_chartForm I x
  rw [show mvfderiv I (fun y => ⟪X u y,X w y⟫) x v =
    fderiv ℝ ((fun y => ⟪X u y,X w y⟫) ∘ (extChartAt I x).symm) (extChartAt I x x)
      (tangentSpaceCastModel I x v) by
        rw [mvfderiv, h.mfderiv, I.range_eq_univ, fderivWithin_univ]
        rfl, e.fderiv_eq]
  rw [fderiv_clm_apply (db.clm_apply (differentiableAt_const u)) (differentiableAt_const w),
    fderiv_clm_apply db (differentiableAt_const u)]
  simp

theorem chartForm_compatible {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hc : cov.IsMetricCompatible (M := M) (V := TangentSpace I)) (x : M) (V : E → E) (u w : E) :
    fderiv ℝ (chartForm I x) (extChartAt I x x) (V (extChartAt I x x)) u w =
      ⟪cov (chartVector I x (fun _ => u)) x (chartVector I x V x),
        chartVector I x (fun _ => w) x⟫ +
      ⟪chartVector I x (fun _ => u) x,
        cov (chartVector I x (fun _ => w)) x (chartVector I x V x)⟫ := by
  rw [← chartVector_self I x V, chartForm_deriv]
  exact hc.mvfderiv_inner_eq _ (mdifferentiableAt_chartVector I (differentiableAt_const u))
    (mdifferentiableAt_chartVector I (differentiableAt_const w))

end Kahler
