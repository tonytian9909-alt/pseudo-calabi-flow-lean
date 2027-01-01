module

public import Kahler.HessianTrace
import Kahler.ChartFrame
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum

/-! # The covariant Hessian as a symmetric pairing

Metric compatibility differentiates the pairing of the gradient with
a local field. In a coordinate frame the two ordinary derivatives
commute, and torsion freeness makes the connection correction symmetric.
-/
@[expose] public section
namespace Kahler
open Bundle Filter Set Manifold CovariantDerivative
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  {x : M} {f : M → ℝ}

/-- Two successive derivatives along chart-constant fields give the
ordinary second derivative in the chart. No metric is involved. -/
theorem second_chartVector [I.Boundaryless] [IsManifold I 1 M]
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) (u v : E) :
    mvfderiv I (fun y => mvfderiv I f y (chartVector I x (fun _ => v) y))
      x (chartVector I x (fun _ => u) x) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) u v := by
  let e := extChartAt I x
  let D (y : M) := mvfderiv I f y (chartVector I x (fun _ => v) y)
  have eq : D ∘ e.symm =ᶠ[𝓝 (e x)] fun z => fderiv ℝ (f ∘ e.symm) z v := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x, hf.eventually (by simp)] with z hz h
    dsimp only [D, Function.comp_apply, e]
    rw [chartVector_param I hz]
    exact (param_differential I hz (h.differentiableAt (by norm_num)) v).symm
  have d := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (D ∘ e.symm) (e x) :=
    (d.clm_apply (differentiableAt_const v)).congr_of_eventuallyEq eq
  have key := param_differential I (x := x) (f := D) (mem_extChartAt_target x) hd u
  rw [← chartVector_param I (mem_extChartAt_target x) (fun _ => u),
    (extChartAt I x).left_inv (mem_extChartAt_source x), eq.fderiv_eq,
    fderiv_clm_apply d (differentiableAt_const v)] at key
  simpa [D] using key.symm

variable [g : RiemannianBundle (fun x : M => TangentSpace I x)] [FiniteDimensional ℝ E]

/-- Raising a real differential gives its inner-product representative. -/
theorem tangentGradient_inner (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    ⟪tangentGradient I f x, v⟫ = mvfderiv I f x v := by
  rw [real_inner_comm]
  exact metricGradient_apply (B := g.g.inner x)
    (fun _ hv => real_inner_self_pos.mpr hv) (mvfderiv I f x) v

variable [I.Boundaryless] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- Only the field being differentiated needs to be differentiable. -/
theorem raisedHessian_pairing
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x))
    (X : ∀ y : M, TangentSpace I y) {Y : ∀ y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) :
    ⟪raisedHessian I f x (X x), Y x⟫ =
      mvfderiv I (fun y => mvfderiv I f y (Y y)) x (X x) -
      mvfderiv I f x (leviCivitaConnection I M Y x (X x)) := by
  have h := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X
    (mdifferentiableAt_tangentGradient I hf) hY
  simp only [tangentGradient_inner] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem raisedHessian_symm
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x))
    (u v : TangentSpace I x) :
    ⟪raisedHessian I f x u, v⟫ = ⟪raisedHessian I f x v, u⟫ := by
  let X (w : E) := chartVector I x (fun _ => w)
  have reg (w : E) : MDiffAt (T% (X w)) x :=
    mdifferentiableAt_chartVector I (differentiableAt_const w)
  have atCenter (w : TangentSpace I x) : X (tangentSpaceCastModel I x w) x = w :=
    frameExtension_self I x w
  suffices ∀ a b : E, ⟪raisedHessian I f x (X a x), X b x⟫ =
      ⟪raisedHessian I f x (X b x), X a x⟫ by
    simpa only [atCenter] using this (tangentSpaceCastModel I x u) (tangentSpaceCastModel I x v)
  intro a b
  have tors := (torsion_eq_zero_iff _).mp (torsion_leviCivitaConnection_eq_zero I)
    (reg a) (reg b)
  rw [const_chartVector_bracket I (mem_extChartAt_source x), sub_eq_zero] at tors
  rw [raisedHessian_pairing I hf (X a) (reg b), raisedHessian_pairing I hf (X b) (reg a),
    tors, second_chartVector I hf a b, second_chartVector I hf b a,
    hf.isSymmSndFDerivAt (by simp) a b]

theorem raisedHessian_isSymmetric
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    (raisedHessian I f x).toLinearMap.IsSymmetric := by
  intro u v
  exact (raisedHessian_symm I hf u v).trans (real_inner_comm _ _)

theorem raisedHessian_isSelfAdjoint
    (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    IsSelfAdjoint (raisedHessian I f x) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (raisedHessian_isSymmetric I hf)

end Kahler
