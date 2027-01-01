module

public import Kahler.ChartForm
public import Kahler.ChartVector

/-! # The pullback metric pairs local vector fields

In an extended chart on a manifold without boundary, model vectors are
pushed forward by the derivative of its parametrization. The resulting
pairing agrees on a neighborhood, as required for differentiation.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [g : RiemannianBundle (fun x : M => TangentSpace I x)]

variable [I.Boundaryless] [IsManifold I 1 M] {x : M} {z : E}

omit g in
theorem chartVector_param (hz : z ∈ (extChartAt I x).target) (V : E → E) :
    chartVector I x V ((extChartAt I x).symm z) =
      mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z ((tangentSpaceCastModel 𝓘(ℝ,E) z).symm (V z)) := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz
  rw [I.range_eq_univ, mfderivWithin_univ] at h
  unfold chartVector VectorField.mpullback
  erw [(isInvertible_mfderiv_extChartAt ((extChartAt I x).map_target hz)).inverse_apply_eq,
    ← ContinuousLinearMap.comp_apply, h]
  exact congrArg V ((extChartAt I x).right_inv hz)

theorem chartForm_pos (hz : z ∈ (extChartAt I x).target) (v : E) (hv : v ≠ 0) :
    0 < chartForm I x z v v := by
  have inv := isInvertible_mfderivWithin_extChartAt_symm hz
  rw [I.range_eq_univ, mfderivWithin_univ] at inv
  exact real_inner_self_pos.mpr (show mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z
    ((tangentSpaceCastModel 𝓘(ℝ,E) z).symm v) ≠ 0 from
    (map_ne_zero_iff _ inv.injective).mpr ((map_ne_zero_iff _
      (tangentSpaceCastModel 𝓘(ℝ,E) z).symm.injective).mpr hv))

theorem chartVector_inner (hz : z ∈ (extChartAt I x).target) (U V : E → E) :
    ⟪chartVector I x U ((extChartAt I x).symm z),
      chartVector I x V ((extChartAt I x).symm z)⟫ = chartForm I x z (U z) (V z) := by
  rw [chartVector_param I hz, chartVector_param I hz]
  rfl

theorem chartForm_self (x : M) (v w : TangentSpace I x) :
    chartForm I x (extChartAt I x x) (tangentSpaceCastModel I x v)
      (tangentSpaceCastModel I x w) = ⟪v,w⟫ := by
  have h := chartVector_inner I (mem_extChartAt_target x)
    (fun _ => tangentSpaceCastModel I x v) (fun _ => tangentSpaceCastModel I x w)
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at h
  have id (u : TangentSpace I x) : chartVector I x (fun _ => tangentSpaceCastModel I x u) x = u :=
    (tangentSpaceCastModel I x).injective (chartVector_self I x _)
  rw [id, id] at h
  exact h.symm

end Kahler
