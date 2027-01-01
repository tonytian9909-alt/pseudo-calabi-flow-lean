module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! # Local vector fields in an extended chart

Pulling a model field back along the chosen chart gives its prescribed
components on the whole chart source. This computes the Lie bracket
at the center using only the germ of each model field there.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Bundle Filter Set VectorField
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The model field V expressed in the chart centered at x. -/
def chartVector (x : M) (V : E → E) : ∀ y : M, TangentSpace I y :=
  mpullback I 𝓘(ℝ,E) (extChartAt I x) V

variable [IsManifold I 1 M]

theorem chartVector_self (x : M) (V : E → E) :
    tangentSpaceCastModel I x (chartVector I x V x) = V (extChartAt I x x) := by
  unfold chartVector mpullback
  erw [mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  rfl

theorem chartVector_trivialization {x y : M} (hy : y ∈ (chartAt H x).source) (V : E → E) :
    (trivializationAt E (TangentSpace I) x (chartVector I x V y)).2 = V (extChartAt I x y) := by
  have mem : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := hy
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ mem,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  have src : y ∈ (extChartAt I x).source := by simpa using hy
  exact ((isInvertible_mfderiv_extChartAt src).inverse_apply_eq.mp
    (show chartVector I x V y = chartVector I x V y from rfl)).symm

theorem mdifferentiableAt_chartVector {x : M} {V : E → E}
    (h : DifferentiableAt ℝ V (extChartAt I x x)) :
    MDiffAt (T% (chartVector I x V)) x := by
  rw [mdifferentiableAt_section_iff]
  have d := (mdifferentiableAt_iff_differentiableAt.mpr h).comp x
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x))
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  exact chartVector_trivialization I hy V

variable [I.Boundaryless]

/-- In the model chart the pullback by the inverse parametrization
recovers V in a neighborhood of the coordinate point. -/
theorem chartVector_inChart (x : M) (V : E → E) :
    mpullbackWithin 𝓘(ℝ,E) I (extChartAt I x).symm (chartVector I x V) (range I)
      =ᶠ[𝓝 (extChartAt I x x)] V := by
  have mem := extChartAt_target_mem_nhdsWithin (I := I) x
  rw [I.range_eq_univ, nhdsWithin_univ] at mem
  filter_upwards [mem] with y hy
  rw [mpullbackWithin_apply]
  unfold chartVector mpullback
  erw [← (isInvertible_mfderivWithin_extChartAt_symm hy).inverse_comp_apply_of_right,
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy, ContinuousLinearMap.inverse_id]
  exact congrArg V ((extChartAt I x).right_inv hy)

/-- Both fields may vary. No second derivative of the chart is needed
to compute the bracket in the chart where the fields were defined. -/
theorem chartVector_lieBracket (x : M) (U V : E → E) :
    tangentSpaceCastModel I x (mlieBracket I (chartVector I x U) (chartVector I x V) x) =
      lieBracket ℝ U V (extChartAt I x x) := by
  erw [← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id, preimage_univ, univ_inter]
  have hu := chartVector_inChart I x U
  have hv := chartVector_inChart I x V
  rw [I.range_eq_univ] at hu hv ⊢
  erw [lieBracketWithin_univ]
  exact hu.lieBracket_vectorField_eq hv

theorem chartVector_bracket (x : M) (u : E) (V : E → E) :
    tangentSpaceCastModel I x (mlieBracket I (chartVector I x (fun _ => u))
      (chartVector I x V) x) = fderiv ℝ V (extChartAt I x x) u := by
  rw [chartVector_lieBracket]
  simp [lieBracket]

end Kahler
