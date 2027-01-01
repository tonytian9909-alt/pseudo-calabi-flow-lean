module

public import Kahler.ChartInner

/-! # Vector fields in a fixed chart away from its center

Pullback regularity and naturality of the Lie bracket apply on the
whole chart source. In particular the coordinate fields commute there.
-/
@[expose] public section
namespace Kahler
open Bundle Manifold VectorField
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- Extend a tangent vector with constant components in the preferred chart. -/
noncomputable def frameExtension (x : M) (v : TangentSpace I x) : ∀ y : M, TangentSpace I y :=
  chartVector I x (fun _ => tangentSpaceCastModel I x v)

theorem frameExtension_self [IsManifold I 1 M] (x : M) (v : TangentSpace I x) : frameExtension I x v x = v :=
  (tangentSpaceCastModel I x).injective (chartVector_self I x _)

private theorem model_field_diff {V : E → E} {z : E} (h : DifferentiableAt ℝ V z) :
    MDiffAt (T% (show ∀ p : E, TangentSpace 𝓘(ℝ,E) p from V)) z := by
  rw [mdifferentiableAt_section_iff]
  simpa using mdifferentiableAt_iff_differentiableAt.mpr h

variable [IsManifold I 2 M] [CompleteSpace E] {x y : M}

theorem mdifferentiableAt_chartVector_of_mem (hy : y ∈ (extChartAt I x).source)
    {V : E → E} (h : DifferentiableAt ℝ V (extChartAt I x y)) :
    MDiffAt (T% (chartVector I x V)) y := by
  have c : ContMDiffAt I 𝓘(ℝ,E) 2 (extChartAt I x) y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  exact MDifferentiableAt.mpullback_vectorField (model_field_diff h) c
    (isInvertible_mfderiv_extChartAt hy) le_rfl

theorem mdifferentiableAt_const_chartVector (hy : y ∈ (extChartAt I x).source) (v : E) :
    MDiffAt (T% (chartVector I x (fun _ => v))) y :=
  mdifferentiableAt_chartVector_of_mem I hy (differentiableAt_const v)

theorem chartVector_bracket_of_mem (hy : y ∈ (extChartAt I x).source)
    {U V : E → E} (hu : DifferentiableAt ℝ U (extChartAt I x y))
    (hv : DifferentiableAt ℝ V (extChartAt I x y)) :
    mlieBracket I (chartVector I x U) (chartVector I x V) y =
      chartVector I x (lieBracket ℝ U V) y := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have c : ContMDiffAt I 𝓘(ℝ,E) 2 (extChartAt I x) y :=
    contMDiffAt_extChartAt' (by simpa using hy)
  have key := mpullback_mlieBracket (model_field_diff hu) (model_field_diff hv) c (by simp)
  erw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin,
    lieBracketWithin_univ] at key
  exact key.symm

theorem const_chartVector_bracket (hy : y ∈ (extChartAt I x).source) (u v : E) :
    mlieBracket I (chartVector I x (fun _ => u)) (chartVector I x (fun _ => v)) y = 0 := by
  rw [chartVector_bracket_of_mem I hy (differentiableAt_const u) (differentiableAt_const v)]
  have zero : lieBracket ℝ (fun _ : E => u) (fun _ => v) = 0 := by
    funext z
    simp [lieBracket]
  rw [zero]
  exact congrFun (mpullback_zero (I := I) (I' := 𝓘(ℝ,E)) (f := extChartAt I x)) y

end Kahler
