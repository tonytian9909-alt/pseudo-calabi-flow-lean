module

public import Kahler.ChartFrame
public import Kahler.IntrinsicGradient
public import Kahler.ChartCompatibility
public import Kahler.Christoffel

/-! # Levi-Civita connection on a fixed coordinate frame

Evaluating the Koszul formula on three coordinate fields removes all
brackets. Keeping the same chart near its center makes the resulting
formula available for further differentiation.
-/
@[expose] public section
namespace Kahler
open Bundle Filter Set Manifold CovariantDerivative
open scoped Manifold Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [g : RiemannianBundle (fun x : M => TangentSpace I x)]
  [I.Boundaryless] {x : M} {z : E}

/-- Differentiate the pairing at a point in the chart, in a fixed coordinate direction. -/
theorem chartForm_deriv_param [IsManifold I 1 M] (hz : z ∈ (extChartAt I x).target)
    (db : DifferentiableAt ℝ (chartForm I x) z) (u v w : E) :
    mvfderiv I (fun y => ⟪chartVector I x (fun _ => v) y, chartVector I x (fun _ => w) y⟫)
      ((extChartAt I x).symm z) (chartVector I x (fun _ => u) ((extChartAt I x).symm z)) =
      fderiv ℝ (chartForm I x) z u v w := by
  let D (y : M) := ⟪chartVector I x (fun _ => v) y, chartVector I x (fun _ => w) y⟫
  have eq : D ∘ (extChartAt I x).symm =ᶠ[𝓝 z] fun r => chartForm I x r v w := by
    filter_upwards [extChartAt_target_mem_nhds' hz] with r hr
    exact chartVector_inner I hr (fun _ => v) (fun _ => w)
  have dv := db.clm_apply (differentiableAt_const v)
  have hd : DifferentiableAt ℝ (D ∘ (extChartAt I x).symm) z :=
    (dv.clm_apply (differentiableAt_const w)).congr_of_eventuallyEq eq
  have key := param_differential I (f := D) hz hd u
  rw [← chartVector_param I hz (fun _ => u), eq.fderiv_eq,
    fderiv_clm_apply dv (differentiableAt_const w),
    fderiv_clm_apply db (differentiableAt_const v)] at key
  simpa [D] using key.symm

variable [IsManifold I 2 M] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

theorem leviCivita_chartVector_const_param (hz : z ∈ (extChartAt I x).target)
    (db : DifferentiableAt ℝ (chartForm I x) z) (u v : E) :
    leviCivitaConnection I M (chartVector I x (fun _ => v)) ((extChartAt I x).symm z)
      (chartVector I x (fun _ => u) ((extChartAt I x).symm z)) =
    chartVector I x (fun r => christoffel (chartForm I x) r u v) ((extChartAt I x).symm z) := by
  have src := (extChartAt I x).map_target hz
  have d (a : E) := mdifferentiableAt_const_chartVector I src a
  have inv := isInvertible_mfderivWithin_extChartAt_symm hz
  rw [I.range_eq_univ, mfderivWithin_univ] at inv
  apply ext_inner_left ℝ
  intro a
  obtain ⟨p, rfl⟩ := inv.surjective a
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ,E) z).symm.surjective p
  rw [← chartVector_param I hz (fun _ => w), chartVector_inner I hz,
    christoffel_pair (chartForm_pos I hz), leviCivitaConnection_apply_inner_right I (d w) (d v) (d u)]
  have flip : (fun y => ⟪chartVector I x (fun _ => w) y, chartVector I x (fun _ => u) y⟫) =
      (fun y => ⟪chartVector I x (fun _ => u) y, chartVector I x (fun _ => w) y⟫) := by
    funext y
    exact real_inner_comm _ _
  simp only [const_chartVector_bracket I src, inner_zero_right, sub_zero, add_zero]
  rw [flip, chartForm_deriv_param I hz db u v w, chartForm_deriv_param I hz db v u w,
    chartForm_deriv_param I hz db w u v]

/-- The connection of two fixed coordinate fields agrees near the chart center
with the coordinate field given by the Christoffel symbols. -/
theorem leviCivita_chartVector_const (x : M) :
    ∀ᶠ y in 𝓝 x, ∀ u v : E, leviCivitaConnection I M (chartVector I x (fun _ => v)) y
      (chartVector I x (fun _ => u) y) =
    chartVector I x (fun z => christoffel (chartForm I x) z u v) y := by
  have near := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).continuousAt
  have db := (contDiffAt_chartForm I (n := 1) x).eventually (by simp)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x, near.eventually db] with y hy dy
  intro u v
  have eq := leviCivita_chartVector_const_param I ((extChartAt I x).map_source hy)
    (dy.differentiableAt one_ne_zero) u v
  rwa [(extChartAt I x).left_inv hy] at eq

end Kahler
