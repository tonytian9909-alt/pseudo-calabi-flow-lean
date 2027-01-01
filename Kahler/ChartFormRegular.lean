module

public import Kahler.ChartInner
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Regularity of a Riemannian metric in extended coordinates

Evaluate the metric on the coordinate vector fields of two fixed
model vectors. In finite dimensions their pairings detect regularity
of the entire bilinear form.
-/
@[expose] public section
namespace Kahler
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffAt_chartVector [IsManifold I 1 M] {n : ℕ∞ω} {x : M} {V : E → E}
    (h : ContDiffAt ℝ n V (extChartAt I x x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ,E)) n (T% (chartVector I x V)) x := by
  rw [contMDiffAt_section_iff]
  refine (h.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  exact chartVector_trivialization I hy V

variable [g : RiemannianBundle (fun x : M => TangentSpace I x)] [I.Boundaryless]
  [IsManifold I 2 M] [FiniteDimensional ℝ E]

theorem contDiffAt_chartForm {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I n E (fun x : M => TangentSpace I x)] (x : M) :
    ContDiffAt ℝ n (chartForm I x) (extChartAt I x x) := by
  rw [← contDiffWithinAt_univ]
  refine contDiffWithinAt_clm_apply.mpr fun v => contDiffWithinAt_clm_apply.mpr fun w => ?_
  have field (u : E) := contMDiffAt_chartVector I (n := n) (x := x) (contDiffAt_const (c := u))
  have pair : ContMDiffAt I 𝓘(ℝ) n
      (fun y => ⟪chartVector I x (fun _ => v) y, chartVector I x (fun _ => w) y⟫) x :=
    ContMDiffAt.inner_bundle (E := fun y : M => TangentSpace I y) (field v) (field w)
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt, I.range_eq_univ,
    contDiffWithinAt_univ] at pair
  refine (pair.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
  exact (chartVector_inner I hz (fun _ => v) (fun _ => w)).symm

theorem differentiableAt_chartForm
    [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)] (x : M) :
    DifferentiableAt ℝ (chartForm I x) (extChartAt I x x) :=
  (contDiffAt_chartForm I (n := 1) x).differentiableAt one_ne_zero

end Kahler
