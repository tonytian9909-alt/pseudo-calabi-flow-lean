module

public import Kahler.BallRefinement
public import Kahler.Energy.CoverAubinDensity
public import Kahler.CoverResolvent

/-! # Scalar operators under refinement of complex coordinates

The pressure equation uses the Laplacian of a scalar and the trace of the
background Ricci form in a second metric. Both quantities are unchanged
on the base, even when the chart chosen at each point has changed.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Rechart
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff ComplexOrder

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J) {i : J} {y : ι → ℂ} {f : M → ℝ}

theorem twice (hf : a.Twice f) : r.atlas.Twice f :=
  fun i => (hf (r.old i)).comp (((r.hol i).of_le (by simp)).restrict_scalars ℝ).contDiffOn
    fun _ hy => r.mem hy

variable [DecidableEq ι] (b u : a.Potential)

theorem hessian (hf : a.Twice f) (hy : y ∈ (r.atlas.e i).source) :
    gram X Y (complexify (f ∘ r.atlas.e i)) y =
      jac (r.change i) y * gram X Y (complexify (f ∘ a.e (r.old i))) (r.change i y) *
        (jac (r.change i) y)ᴴ :=
  gram_pullback (f := r.change i) (z := y) (b := complexify (f ∘ a.e (r.old i)))
    ((r.hol i).of_le (by simp)).contDiffAt
    ((smooth_complexify (hf (r.old i))).contDiffAt ((a.e _).open_source.mem_nhds (r.mem hy)))

theorem laplacian (hf : a.Twice f) : (r.pull b).laplacian f = b.laplacian f := by
  funext x
  have hy := r.atlas.point_mem x
  rw [← r.atlas.point_eq x, (r.pull b).laplacian_chart (r.twice hf) hy, r.apply,
    b.laplacian_chart hf (r.mem hy)]
  exact congrArg Complex.re (relative_trace_change (r.unit _ _) (r.metric b hy) (r.hessian hf hy))

theorem ricci (hy : y ∈ (r.atlas.e i).source) :
    (r.pull b).chartRicci i y =
      jac (r.change i) y * b.chartRicci (r.old i) (r.change i y) * (jac (r.change i) y)ᴴ := by
  apply ricci_pullback (f := r.change i) ((r.hol i).of_le (by simp)).contDiffAt
    (b.smooth_logDet (r.mem hy)) ((r.pull b).smooth_logDet hy)
  filter_upwards [(r.atlas.e i).open_source.mem_nhds hy] with z hz
  exact ⟨r.unit _ _, (b.metric_det_pos (r.mem hz)).ne', r.metric b hz⟩

theorem traceRicci (x : M) :
    ((r.pull b).frame (r.pull u) x).traceRicci = (b.frame u x).traceRicci := by
  have hy := r.atlas.point_mem x
  rw [← r.atlas.point_eq x, (r.pull b).traceRicci_chart (r.pull u) hy, r.apply,
    b.traceRicci_chart u (r.mem hy)]
  exact congrArg Complex.re (relative_trace_change (r.unit _ _) (r.metric u hy) (r.ricci b hy))

end Kahler.ComplexCover.Rechart
