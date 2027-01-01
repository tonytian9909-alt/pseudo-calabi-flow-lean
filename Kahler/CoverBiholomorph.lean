module

public import Kahler.CoverMap
public import Kahler.CoverMetricPull
public import Kahler.CoverResolvent

/-! # Naturality for a holomorphic change of variables on a complex cover

Scalar regularity and mixed Hessians use the local map alone. If the
metric is pulled back by that map, the Laplacian commutes with pullback
and the Ricci form has the same change of frame as the metric.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Filter Matrix ComplexCoordinates ComplexHessian MatrixCalculus
open PotentialChart (complexify smooth_complexify)
open scoped Topology ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {σ : M → M} {i j : κ} {y : ι → ℂ} {f : M → ℝ}

namespace MapsHolomorphically
variable (h : a.MapsHolomorphically σ)
include h

theorem regular {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (hf : ∀ i, ContDiffOn ℝ k (f ∘ a.e i) (a.e i).source) :
    ∀ i, ContDiffOn ℝ k ((f ∘ σ) ∘ a.e i) (a.e i).source := by
  intro i y hy
  obtain ⟨j,hz⟩ := a.covers (σ (a.e i y))
  have c := (hf j).contDiffAt ((a.e j).open_source.mem_nhds ((a.e j).map_target hz))
  have d := ((h.smooth hy hz).restrict_scalars ℝ).of_le hk
  refine ((c.comp y d).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [h.chart_local hy hz] with z hz'
  exact congrArg f hz'.symm

theorem twice (hf : a.Twice f) : a.Twice (f ∘ σ) :=
  h.regular (by simp) hf

theorem hessian (hf : a.Twice f) (hy : y ∈ (a.e i).source)
    (hz : σ (a.e i y) ∈ (a.e j).target) :
    gram X Y (complexify ((f ∘ σ) ∘ a.e i)) y =
      jac (a.inCharts σ i j) y * gram X Y (complexify (f ∘ a.e j)) (a.inCharts σ i j y) *
        (jac (a.inCharts σ i j) y)ᴴ := by
  have c := (smooth_complexify (hf j)).contDiffAt
    ((a.e j).open_source.mem_nhds ((a.e j).map_target hz))
  apply (hol ((h.smooth hy hz).of_le (by simp))).hessian_of_germ c
  filter_upwards [h.chart_local hy hz] with z hz'
  exact congrArg (complexify f) hz'.symm

end MapsHolomorphically

namespace Potential.MetricPull
variable {b b' u u' : a.Potential} (metric : b.MetricPull b' σ)
  (h : a.MapsHolomorphically σ)
include metric h

open scoped ComplexOrder in
theorem ricci (hy : y ∈ (a.e i).source) (hz : σ (a.e i y) ∈ (a.e j).target) :
    b'.chartRicci i y =
      jac (a.inCharts σ i j) y * b.chartRicci j (a.inCharts σ i j y) *
        (jac (a.inCharts σ i j) y)ᴴ := by
  apply ricci_pullback ((h.smooth hy hz).of_le (by simp))
    (b.smooth_logDet ((a.e j).map_target hz)) (b'.smooth_logDet hy)
  filter_upwards [(a.e i).open_source.mem_nhds hy,
    (h.continuous.continuousAt.comp ((a.e i).continuousAt hy)).eventually
      ((a.e j).open_target.mem_nhds hz)] with z hs ht
  exact ⟨h.unit hs ht, (b.metric_det_pos ((a.e j).map_target ht)).ne', metric hs ht⟩

theorem segmentPull (second : u.MetricPull u' σ) : b.SegmentPull u b' u' σ := by
  apply SegmentPull.congruence_iff.mpr
  intro x
  obtain ⟨j,hz⟩ := a.covers (σ (a.e (a.index x) (a.point x)))
  have hy := a.point_mem x
  exact ⟨_,_,_,_,hy,(a.e j).map_target hz,a.point_eq x,
    ((a.e j).right_inv hz).trans (congrArg σ (a.point_eq x)),_,h.unit hy hz,
    metric hy hz,second hy hz,metric.ricci h hy hz⟩

theorem traceRicci (x : M) :
    (b'.frame b' x).traceRicci = (b.frame b (σ x)).traceRicci :=
  (metric.segmentPull h metric).traceRicci_eq x

theorem laplacian (hf : a.Twice f) (x : M) :
    b'.laplacian (f ∘ σ) x = b.laplacian f (σ x) := by
  obtain ⟨j,hz⟩ := a.covers (σ (a.e (a.index x) (a.point x)))
  have hy := a.point_mem x
  have he := ((a.e j).right_inv hz).trans (congrArg σ (a.point_eq x))
  rw [← he, b.laplacian_chart hf ((a.e j).map_target hz)]
  exact congrArg Complex.re (relative_trace_change (h.unit hy hz) (metric hy hz)
    (h.hessian hf hy hz))

end Potential.MetricPull
end Kahler.ComplexCover
