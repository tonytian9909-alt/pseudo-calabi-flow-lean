module

public import Kahler.CoverIntrinsicRicci
public import Kahler.ProductGeometry.ProductCurvature
public import Kahler.CoverChartForm
public import Kahler.ProductGeometry.ProductMetricRegularity
import Mathlib.Tactic.NormNum

/-! # Intrinsic Ricci curvature on a complex cover and its product with a line

The contraction takes place on the actual tangent bundle. A constant
horizontal rescaling leaves the connection unchanged, and the line
contributes zero to the curvature trace.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle Filter
open scoped Manifold ContDiff Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}

local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)
local notation "P" => (ModelWithCorners.prod J 𝓘(ℝ))

/-- Ricci curvature of the metric with horizontal factor `l²` and a unit line. -/
def productRealRicci (hl : 0 < l) (p : M × ℝ) (v w : E × ℝ) : ℝ :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  letI := k.productTangentMetric hl
  letI : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun q : M × ℝ => TangentSpace P q) :=
    k.metricRegular_two.product hl
  manifoldRicci P p ((tangentSpaceCastModel P p).symm v) ((tangentSpaceCastModel P p).symm w)

theorem productRealRicci_eq (hl : 0 < l) (p : M × ℝ) (v w : E × ℝ) :
    k.productRealRicci hl p v w = k.realRicci p.1 v.1 w.1 := by
  let := a.realAtlas
  let := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  let := k.tangentMetric
  let := k.productTangentMetric hl
  let _ : IsContMDiffRiemannianBundle J 2 E (fun y : M => TangentSpace J y) := k.metricRegular_two
  let _ : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun q : M × ℝ => TangentSpace P q) :=
    k.metricRegular_two.product hl
  have eq := manifoldRicci_eq P p ((tangentSpaceCastModel P p).symm v)
    ((tangentSpaceCastModel P p).symm w)
  rw [k.product_chartForm_eq_pullback hl p, k.product_chart_point,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at eq
  have split := ricciContraction_product hl
    ((eventually_mem_set.mpr (extChartAt_target_mem_nhds (I := J) p.1)).mono
      fun _ h => chartForm_pos J h) (contDiffAt_chartForm J (n := 2) p.1) p.2 v w
  rw [k.chartForm_eq] at split
  have germ := k.productPullbackMetric_eventually hl (p := (a.point p.1,p.2)) (a.point_mem p.1)
  rw [k.realRicci_eq]
  exact eq.trans ((ricciContraction_congr v w
    (germ.eventuallyEq_nhds.mono fun _ h => christoffel_congr h)).trans split)

end Kahler.ComplexCover.Potential
