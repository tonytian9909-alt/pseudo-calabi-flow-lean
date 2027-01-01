module

public import Kahler.HessianTrace
public import Kahler.CoverChartForm
public import Kahler.ProductGeometry.ProductGeometry
public import Kahler.ProductGeometry.ProductMetricRegularity
import Mathlib.Tactic.NormNum

/-! # Intrinsic Hessian trace on the scaled product

The Levi-Civita connection and the divergence formula use the same
product metric. The test function only needs joint C² regularity at
points in the test set.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle MatrixCalculus
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential) {l : ℝ}
local notation "E" => (ι → ℂ)
local notation "P" => (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ))

def productHessianTrace (hl : 0 < l) (V : M × ℝ → ℝ) (p : M × ℝ) : ℝ :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  letI := k.productTangentMetric hl
  letI : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun q : M × ℝ => TangentSpace P q) :=
    k.metricRegular_two.product hl
  hessianTrace P V p

variable {V : M × ℝ → ℝ} {S : Set (M × ℝ)}

theorem productHessianTrace_eq (hl : 0 < l) (reg : a.TwiceProductOn S V)
    {p : M × ℝ} (hp : p ∈ S) :
    k.productHessianTrace hl V p = k.productLaplacian l V p := by
  let := a.realAtlas
  let := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  let := k.productTangentMetric hl
  let _ : IsContMDiffRiemannianBundle P 2 (E × ℝ) (fun q : M × ℝ => TangentSpace P q) :=
    k.metricRegular_two.product hl
  have mem : (a.e (a.index p.1) (a.point p.1),p.2) ∈ S := by rwa [a.point_eq]
  have test : ContDiffAt ℝ 2 (V ∘ (extChartAt P p).symm) (extChartAt P p p) := by
    rw [k.product_chart_test, k.product_chart_point]
    exact reg _ _ _ (a.point_mem p.1) mem
  have h := hessianTrace_eq_coordinateLaplacian P productCoordinateBasis test
  rw [k.product_chartForm_eq_pullback hl p, k.product_chart_test, k.product_chart_point] at h
  have calcLap := k.productLaplacian_pullback hl reg (a.point_mem p.1) mem
  rw [a.point_eq] at calcLap
  exact h.trans calcLap.symm

/-- The divergence expression in any product chart containing the test point. -/
theorem productHessianTrace_chart (hl : 0 < l) (reg : a.TwiceProductOn S V)
    {i : κ} {y : E} {s : ℝ} (hi : y ∈ (a.e i).source) (hs : (a.e i y,s) ∈ S) :
    k.productHessianTrace hl V (a.e i y,s) =
      coordinateLaplacian (k.productPullbackMetric hl i) (k.productPullbackDensity hl i)
        (fun z => V (a.e i z.1,z.2)) (y,s) :=
  (k.productHessianTrace_eq hl reg hs).trans (k.productLaplacian_pullback hl reg hi hs)

end Kahler.ComplexCover.Potential
