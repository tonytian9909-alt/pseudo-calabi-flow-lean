module

public import Kahler.ProductGeometry.ProductLaplacian
public import Kahler.ProductGeometry.ProductVolume
public import Kahler.LaplaceBeltrami
import Mathlib.Tactic.Ring

/-! # Laplace–Beltrami on the product of a Kähler chart and a line

The density in the divergence formula is computed from the full real
Gram matrix. Regularity is needed only near the point under test.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MatrixCalculus ComplexHessian ComplexCoordinates Filter
open scoped Topology Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (k : a.Potential)
  {i : κ} {y : ι → ℂ} {l : ℝ} {V : M × ℝ → ℝ}

/-- Pull back the product metric in both slots at the preferred chart. -/
def productLaplacian (l : ℝ) (V : M × ℝ → ℝ) (p : M × ℝ) : ℝ :=
  let i := a.index p.1
  coordinateLaplacian (fun z : (ι → ℂ) × ℝ => productMetricForm l (k.pullbackMetric i z.1))
    (k.realProductDensity l i) (fun z => V (a.e i z.1,z.2)) (a.point p.1,p.2)

theorem differentiableAt_realDensity (hi : y ∈ (a.e i).source) :
    DifferentiableAt ℝ (k.realDensity i) y := by
  have h := contDiffAt_det (contDiff_gram X Y (k.smooth_at hi) (m := 1) (by norm_num))
  have d : DifferentiableAt ℝ (k.density i) y :=
    Complex.reCLM.differentiableAt.comp y (h.differentiableAt one_ne_zero)
  exact (d.const_mul (2 ^ Fintype.card ι)).congr_of_eventuallyEq
    (((a.e i).open_source.eventually_mem hi).mono fun _ hz => k.realDensity_eq hz)

/-- The divergence expression in a single chart splits into the intrinsic
horizontal trace and the ordinary second derivative in the line. -/
theorem productCoordinateLaplacian_eq (hl : 0 < l) {s : ℝ} (hi : y ∈ (a.e i).source)
    (h : ContDiffAt ℝ 2 (fun z : (ι → ℂ) × ℝ => V (a.e i z.1,z.2)) (y,s)) :
    coordinateLaplacian (fun z : (ι → ℂ) × ℝ => productMetricForm l (k.pullbackMetric i z.1))
      (k.realProductDensity l i) (fun z => V (a.e i z.1,z.2)) (y,s) =
      2/l^2 * k.laplacian (fun x => V (x,s)) (a.e i y) +
        deriv (deriv (fun t => V (a.e i y,t))) s := by
  have mem := (a.e i).open_source.eventually_mem hi
  have db : DifferentiableAt ℝ (k.pullbackMetric i) y :=
    ((k.contDiffAt_realMetric hi).differentiableAt (by norm_num)).congr_of_eventuallyEq
      (mem.mono fun _ hz => k.pullbackMetric_eq hz)
  have pos : ∀ᶠ z in 𝓝 y, ∀ v, v ≠ 0 → 0 < k.pullbackMetric i z v v := by
    filter_upwards [mem] with z hz
    rw [k.pullbackMetric_eq hz]
    exact realMetricForm_pos (k.positive i z hz)
  have hr : 0 < k.realDensity i y := by
    rw [k.realDensity_eq hi]
    exact mul_pos (pow_pos zero_lt_two _) (k.density_pos i y hi)
  have hf : ContDiffAt ℝ 2 ((fun x => V (x,s)) ∘ a.e i) y :=
    h.comp (f := fun z : ι → ℂ => (z,s)) y (contDiffAt_id.prodMk contDiffAt_const)
  rw [funext (k.realProductDensity_eq l i),
    coordinateLaplacian_prod hl (pow_pos hl _) pos db (k.differentiableAt_realDensity hi) hr h,
    k.laplacian_chart_at hi hf]
  have eq := k.coordinateLaplacian_eq hi hf
  simp only [Function.comp_def] at eq
  rw [eq]
  ring

theorem productLaplacian_eq (hl : 0 < l) {p : M × ℝ}
    (h : ContDiffAt ℝ 2 (fun z : (ι → ℂ) × ℝ => V (a.e (a.index p.1) z.1,z.2))
      (a.point p.1,p.2)) :
    k.productLaplacian l V p =
      2/l^2 * k.laplacian (fun x => V (x,p.2)) p.1 + deriv (deriv (fun t => V (p.1,t))) p.2 := by
  simpa only [productLaplacian, a.point_eq] using
    k.productCoordinateLaplacian_eq (V := V) hl (a.point_mem p.1) h

end Kahler.ComplexCover.Potential
