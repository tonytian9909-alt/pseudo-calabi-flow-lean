module

public import Kahler.CoordinateLaplacian
public import Kahler.MetricGradientRegular
public import Kahler.ProductGeometry.ProductTrace

/-! # Derivatives of the real flux on a product

The two slots of the differential are raised using the inverse
horizontal scale and the ordinary Euclidean metric on the line.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem differentiableAt_metricFlux {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {ρ f : E → ℝ} {x : E} (pos : ∀ᶠ y in 𝓝 x, ∀ v, v ≠ 0 → 0 < B y v v)
    (hb : DifferentiableAt ℝ B x) (hr : DifferentiableAt ℝ ρ x) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (metricFlux B ρ f) x :=
  hr.smul (differentiableAt_metricGradient pos hb
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))

theorem metricGradient_prod {B : E →L[ℝ] E →L[ℝ] ℝ} {l : ℝ} {V : E × ℝ → ℝ}
    {x : E} {s : ℝ} (hl : 0 < l) (pos : ∀ v, v ≠ 0 → 0 < B v v)
    (hd : DifferentiableAt ℝ V (x,s)) :
    metricGradient (productMetricForm l B) (fderiv ℝ V (x,s)) =
      ((l^2)⁻¹ • metricGradient B (fderiv ℝ (fun y => V (y,s)) x),
        deriv (fun t => V (x,t)) s) := by
  apply metricGradient_eq (productMetricForm_pos hl pos)
  rintro ⟨v,t⟩
  have h := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)).fderiv
  have d := (hd.hasFDerivAt.comp s (hasFDerivAt_prodMk_right x s)).hasDerivAt.deriv
  simp only [Function.comp_def] at h d
  rw [productMetricForm_apply]
  dsimp only
  rw [map_smul, smul_eq_mul, metricGradient_apply pos, h, d, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]
  change fderiv ℝ V (x,s) (v,0) + t * fderiv ℝ V (x,s) (0,1) = _
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  simp

end Kahler
