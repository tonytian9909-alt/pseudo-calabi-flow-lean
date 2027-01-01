module

public import Kahler.CoordinateLaplacian
public import Kahler.HessianFlux
import Mathlib.Tactic.Ring

/-! # The local Kähler Laplace–Beltrami formula

A C³ potential suffices. Positivity is needed in a neighborhood, where
it identifies the real metric gradient with the inverse-matrix formula.
The density may be any fixed positive multiple of the determinant.
-/
@[expose] public section
namespace Kahler
open MatrixCalculus ComplexHessian ComplexCoordinates RealFlux Filter
open PotentialChart (complexify)
open scoped Topology ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {y : ι → ℂ} {u : (ι → ℂ) → ℂ} {f : (ι → ℂ) → ℝ}

/-- The real gradient weighted by det G is the cofactor flux. -/
theorem metricFlux_hessian (hp : (gram X Y u y).PosDef) (hf : DifferentiableAt ℝ f y)
    (c : ℝ) :
    metricFlux (fun z => realMetricForm (gram X Y u z)) (fun z => c * (gram X Y u z).det.re)
      f y = c • hessianFlux u (complexify f) y := by
  have det : ((gram X Y u y).det.re : ℂ) = (gram X Y u y).det :=
    Complex.ext (by simp) (by simpa using (Complex.pos_iff.mp hp.det_pos).2)
  rw [metricFlux, metricGradient_realMetricForm hp hf, mul_smul]
  congr 1
  ext i : 1
  simp only [Pi.smul_apply, Complex.real_smul, det, Finset.mul_sum, hessianFlux,
    coeff, cofactor, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem coordinateLaplacian_hessian (hu : ContDiffAt ℝ 3 u y)
    (hp : ∀ᶠ z in 𝓝 y, (gram X Y u z).PosDef) (hf : ContDiffAt ℝ 2 f y)
    {c : ℝ} (hc : 0 < c) :
    coordinateLaplacian (fun z => realMetricForm (gram X Y u z))
      (fun z => c * (gram X Y u z).det.re) f y =
      2 * ((gram X Y u y)⁻¹ * gram X Y (complexify f) y).trace.re := by
  have eq : metricFlux (fun z => realMetricForm (gram X Y u z))
      (fun z => c * (gram X Y u z).det.re) f =ᶠ[𝓝 y] c • hessianFlux u (complexify f) := by
    filter_upwards [hp, hf.eventually (by simp)] with z hz df
    exact metricFlux_hessian hz (df.differentiableAt (by norm_num)) c
  have hfc : ContDiffAt ℝ 2 (complexify f) y := Complex.ofRealCLM.contDiff.contDiffAt.comp y hf
  have hd := (Complex.pos_iff.mp hp.self_of_nhds.det_pos).1
  rw [coordinateLaplacian, eq.fderiv_eq, trace_hessianFlux hu hfc hp.self_of_nhds,
    div_eq_iff (mul_pos hc hd).ne']
  ring

end Kahler
