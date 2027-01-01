module

public import Kahler.RealDivergence
public import Kahler.RealFlux

/-! # Real divergence of the complex Hessian flux

The determinant is included in the flux. Its derivative cancels the
derivative of the inverse matrix by Kähler symmetry. The remaining
factor two comes from tracing in both real coordinate directions.
-/
@[expose] public section
noncomputable section
namespace Kahler.RealFlux
open ComplexCoordinates ComplexHessian MatrixCalculus
open scoped Matrix.Norms.Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => (ι → ℂ)

def hessianFlux (u f : E → ℂ) (y : E) : E :=
  fun i => ∑ j, coeff X Y (cofactor (gram X Y u)) f j i y

theorem trace_hessianFlux {u f : E → ℂ} {y : E} (hu : ContDiffAt ℝ 3 u y)
    (hf : ContDiffAt ℝ 2 f y) (hp : (gram X Y u y).PosDef) (c : ℝ) :
    LinearMap.trace ℝ E (fderiv ℝ (c • hessianFlux u f) y).toLinearMap =
      c * (2 * ((gram X Y u y).det.re * ((gram X Y u y)⁻¹ * gram X Y f y).trace.re)) := by
  have inv := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hc := contDiffAt_cofactor (contDiff_gram X Y hu (m := 1) (by norm_num)) inv
  have d := fun j i => (coeff_smooth_at X Y hc hf j i).differentiableAt one_ne_zero
  have df : DifferentiableAt ℝ (hessianFlux u f) y :=
    differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun j _ => d j i
  rw [fderiv_const_smul df]
  change LinearMap.trace ℝ E (c • (fderiv ℝ (hessianFlux u f) y).toLinearMap) = _
  unfold hessianFlux
  rw [map_smul, smul_eq_mul, trace_fderiv_sum d]
  have div := ComplexHessian.divergence_hessian X Y (hc.differentiableAt one_ne_zero)
    (dz_cofactor X Y hu inv) hf
  change (∑ j, ∑ i, dz (X i) (Y i) (coeff X Y (cofactor (gram X Y u)) f j i) y) = _ at div
  rw [div, cofactor, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, ← (Complex.pos_iff.mp hp.det_pos).2, zero_mul, sub_zero]

end Kahler.RealFlux
