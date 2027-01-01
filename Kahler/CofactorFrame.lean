module

public import Kahler.CofactorDivergence
public import Kahler.NormalPair

/-! # Cofactor densities in a common normal frame

Reduce the Hessian and gradient contractions after evaluating the
matrix density at the base point. Each complex derivative already
contains 1/2. The real inner product of the two ∂ components therefore
has the same normalization as the real part of the ∂∂̄ contraction.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix MatrixCalculus ComplexHessian
open scoped Matrix.Norms.Operator ComplexConjugate Topology RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace MatrixCalculus

/-- The mixed inverse factor with background identity. This vanishes in
dimension one by `Wedge.weight_eq_zero`. -/
theorem weights_mixed (w : ι → ℝ) :
    (weights w).trace • weights w - weights w * weights w = weights (Wedge.weight w) := by
  simp only [weights, trace_diagonal, diagonal_mul_diagonal, ← diagonal_smul, diagonal_sub,
    Pi.smul_apply, smul_eq_mul, Wedge.weight, Wedge.trace, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_sum, sub_mul]

end MatrixCalculus

namespace ComplexHessian
variable (X Y : ι → E) {x : E} {C : Matrix ι ι ℂ} {ρ : ℝ} {w : ι → ℝ}

/-- Any diagonal matrix density gives the weighted complex Laplacian. -/
theorem density_trace (hc : C = (ρ : ℂ) • weights w) (f : E → ℂ) :
    (C * gram X Y f x).trace.re = ρ * ScalarHessian.lap X Y w f x := by
  rw [hc, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [Matrix.trace, Complex.re_sum, diag_apply, weights, diagonal_mul,
    Complex.re_ofReal_mul, ScalarHessian.lap, ScalarHessian.diag, gram, Matrix.of_apply]

/-- The second function needs to be real only in a neighborhood of x.
The first function may be complex and no derivative of C is used. -/
theorem density_pair (hc : C = (ρ : ℂ) • weights w) (a : E → ℂ) {f : E → ℂ}
    (hf : DifferentiableAt ℝ f x) (hr : ∀ᶠ z in 𝓝 x, conj (f z) = f z) :
    (∑ j, ∑ i, dz (X i) (Y i) a x * (C j i * dbar (X j) (Y j) f x)).re =
      ρ * Wedge.metric w (ScalarHessian.grad X Y a x) (ScalarHessian.grad X Y f x) := by
  rw [Complex.re_sum, Wedge.metric, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hc, Matrix.smul_apply, weights, diagonal_apply_eq, smul_eq_mul,
      ScalarHessian.dbar_real _ _ hf hr, mul_assoc, mul_left_comm, mul_left_comm _ (w j : ℂ),
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, real_inner_comm, Complex.inner]
    rfl
  · intro i _ hi
    simp only [hc, Matrix.smul_apply, weights, diagonal_apply_ne _ hi.symm, smul_zero,
      zero_mul, mul_zero]

/-- The matrix field is differentiated in the original chart. Diagonal
form is required only at x, after the divergence terms have cancelled. -/
theorem density_divergence {D : E → Matrix ι ι ℂ} {f : E → ℂ}
    (hd : DifferentiableAt ℝ D x)
    (hz : ∀ j, (∑ i, dz (X i) (Y i) (fun y => D y j i) x) = 0)
    (hc : D x = (ρ : ℂ) • weights w) (hf : ContDiffAt ℝ 2 f x) :
    (∑ j, ∑ i, dz (X i) (Y i) (fun y => D y j i * dbar (X j) (Y j) f y) x).re =
      ρ * ScalarHessian.lap X Y w f x := by
  rw [divergence_hessian X Y hd hz hf, density_trace X Y hc]

end ComplexHessian

namespace NormalPair
variable (s : NormalPair ι E)

/-- Moving volume density relative to the background at the frame point. -/
def density : ℝ := (s.g s.x).det.re

theorem det_prod : (s.g s.x).det = ((∏ i, s.a i : ℝ) : ℂ) := by
  rw [g, s.diag, weights, det_diagonal, Complex.ofReal_prod]

theorem density_prod : s.density = ∏ i, s.a i := by
  rw [density, s.det_prod, Complex.ofReal_re]

theorem density_pos : 0 < s.density :=
  s.density_prod.symm ▸ Finset.prod_pos (fun i _ => s.pos i)

theorem det_density : (s.g s.x).det = (s.density : ℂ) := by
  rw [s.density_prod, s.det_prod]

theorem density_exp : s.density = Real.exp (s.F s.x).re := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_exp, Complex.conj_eq_iff_re.mp s.real_F.self_of_nhds, F, logDet, logDet,
    g₀, s.base, det_one, Complex.log_one, sub_zero, Complex.exp_log s.unit_g.ne_zero,
    s.det_density]

theorem cofactor_at : cofactor s.g s.x = (s.density : ℂ) • weights s.w := by
  rw [cofactor, s.det_density, s.inv_g]

theorem mixedCofactor_at :
    mixedCofactor s.g s.g₀ s.x = (s.density : ℂ) • weights (Wedge.weight s.w) := by
  simp only [mixedCofactor, s.inv_g, g₀, s.base, mul_one, weights_mixed, s.det_density]

theorem trace_cofactor (f : E → ℂ) :
    (cofactor s.g s.x * gram s.X s.Y f s.x).trace.re = s.density * s.lap f :=
  density_trace s.X s.Y s.cofactor_at f

theorem trace_mixedCofactor (f : E → ℂ) :
    (mixedCofactor s.g s.g₀ s.x * gram s.X s.Y f s.x).trace.re =
      s.density * Wedge.contract s.w (s.hess f) :=
  density_trace s.X s.Y s.mixedCofactor_at f

variable (a : E → ℂ) {f : E → ℂ}

theorem divergence_cofactor (hf : ContDiffAt ℝ 2 f s.x) :
    (∑ j, ∑ i, dz (s.X i) (s.Y i)
      (fun y => cofactor s.g y j i * dbar (s.X j) (s.Y j) f y) s.x).re =
      s.density * s.lap f :=
  density_divergence s.X s.Y
    (cofactor_differentiableAt (s.smooth_g.of_le (by norm_num)) s.unit_g)
    (dz_cofactor s.X s.Y (s.smooth.of_le (by norm_num)) s.unit_g) s.cofactor_at hf

theorem divergence_mixedCofactor (hf : ContDiffAt ℝ 2 f s.x) :
    (∑ j, ∑ i, dz (s.X i) (s.Y i)
      (fun y => mixedCofactor s.g s.g₀ y j i * dbar (s.X j) (s.Y j) f y) s.x).re =
      s.density * Wedge.contract s.w (s.hess f) :=
  density_divergence s.X s.Y
    (mixedCofactor_differentiableAt (s.smooth_g.of_le (by norm_num))
      (s.smooth_g₀.differentiableAt (by norm_num)) s.unit_g)
    (dz_mixedCofactor s.X s.Y (s.smooth.of_le (by norm_num))
      (s.baseSmooth.of_le (by norm_num)) s.unit_g) s.mixedCofactor_at hf

theorem pair_cofactor (hf : DifferentiableAt ℝ f s.x)
    (hr : ∀ᶠ z in 𝓝 s.x, conj (f z) = f z) :
    (∑ j, ∑ i, dz (s.X i) (s.Y i) a s.x *
      (cofactor s.g s.x j i * dbar (s.X j) (s.Y j) f s.x)).re =
      s.density * Wedge.metric s.w (ScalarHessian.grad s.X s.Y a s.x)
        (ScalarHessian.grad s.X s.Y f s.x) :=
  density_pair s.X s.Y s.cofactor_at a hf hr

theorem pair_mixedCofactor (hf : DifferentiableAt ℝ f s.x)
    (hr : ∀ᶠ z in 𝓝 s.x, conj (f z) = f z) :
    (∑ j, ∑ i, dz (s.X i) (s.Y i) a s.x *
      (mixedCofactor s.g s.g₀ s.x j i * dbar (s.X j) (s.Y j) f s.x)).re =
      s.density * Wedge.pair s.w (ScalarHessian.grad s.X s.Y a s.x)
        (ScalarHessian.grad s.X s.Y f s.x) :=
  density_pair s.X s.Y s.mixedCofactor_at a hf hr

end NormalPair
end Kahler
