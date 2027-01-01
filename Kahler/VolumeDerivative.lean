module

public import Kahler.TimeDerivative
public import Kahler.NormalPair

/-! # Local volume evolution under a prescribed velocity of the potential

Differentiate the complex Hessian of a jointly C³ potential in a
fixed chart and apply Jacobi's formula. No evolution equation for F
is assumed. The reference volume is constant in time.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ComplexHessian MatrixCalculus Filter
open scoped Matrix.Norms.Operator Topology

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t : ℝ} {x : E} {u : ℝ → E → ℂ} {v : E → ℂ}

namespace ComplexHessian

theorem hasDerivAt_dbar (hu : ContDiffAt ℝ 2 (Function.uncurry u) (t,x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => u r y) (v y) t) (X Y : E) :
    HasDerivAt (fun r => dbar X Y (u r) x) (dbar X Y v x) t :=
  ((hasDerivAt_spatial hu hv X).add
    ((hasDerivAt_spatial hu hv Y).const_mul Complex.I)).div_const 2

theorem joint_dbar (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,x)) (X Y : E) :
    ContDiffAt ℝ 2 (Function.uncurry fun r => dbar X Y (u r)) (t,x) := by
  apply (contDiff_dbar (0,X) (0,Y) hu (by norm_num)).congr_of_eventuallyEq
  filter_upwards [hu.eventually (by simp)] with z hz
  have h := (hz.differentiableAt (by norm_num)).hasFDerivAt
  have he : fderiv ℝ (u z.1) z.2 =
      (fderiv ℝ (Function.uncurry u) z).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (h.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  change dbar X Y (u z.1) z.2 = _
  simp only [dbar, he,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

variable (X Y : ι → E)
theorem hasDerivAt_metric (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => u r y) (v y) t) (i j : ι) :
    HasDerivAt (fun r => metric X Y (u r) i j x) (metric X Y v i j x) t := by
  apply hasDerivAt_dz (joint_dbar hu (X j) (Y j))
  have hx : ContinuousAt (fun y : E => (t,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hx.eventually (hu.eventually (by simp)), hv.eventually_nhds] with y hy hv'
  exact hasDerivAt_dbar (hy.of_le (by norm_num)) hv' _ _

theorem hasDerivAt_gram [Fintype ι] (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => u r y) (v y) t) :
    HasDerivAt (fun r => gram X Y (u r) x) (gram X Y v x) t := by
  let e : (ι → ι → ℂ) ≃L[ℝ] Matrix ι ι ℂ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : HasDerivAt (fun r i j => metric X Y (u r) i j x) (fun i j => metric X Y v i j x) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hasDerivAt_metric X Y hu hv i j
  exact e.hasFDerivAt.comp_hasDerivAt t h

end ComplexHessian

namespace NormalPair
variable [Fintype ι] [DecidableEq ι] (s : NormalPair ι E)

def logRatio (u : ℝ → E → ℂ) (r : ℝ) (y : E) :=
  logDet (gram s.X s.Y (u r)) y - logDet s.g₀ y

theorem d_logRatio (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (h₀ : u t = s.u)
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v y) t) :
    HasDerivAt (fun r => (s.logRatio u r s.x).re) (s.lap v) t := by
  have hs : (gram s.X s.Y (u t) s.x).det ∈ Complex.slitPlane := by
    rw [h₀]
    exact gram_slit _ _ s.pos s.diag
  have hd := det_hasDerivAt (hasDerivAt_gram s.X s.Y hu hv)
    (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero hs))
  have he := hd.clog_real hs
  rw [mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero hs), h₀] at he
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (he.sub_const (logDet s.g₀ s.x))
  have ht : (((s.g s.x)⁻¹ * gram s.X s.Y v s.x).trace).re = s.lap v := by
    rw [s.inv_g]
    simp only [Matrix.trace, Complex.re_sum, Matrix.diag_apply, weights, Matrix.diagonal_mul,
      Complex.re_ofReal_mul, lap, ScalarHessian.lap, ScalarHessian.diag, gram, Matrix.of_apply]
  rw [← ht]
  exact h

end NormalPair
end Kahler
