module

public import Kahler.WeightedBochner
public import Kahler.VolumeDerivative
public import Kahler.GramLinear
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! # Squared gradients in a time-dependent Kähler metric

The normal member s.g₀ is the metric at the time of evaluation. The
reference metric s.g is fixed. A single coordinate system is used for
all nearby times, so the time derivative of the inverse matrix remains
in the computation even though its value at the chosen time is 1.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix MatrixCalculus ComplexHessian Filter
open scoped Matrix.Norms.Operator ComplexConjugate Topology RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u f : ℝ → E → ℂ} {v d : E → ℂ} {t : ℝ} {x : E}

namespace ComplexHessian

private theorem partial_fderiv (h : DifferentiableAt ℝ (Function.uncurry u) (t,x)) :
    fderiv ℝ (u t) x =
      (fderiv ℝ (Function.uncurry u) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

/-- Keep time as a parameter while taking two spatial derivatives. -/
theorem joint_gram [Fintype ι] (X Y : ι → E)
    (h : ContDiffAt ℝ 4 (Function.uncurry u) (t,x)) :
    ContDiffAt ℝ 2 (Function.uncurry fun r => gram X Y (u r)) (t,x) := by
  refine contDiffAt_entries.mpr fun i j => ?_
  have hd : ContDiffAt ℝ 3 (Function.uncurry fun r => dbar (X j) (Y j) (u r)) (t,x) := by
    apply (contDiff_dbar (0,X j) (0,Y j) h (by norm_num)).congr_of_eventuallyEq
    filter_upwards [h.eventually (by simp)] with z hz
    have he := partial_fderiv (t := z.1) (x := z.2) (hz.differentiableAt (by norm_num))
    change dbar _ _ (u z.1) z.2 = _
    simp only [dbar, he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  apply (contDiff_dz (0,X i) (0,Y i) hd (by norm_num)).congr_of_eventuallyEq
  filter_upwards [hd.eventually (by simp)] with z hz
  have he := partial_fderiv (t := z.1) (x := z.2) (hz.differentiableAt (by norm_num))
  change dz _ _ (dbar (X j) (Y j) (u z.1)) z.2 = _
  simp only [dz, he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

end ComplexHessian

variable [Fintype ι] [DecidableEq ι]

theorem MatrixCalculus.inverse_hasDerivAt {g : ℝ → Matrix ι ι ℂ} {dg : Matrix ι ι ℂ}
    (hg : HasDerivAt g dg t) (hi : IsUnit (g t).det) :
    HasDerivAt (fun r => (g r)⁻¹) (-((g t)⁻¹ * dg * (g t)⁻¹)) t := by
  have h := (inverse_differentiableAt hg.differentiableAt hi).hasDerivAt
  rwa [deriv, inverse_fderiv hg.differentiableAt hi, ← deriv, hg.deriv] at h

namespace NormalPair
variable (s : NormalPair ι E)

/-- Log volume relative to the reference metric, with the normal metric moving. -/
def evolvingLog (u : ℝ → E → ℂ) (r : ℝ) (y : E) :=
  logDet (gram s.X s.Y (u r)) y - logDet s.g y

theorem evolvingLog_eq (h : u t = s.b) : s.evolvingLog u t = s.reverseLogDensity := by
  unfold evolvingLog
  rw [h]
  rfl

theorem real_reverse : ∀ᶠ y in 𝓝 s.x, conj (s.reverseLogDensity y) = s.reverseLogDensity y := by
  filter_upwards [s.real_F] with y hy
  rw [s.reverseLogDensity_eq, map_neg, hy]

theorem smooth_reverse : ContDiffAt ℝ 2 s.reverseLogDensity s.x :=
  s.smooth_log_g₀.sub s.smooth_log_g

theorem smooth_reverse_three (hb : ContDiffAt ℝ 5 s.b s.x) (ha : ContDiffAt ℝ 5 s.u s.x) :
    ContDiffAt ℝ 3 s.reverseLogDensity s.x :=
  (contDiff_logDet (contDiff_gram s.X s.Y hb (by norm_num))
    (gram_slit _ _ (fun _ => zero_lt_one) s.base_weights)).sub
    (contDiff_logDet (contDiff_gram s.X s.Y ha (by norm_num)) (gram_slit _ _ s.pos s.diag))

theorem joint_evolvingLog (h : u t = s.b)
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (t,s.x)) :
    ContDiffAt ℝ 2 (Function.uncurry (s.evolvingLog u)) (t,s.x) := by
  have hs : (gram s.X s.Y (u t) s.x).det ∈ Complex.slitPlane := by
    rw [h]
    exact gram_slit _ _ (fun _ => zero_lt_one) s.base_weights
  have ref : ContDiffAt ℝ 2 (logDet s.g ∘ Prod.snd) (t,s.x) :=
    s.smooth_log_g.comp (t,s.x) contDiffAt_snd
  exact (contDiff_logDet (joint_gram s.X s.Y hu) hs).sub ref

/-- Jacobi's formula in a neighborhood, needed to differentiate the
equation once more in a spatial direction. -/
theorem d_evolvingLog (h : u t = s.b)
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v y) t) :
    ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => s.evolvingLog u r y) (s.complexLap v y) t := by
  have hs : (s.g₀ s.x).det ∈ Complex.slitPlane :=
    gram_slit _ _ (fun _ => zero_lt_one) s.base_weights
  have det := (contDiffAt_det s.smooth_g₀).continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem hs)
  have hx : ContinuousAt (fun y : E => (t,y)) s.x :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hx.eventually (hu.eventually (by simp)), hv.eventually_nhds, det] with y hy h' ds
  have hy' : (gram s.X s.Y (u t) y).det ∈ Complex.slitPlane := by rw [h]; exact ds
  have hd := det_hasDerivAt (hasDerivAt_gram s.X s.Y hy h')
    (isUnit_iff_ne_zero.mpr (Complex.slitPlane_ne_zero hy'))
  have he := hd.clog_real hy'
  rw [mul_div_cancel_left₀ _ (Complex.slitPlane_ne_zero hy'), h, Matrix.trace_mul_comm] at he
  exact he.sub_const (logDet s.g y)

/-- The spatial gradient tensor is evaluated at nearby times without
resetting the metric to the identity. -/
def evolvingNorm (u f : ℝ → E → ℂ) (r : ℝ) :=
  (s.gradientTensor (f r) s.x * (gram s.X s.Y (u r) s.x)⁻¹).trace.re

theorem evolvingNorm_eq (f : ℝ → E → ℂ) (h : u t = s.b) :
    s.evolvingNorm u f t = (s.normSq (f t) s.x).re := by
  rw [evolvingNorm, h]
  rfl

private theorem d_tensor (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t,s.x))
    (hd : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => f r y) (d y) t) :
    ∃ A, HasDerivAt (fun r => s.gradientTensor (f r) s.x) A t ∧
      A.trace.re = 2*s.normalPairing (f t) d := by
  have hc (i : ι) : HasDerivAt (fun r => s.component (f r) i s.x) (s.component d i s.x) t :=
    hasDerivAt_dz hf hd _ _
  let a (i j : ι) := s.component d i s.x * conj (s.component (f t) j s.x) +
    s.component (f t) i s.x * conj (s.component d j s.x)
  let e : (ι → ι → ℂ) ≃L[ℝ] Matrix ι ι ℂ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : HasDerivAt (fun r i j => s.component (f r) i s.x * conj (s.component (f r) j s.x))
      a t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
        (hc i).mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hc j))
  refine ⟨e a, e.hasFDerivAt.comp_hasDerivAt t h, ?_⟩
  change (Matrix.of a).trace.re = _
  rw [Matrix.trace, Complex.re_sum, normalPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((hc i).mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hc i)))
  have h₂ : HasDerivAt (fun r => (s.component (f r) i s.x *
      conj (s.component (f r) i s.x)).re)
      (2*⟪s.component (f t) i s.x, s.component d i s.x⟫) t := by
    simp only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (hc i).norm_sq
  exact h₁.unique h₂

/-- Differentiate |∂f|². The first term is the variation of the
inverse metric, and the second is the variation of f. -/
theorem d_evolvingNorm (h : u t = s.b)
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v y) t)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t,s.x))
    (hd : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => f r y) (d y) t) :
    HasDerivAt (s.evolvingNorm u f)
      (-s.contract (f t) (gram s.X s.Y v s.x) + 2*s.normalPairing (f t) d) t := by
  have h₀ : gram s.X s.Y (u t) s.x = 1 := by rw [h]; exact s.base
  have hi := inverse_hasDerivAt (hasDerivAt_gram s.X s.Y hu hv)
    (by rw [h]; exact s.unit_base)
  obtain ⟨A, ha, ht⟩ := s.d_tensor hf hd
  have hm := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (trace_hasDerivAt (ha.mul hi))
  change HasDerivAt (s.evolvingNorm u f) (_ : ℂ).re t at hm
  rw [h₀, inv_one, mul_one, one_mul, mul_one, Matrix.mul_neg, Matrix.trace_add,
    Matrix.trace_neg, Complex.add_re, Complex.neg_re, ht, add_comm] at hm
  exact hm

/-- Specialization where the scalar is itself the log volume ratio. -/
theorem d_densityNorm (h : u t = s.b)
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v y) t) :
    HasDerivAt (s.evolvingNorm u (s.evolvingLog u))
      (-s.contract s.reverseLogDensity (gram s.X s.Y v s.x) +
        2*s.normalPairing s.reverseLogDensity (s.complexLap v)) t := by
  have h₃ := hu.of_le (show 3 ≤ (4 : WithTop ℕ∞) by norm_num)
  have hd := s.d_evolvingNorm h h₃ hv (s.joint_evolvingLog h hu) (s.d_evolvingLog h h₃ hv)
  rwa [s.evolvingLog_eq h] at hd

theorem d_densityLog_re (h : u t = s.b)
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v y) t) :
    HasDerivAt (fun r => (s.evolvingLog u r s.x).re) (s.normalLap v) t := by
  rw [← s.complexLap_re]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (s.d_evolvingLog h hu hv).self_of_nhds

def evolvingTest (u : ℝ → E → ℂ) (δ r : ℝ) :=
  Real.exp (δ*(s.evolvingLog u r s.x).re^2) * s.evolvingNorm u (s.evolvingLog u) r

theorem evolvingTest_eq (h : u t = s.b) (δ : ℝ) :
    s.evolvingTest u δ t = Real.exp (δ*(s.reverseLogDensity s.x).re^2) *
      (s.normSq s.reverseLogDensity s.x).re := by
  rw [evolvingTest, s.evolvingNorm_eq _ h, s.evolvingLog_eq h]

/-- The time derivative of the weighted test with a general potential velocity. -/
theorem d_evolvingTest (h : u t = s.b)
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (t,s.x))
    (hv : ∀ᶠ y in 𝓝 s.x, HasDerivAt (fun r => u r y) (v y) t) (δ : ℝ) :
    HasDerivAt (s.evolvingTest u δ)
      (Real.exp (δ*(s.reverseLogDensity s.x).re^2) *
        (2*δ*(s.reverseLogDensity s.x).re*s.normalLap v*(s.normSq s.reverseLogDensity s.x).re +
          deriv (s.evolvingNorm u (s.evolvingLog u)) t)) t := by
  have hm := s.d_densityNorm h hu hv
  have he := s.d_densityLog_re h (hu.of_le (by norm_num)) hv
  have ht := ((he.pow 2).const_mul δ).exp.mul hm.differentiableAt.hasDerivAt
  simp only [Pi.pow_apply, s.evolvingNorm_eq _ h, s.evolvingLog_eq h, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at ht
  convert ht using 1
  · rfl
  · ring

theorem gram_add (hv : ContDiffAt ℝ 2 v x) (hd : ContDiffAt ℝ 2 d x) :
    gram s.X s.Y (v+d) x = gram s.X s.Y v x + gram s.X s.Y d x :=
  ComplexHessian.gram_add s.X s.Y hv hd

theorem normalLap_add (hv : ContDiffAt ℝ 2 v s.x) (hd : ContDiffAt ℝ 2 d s.x) :
    s.normalLap (v+d) = s.normalLap v + s.normalLap d := by
  rw [s.normalLap_eq, s.normalLap_eq, s.normalLap_eq, s.gram_add hv hd, Matrix.trace_add,
    Complex.add_re]

theorem smooth_complexLap (hv : ContDiffAt ℝ 3 v s.x) :
    ContDiffAt ℝ 1 (s.complexLap v) s.x :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.contDiff.contDiffAt.comp s.x
    ((contDiff_gram s.X s.Y hv (by norm_num)).mul (s.smooth_inverseBase.of_le (by norm_num)))

theorem pairing_lap_add (P : E → ℂ) (hv : ContDiffAt ℝ 3 v s.x)
    (hd : ContDiffAt ℝ 3 d s.x) :
    s.normalPairing P (s.complexLap (v+d)) =
      s.normalPairing P (s.complexLap v) + s.normalPairing P (s.complexLap d) := by
  have he : s.complexLap (v+d) =ᶠ[𝓝 s.x] (s.complexLap v + s.complexLap d) := by
    filter_upwards [hv.eventually (by simp), hd.eventually (by simp)] with y hy hz
    rw [Pi.add_apply, complexLap, complexLap, complexLap, traceBase, traceBase, traceBase,
      s.gram_add (hy.of_le (by norm_num)) (hz.of_le (by norm_num)), Matrix.add_mul, Matrix.trace_add]
  have h (i : ι) : s.component (s.complexLap (v+d)) i s.x =
      s.component (s.complexLap v) i s.x + s.component (s.complexLap d) i s.x := by
    have hg := ScalarHessian.grad_linear s.X s.Y 1 1
      ((s.smooth_complexLap hv).differentiableAt one_ne_zero)
      ((s.smooth_complexLap hd).differentiableAt one_ne_zero) i
    simp only [one_mul] at hg
    rw [component, dz_congr _ _ he]
    exact hg
  simp only [normalPairing, h, inner_add_right, Finset.sum_add_distrib]

end NormalPair
end Kahler
