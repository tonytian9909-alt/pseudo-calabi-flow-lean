module

public import Kahler.WeakHolomorphic
public import Kahler.Mollify
import Mathlib.Tactic.Ring

/-! # Mollification of the weak Cauchy–Riemann equations

Differentiating the translated kernel in its integration variable gives
the negative of the derivative in the center variable. The distribution
pairing is bilinear, so this sign change preserves the choice of ∂̄.
-/

@[expose] public section
namespace Kahler
open MeasureTheory Metric Set ComplexHessian ComplexCoordinates
open scoped ContDiff Convolution

namespace Mollify
open ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ν : Measure E) [ν.IsAddHaarMeasure] (b : ContDiffBump (0 : E))

theorem smooth_contDiff {f : E → F} (hf : Integrable f ν) :
    ContDiff ℝ 2 (smooth ν b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hf.locallyIntegrable

/-- Pair the data against the derivative of the translated real kernel,
viewed as a complex-valued test function. -/
theorem dbar_smooth_eq {f : E → ℂ} (hf : Integrable f ν) (x v w : E) :
    dbar v w (smooth ν b f) x =
      -(∫ y, f y * dbar v w (fun t => (b.normed ν (x-t) : ℂ)) y ∂ν) := by
  let L := lsmul ℝ (E := ℂ) ℝ
  let A : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (2:ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ v + Complex.I • ContinuousLinearMap.apply ℝ ℂ w)
  have reg : ContDiff ℝ 1 (b.normed ν) := b.contDiff_normed
  have supp := b.hasCompactSupport_normed (μ := ν)
  have der := supp.hasFDerivAt_convolution_left L reg hf.locallyIntegrable x
  have int := ((supp.fderiv ℝ).convolutionExists_left (L.precompL E)
    (reg.continuous_fderiv one_ne_zero) hf.locallyIntegrable x).integrable_swap
  rw [dbar_eq]
  change A (fderiv ℝ (b.normed ν ⋆[L, ν] f) x) = _
  rw [der.fderiv, convolution_eq_swap, ← A.integral_comp_comm int, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have d : fderiv ℝ (fun t => (b.normed ν (x-t) : ℂ)) y =
      Complex.ofRealCLM.comp ((fderiv ℝ (b.normed ν) (x-y)).comp
        (-ContinuousLinearMap.id ℝ E)) :=
    (Complex.ofRealCLM.hasFDerivAt.comp y
      (((reg.differentiable one_ne_zero) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x))).fderiv
  simp only [A, L, smul_apply, add_apply, apply_apply, precompL_apply, lsmul_apply,
    smul_eq_mul, Complex.real_smul, dir, d, comp_apply, neg_apply, id_apply, map_neg,
    Complex.ofRealCLM_apply]
  ring

end Mollify

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data need only agree with the weak solution on the closed kernel ball. -/
theorem WeakHolomorphic.dbar_smooth {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    {U : Set (ι → ℂ)} {u f : (ι → ℂ) → ℂ} (h : WeakHolomorphic ν U u) (op : IsOpen U)
    (hf : Integrable f ν) (b : ContDiffBump (0 : ι → ℂ)) {x : ι → ℂ}
    (sub : closedBall x b.rOut ⊆ U) (eq : EqOn f u (closedBall x b.rOut)) (j : ι) :
    dbar (X j) (Y j) (Mollify.smooth ν b f) x = 0 := by
  let ψ := fun y => (b.normed ν (x-y) : ℂ)
  have reg : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff_normed.comp (contDiff_const.sub contDiff_id))
  have supp : tsupport ψ ⊆ closedBall x b.rOut := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hy' : x-y ∈ Function.support (b.normed ν) := Complex.ofReal_ne_zero.mp hy
    rw [b.support_normed_eq, mem_ball, dist_zero_right] at hy'
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    exact hy'.le
  have compact : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  have zero (y : ι → ℂ) (hy : y ∉ closedBall x b.rOut) : dbar (X j) (Y j) ψ y = 0 := by
    simp [dbar, fderiv_of_notMem_tsupport ℝ (mt (@supp y) hy)]
  have off : ∀ y ∉ U, f y * dbar (X j) (Y j) ψ y = 0 :=
    fun y hy => by rw [zero y (mt (@sub y) hy), mul_zero]
  rw [Mollify.dbar_smooth_eq ν b hf, neg_eq_zero]
  change (∫ y, f y * dbar (X j) (Y j) ψ y ∂ν) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  refine (setIntegral_congr_fun op.measurableSet ?_).trans
    (h.2 j ψ reg compact (supp.trans sub))
  intro y _
  by_cases hy : y ∈ closedBall x b.rOut
  · exact congrArg (· * _) (eq hy)
  · simp only [zero y hy, mul_zero]

end Kahler
