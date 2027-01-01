module

public import Kahler.Pluripotential.WeakLevi
public import Kahler.Mollify

/-! # Mollification and the distributional Levi form

Differentiating the translated kernel twice in its integration variable
gives exactly its Hessian in the center variable. Thus each directional
Levi trace of the mollification is a pairing with a nonnegative test.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Mollify

private theorem reflected_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (h : Differentiable ℝ g) (x : E) :
    fderiv ℝ (fun t => g (x-t)) = -(fun t => fderiv ℝ g (x-t)) := by
  funext t
  have d := (h (x-t)).hasFDerivAt.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x)
  rw [show fderiv ℝ (fun s => g (x-s)) t = _ from d.fderiv]
  ext v
  simp

theorem lineTrace_reflected {g : E → ℝ} (h : ContDiff ℝ 2 g) (x y v : E) :
    lineTrace v (fun t => g (x-t)) y = lineTrace v g (x-y) := by
  have d := h.fderiv_right (m := 1) (by norm_num)
  rw [lineTrace, reflected_fderiv (h.differentiable (by norm_num)), fderiv_neg,
    reflected_fderiv (d.differentiable one_ne_zero)]
  simp [lineTrace]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure E) [ν.IsAddHaarMeasure] (b : ContDiffBump (0 : E))

private theorem apply_derivative_convolution {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (L : F →L[ℝ] ℝ →L[ℝ] G) (T : (E →L[ℝ] G) →L[ℝ] ℝ)
    {g : E → F} (supp : HasCompactSupport g) (reg : ContDiff ℝ 1 g)
    {f : E → ℝ} (hf : Integrable f ν) (x : E) :
    T (fderiv ℝ (g ⋆[L, ν] f) x) = ∫ y, T (L.precompL E (fderiv ℝ g (x-y)) (f y)) ∂ν := by
  have der := supp.hasFDerivAt_convolution_left L reg hf.locallyIntegrable x
  have int := ((supp.fderiv ℝ).convolutionExists_left (L.precompL E)
    (reg.continuous_fderiv one_ne_zero) hf.locallyIntegrable x).integrable_swap
  rw [der.fderiv, convolution_eq_swap, ← T.integral_comp_comm int]

theorem lineTrace_smooth_eq {f : E → ℝ} (hf : Integrable f ν) (x v : E) :
    lineTrace v (smooth ν b f) x =
      ∫ y, f y * lineTrace v (fun t => b.normed ν (x-t)) y ∂ν := by
  let L := lsmul ℝ (E := ℝ) ℝ
  let A (w : E) := (ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w)
  let T := A v + A (Complex.I • v)
  have reg : ContDiff ℝ 2 (b.normed ν) := b.contDiff_normed
  have supp := b.hasCompactSupport_normed (μ := ν)
  have d := reg.fderiv_right (m := 1) (by norm_num)
  have eq : fderiv ℝ (smooth ν b f) = fderiv ℝ (b.normed ν) ⋆[L.precompL E, ν] f :=
    funext fun z => (supp.hasFDerivAt_convolution_left L
      (reg.of_le one_le_two) hf.locallyIntegrable z).fderiv
  change T (fderiv ℝ (fderiv ℝ (smooth ν b f)) x) = _
  rw [eq, apply_derivative_convolution ν (L.precompL E) T (supp.fderiv ℝ) d hf]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [lineTrace_reflected reg, mul_comm (f y)]
  simp only [T, A, L, lineTrace, add_apply, comp_apply, apply_apply, precompL_apply,
    lsmul_apply, smul_eq_mul, add_mul]

end Mollify

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {U : Set E} {u f : E → ℝ}

/-- The integrable extension is required to agree only on the closed
kernel ball. The test uses no values on the boundary of U. -/
theorem Mollify.lineTrace_smooth_nonneg_of_test
    (hf : Integrable f ν) (b : ContDiffBump (0 : E)) {x : E}
    (sub : closedBall x b.rOut ⊆ U) (eq : EqOn f u (closedBall x b.rOut)) (v : E)
    (test : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      (∀ y, 0 ≤ g y) → 0 ≤ ∫ y, u y * lineTrace v g y ∂ν) :
    0 ≤ lineTrace v (Mollify.smooth ν b f) x := by
  let ψ := fun y => b.normed ν (x-y)
  have reg : ContDiff ℝ ∞ ψ := b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have supp : tsupport ψ ⊆ closedBall x b.rOut := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hy' : x-y ∈ Function.support (b.normed ν) := hy
    rw [b.support_normed_eq, mem_ball, dist_zero_right] at hy'
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    exact hy'.le
  have compact : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  rw [Mollify.lineTrace_smooth_eq ν b hf]
  refine (test ψ reg compact (supp.trans sub) (fun _ => b.nonneg_normed _)).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ closedBall x b.rOut
  · exact congrArg (· * lineTrace v ψ y) (eq hy).symm
  · have off : y ∉ tsupport (fderiv ℝ ψ) :=
      fun mem => hy (supp (tsupport_fderiv_subset ℝ mem))
    change u y * lineTrace v ψ y = f y * lineTrace v ψ y
    simp [lineTrace, fderiv_of_notMem_tsupport ℝ off]

theorem ContinuousWeakPSHOn.lineTrace_smooth_nonneg (h : ContinuousWeakPSHOn ν U u)
    (hf : Integrable f ν) (b : ContDiffBump (0 : E)) {x : E}
    (sub : closedBall x b.rOut ⊆ U) (eq : EqOn f u (closedBall x b.rOut)) (v : E) :
    0 ≤ lineTrace v (Mollify.smooth ν b f) x :=
  Mollify.lineTrace_smooth_nonneg_of_test hf b sub eq v (h.nonneg v)

end Kahler
