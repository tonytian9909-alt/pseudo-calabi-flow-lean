module

public import Kahler.Mollify
public import Kahler.WeakSecond

/-! # Mollification of weak differentials and Hessians

The translated kernel is a test inside the open domain. Differentiation
in the test variable cancels the sign in the distributional pairing.
Testing a covector field by evaluation then gives the second derivative,
with the differentiation direction in the first slot.
-/
@[expose] public section
noncomputable section
namespace Kahler.Mollify
open MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Convolution Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] {U : Set E}

private theorem kernel_pairing {f g : E → ℝ} {v : E} (op : IsOpen U)
    (h : HasWeakDirectionalOn ν U f g v) (b : ContDiffBump (0 : E)) {x : E}
    (room : closedBall x b.rOut ⊆ U) :
    (∫ y, fderiv ℝ (b.normed ν) (x-y) v * f y ∂ν) = ∫ y, b.normed ν (x-y) * g y ∂ν := by
  let ψ := fun y => b.normed ν (x-y)
  have reg : ContDiff ℝ ∞ ψ := b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have fit {y : E} (hy : x-y ∈ tsupport (b.normed ν)) : y ∈ closedBall x b.rOut := by
    rw [b.tsupport_normed_eq, mem_closedBall_zero_iff] at hy
    rwa [mem_closedBall, dist_comm, dist_eq_norm_sub]
  have supp : tsupport ψ ⊆ closedBall x b.rOut :=
    fun _ hy => fit (tsupport_comp_subset_preimage (b.normed ν)
      (continuous_const.sub continuous_id : Continuous fun y => x-y) hy)
  have compact : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  have off (y : E) (hy : y ∉ U) : x-y ∉ tsupport (b.normed ν) :=
    fun mem => hy (room (fit mem))
  have left (y : E) (hy : y ∉ U) : fderiv ℝ (b.normed ν) (x-y) v * f y = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (off y hy), zero_apply, zero_mul]
  have right (y : E) (hy : y ∉ U) : b.normed ν (x-y) * g y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (off y hy), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero left,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero right]
  refine Eq.trans ?_ ((h ψ reg compact (supp.trans room)).symm.trans
    (setIntegral_congr_fun op.measurableSet fun _ _ => mul_comm _ _))
  rw [← integral_neg]
  refine setIntegral_congr_fun op.measurableSet fun y _ => ?_
  have d := ((b.contDiff_normed (μ := ν) (n := 1)).differentiable one_ne_zero (x-y)).hasFDerivAt
  have eq : fderiv ℝ ψ y = (fderiv ℝ (b.normed ν) (x-y)).comp (-ContinuousLinearMap.id ℝ E) :=
    (d.comp y ((hasFDerivAt_id y).const_sub x)).fderiv
  simp only [eq, comp_apply, neg_apply, id_apply, map_neg, mul_neg, neg_neg, mul_comm]

/-- A single scalar test of a vector-valued weak derivative suffices
for the same scalar component of the derivative of the convolution. -/
theorem directional_smooth_of_weak {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E → F} {G : E → E →L[ℝ] F} {v : E}
    (T : F →L[ℝ] ℝ) (op : IsOpen U) (hf : LocallyIntegrable f ν) (hg : LocallyIntegrable G ν)
    (h : HasWeakDirectionalOn ν U (fun y => T (f y)) (fun y => T (G y v)) v)
    (b : ContDiffBump (0 : E)) {x : E} (room : closedBall x b.rOut ⊆ U) :
    T (fderiv ℝ (smooth ν b f) x v) = T (smooth ν b G x v) := by
  let L := lsmul ℝ (E := F) ℝ
  let A := T.comp (ContinuousLinearMap.apply ℝ F v)
  have reg : ContDiff ℝ 1 (b.normed ν) := b.contDiff_normed
  have supp := b.hasCompactSupport_normed (μ := ν)
  have der := supp.hasFDerivAt_convolution_left L reg hf x
  have left := ((supp.fderiv ℝ).convolutionExists_left (L.precompL E)
    (reg.continuous_fderiv one_ne_zero) hf x).integrable_swap
  have right := (supp.convolutionExists_left (lsmul ℝ ℝ) reg.continuous hg x).integrable_swap
  change A (fderiv ℝ (b.normed ν ⋆[L, ν] f) x) = A ((b.normed ν ⋆[lsmul ℝ ℝ, ν] G) x)
  rw [der.fderiv, convolution_eq_swap, convolution_eq_swap,
    ← A.integral_comp_comm left, ← A.integral_comp_comm right]
  simp only [A, L, comp_apply, apply_apply, precompL_apply, lsmul_apply,
    ContinuousLinearMap.map_smul, smul_eq_mul]
  exact kernel_pairing op h b room

variable {f : E → ℝ} {G : E → E →L[ℝ] ℝ} {B : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem fderiv_smooth_of_weak (op : IsOpen U) (hf : Integrable f ν) (hg : Integrable G ν)
    (h : HasWeakDifferentialOn ν U f G) (b : ContDiffBump (0 : E)) {x : E}
    (room : closedBall x b.rOut ⊆ U) :
    fderiv ℝ (smooth ν b f) x = smooth ν b G x := by
  ext v
  exact directional_smooth_of_weak (ContinuousLinearMap.id ℝ ℝ) op hf.locallyIntegrable
    hg.locallyIntegrable (h v) b room

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem second_smooth_of_weak (op : IsOpen U) (hg : Integrable G ν) (hb : Integrable B ν)
    (k : HasWeakSecondOn ν U G B) (b : ContDiffBump (0 : E)) {x : E}
    (room : closedBall x b.rOut ⊆ U) :
    fderiv ℝ (smooth ν b G) x = smooth ν b B x := by
  ext v w
  exact directional_smooth_of_weak (ContinuousLinearMap.apply ℝ ℝ w) op hg.locallyIntegrable
    hb.locallyIntegrable (k w v) b room

/-- Compactness of the closed kernel ball gives the first derivative
identity near the point, so the same ball suffices for the Hessian. -/
theorem fderiv_fderiv_smooth_of_weak (op : IsOpen U) (hf : Integrable f ν)
    (hg : Integrable G ν) (hb : Integrable B ν)
    (h : HasWeakDifferentialOn ν U f G) (k : HasWeakSecondOn ν U G B)
    (b : ContDiffBump (0 : E)) {x : E} (room : closedBall x b.rOut ⊆ U) :
    fderiv ℝ (fderiv ℝ (smooth ν b f)) x = smooth ν b B x := by
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0 : E) b.rOut, z + y ∈ U := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    refine (continuousAt_snd.add continuousAt_fst).eventually (op.eventually_mem (room ?_))
    simpa only [Pi.add_apply, mem_closedBall, dist_eq_norm_sub, add_sub_cancel_right, sub_zero] using hz
  have eq : fderiv ℝ (smooth ν b f) =ᶠ[𝓝 x] smooth ν b G := by
    filter_upwards [near] with y hy
    refine fderiv_smooth_of_weak op hf hg h b fun z hz => ?_
    rw [mem_closedBall, dist_eq_norm_sub] at hz
    simpa only [sub_add_cancel] using hy (z-y) (mem_closedBall_zero_iff.mpr hz)
  rw [eq.fderiv_eq, second_smooth_of_weak op hg hb k b room]

end Kahler.Mollify
