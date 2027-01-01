module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exponential integrability of averaged logarithmic kernels

Jensen's inequality reduces the estimate to one pole at a time.
The exceptional point is discarded in planar volume only, so the
probability measure of poles may have atoms.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set

/-- A uniform integral bound on the exponential of each kernel passes to
the exponential of its average against any probability carried by T. -/
theorem integral_exp_average_le_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopologyEither X Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    {μ : Measure Y} [IsProbabilityMeasure μ] {K : Set X} {T : Set Y} {C : ℝ}
    (hK : IsCompact K) (hT : IsCompact T) (supp : ∀ᵐ y ∂μ, y ∈ T)
    {k : X → Y → ℝ} (cont : Continuous (Function.uncurry k))
    (cap : ∀ y ∈ T, (∫ x in K, Real.exp (k x y) ∂ν) ≤ C) :
    IntegrableOn (fun x => Real.exp (∫ y, k x y ∂μ)) K ν ∧
      (∫ x in K, Real.exp (∫ y, k x y ∂μ) ∂ν) ≤ C := by
  have pair {g : X × Y → ℝ} (cg : Continuous g) :
      Integrable g ((ν.restrict K).prod μ) := by
    rw [← Measure.restrict_eq_self_of_ae_mem supp, Measure.prod_restrict]
    exact cg.continuousOn.integrableOn_compact (hK.prod hT)
  have expPair := pair cont.rexp
  have point (x : X) : Real.exp (∫ y, k x y ∂μ) ≤ ∫ y, Real.exp (k x y) ∂μ := by
    have cx : Continuous (k x) := cont.comp (continuous_const.prodMk continuous_id)
    have int {f : Y → ℝ} (cf : Continuous f) : Integrable f μ := by
      rw [← Measure.restrict_eq_self_of_ae_mem supp]
      exact cf.continuousOn.integrableOn_compact hT
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (int cx) (int cx.rexp)
  have lhs : IntegrableOn (fun x => Real.exp (∫ y, k x y ∂μ)) K ν :=
    expPair.integral_prod_left.mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (pair cont).integral_prod_left.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact point x)
  refine ⟨lhs, (integral_mono lhs expPair.integral_prod_left point).trans ?_⟩
  refine (integral_integral_swap (f := fun x y => Real.exp (k x y)) expPair).trans_le ?_
  simpa only [Function.uncurry_apply_pair, integral_const, probReal_univ, one_smul] using
    integral_mono_ae expPair.integral_prod_right (integrable_const C) (supp.mono cap)

private theorem complex_inv_norm_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex])
    (ae_of_all _ fun z => ?_) (measurable_id.norm.inv.aestronglyMeasurable)
  rw [Real.rpow_neg_one, one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

private theorem exp_log_kernel_le_inv_norm {z : ℂ} {δ : ℝ} (hz : z ≠ 0) (hδ : 0 < δ) :
    Real.exp (-Real.log (‖z‖ ^ 2 + δ) / 2) ≤ ‖z‖⁻¹ := by
  have pos := norm_pos_iff.mpr hz
  have h := Real.log_le_log (pow_pos pos 2) (le_add_of_nonneg_right hδ.le)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  calc
    _ ≤ Real.exp (-Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_log pos]

/-- The doubled disk works simultaneously for every distribution of the
poles in the original disk and every positive regularization parameter. -/
theorem log_kernel_average_le {R δ : ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (supp : ∀ᵐ y ∂μ, y ∈ closedBall (0 : ℂ) R) (hδ : 0 < δ) :
    IntegrableOn (fun x => Real.exp (∫ y, -Real.log (‖x - y‖ ^ 2 + δ) / 2 ∂μ))
      (closedBall (0 : ℂ) R) volume ∧
    (∫ x in closedBall (0 : ℂ) R, Real.exp (∫ y, -Real.log (‖x - y‖ ^ 2 + δ) / 2 ∂μ)) ≤
      ∫ z in closedBall (0 : ℂ) (2 * R), ‖z‖⁻¹ := by
  let k (z : ℂ) := -Real.log (‖z‖ ^ 2 + δ) / 2
  have cont : Continuous k :=
    ((((continuous_id.norm.pow 2).add continuous_const).log
      (fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ).ne')).neg).div_const _
  refine integral_exp_average_le_of_compact (k := fun x y => k (x - y))
    (isCompact_closedBall _ _) (isCompact_closedBall _ _) supp
    (cont.comp (continuous_fst.sub continuous_snd)) ?_
  intro y hy
  have fit : MapsTo (fun x => x + -y) (closedBall (0 : ℂ) R) (closedBall 0 (2 * R)) := by
    intro x hx
    rw [mem_closedBall_zero_iff, two_mul]
    exact (norm_add_le x (-y)).trans (add_le_add (mem_closedBall_zero_iff.mp hx)
      ((norm_neg y).trans_le (mem_closedBall_zero_iff.mp hy)))
  have inv := complex_inv_norm_locallyIntegrable.integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) (2 * R))
  simp only [sub_eq_add_neg]
  rw [← (measurePreserving_add_right volume (-y)).setIntegral_image_emb
    (MeasurableEquiv.addRight (-y)).measurableEmbedding (fun z => Real.exp (k z))]
  refine (setIntegral_mono_set (cont.rexp.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)) (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fit.image_subset)).trans ?_
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) inv
    ((ae_restrict_of_ae (volume.ae_ne 0)).mono fun _ hz => exp_log_kernel_le_inv_norm hz hδ)

/-- A positive constant chosen before the probability and the smoothing
scale. In particular the estimate is uniform as δ decreases to zero. -/
theorem log_kernel_average {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ],
      (∀ᵐ y ∂μ, y ∈ closedBall (0 : ℂ) R) → ∀ δ : ℝ, 0 < δ →
      (∫ x in closedBall (0 : ℂ) R, Real.exp (∫ y, -Real.log (‖x - y‖ ^ 2 + δ) / 2 ∂μ)) ≤ C := by
  exact ⟨max R (∫ z in closedBall (0 : ℂ) (2 * R), ‖z‖⁻¹), hR.trans_le (le_max_left _ _),
    fun _ _ supp _ hδ => (log_kernel_average_le supp hδ).2.trans (le_max_right _ _)⟩

end Kahler
