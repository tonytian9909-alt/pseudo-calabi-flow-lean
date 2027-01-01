module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.L2Space

/-! # From one-dimensional flux identities to the full weak equation

The test need not be radial. Along every ray the derivative of its
restriction is the ambient differential evaluated on the unit direction.
The value assigned to that direction at the origin is irrelevant.
-/
@[expose] public section
noncomputable section
namespace LCMA.RayGreen
open MeasureTheory Metric Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {R : ℝ}
local notation "d" => Module.finrank ℝ E

private theorem polar_zero {F : E → ℝ} (hi : Integrable F ν)
    (zero : ∀ θ : E, ‖θ‖ = 1 → (∫ r in Ioi (0 : ℝ), r ^ (d-1) * F (r • θ)) = 0) :
    (∫ y, F y ∂ν) = 0 := by
  let h := homeomorphUnitSphereProd E
  let g := fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) => F (h.symm x).val
  have mp := ν.measurePreserving_homeomorphUnitSphereProd
  have ig : Integrable g (ν.toSphere.prod (.volumeIoiPow (d-1))) := by
    rw [← mp.integrable_comp_emb h.measurableEmbedding]
    have co : IntegrableOn F ({0}ᶜ : Set E) ν := hi.integrableOn
    rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at co
    simpa only [g,h,Function.comp_def,Homeomorph.symm_apply_apply] using co
  have eq := mp.integral_comp h.measurableEmbedding g
  have eq' : (∫ y, F y ∂ν) = ∫ x, g x ∂ν.toSphere.prod (.volumeIoiPow (d-1)) := by
    rw [← eq]
    simp only [g,h,Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton]
  rw [eq',integral_prod _ ig]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun θ => ?_)) (integral_zero _ _)
  simp only [g,h,homeomorphUnitSphereProd_symm_apply_coe,Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun r : ℝ =>
      Real.toNNReal (r ^ (d-1)) • F (r • (θ : E))]
  · refine Eq.trans ?_ (zero θ (mem_sphere_zero_iff_norm.mp θ.property))
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro r hr
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _),smul_eq_mul]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

theorem ball_zero {F : E → ℝ} (hR : 0 < R) (hi : IntegrableOn F (ball 0 R) ν)
    (zero : ∀ θ : E, ‖θ‖ = 1 → (∫ r in (0 : ℝ)..R, r ^ (d-1) * F (r • θ)) = 0) :
    (∫ y in ball 0 R, F y ∂ν) = 0 := by
  rw [← integral_indicator measurableSet_ball]
  apply polar_zero (hi.integrable_indicator measurableSet_ball)
  intro θ hθ
  have he := zero θ hθ
  rw [intervalIntegral.integral_of_le hR.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
  have cut : (∫ r in Ioi (0 : ℝ), (Iio R).indicator (fun r => r ^ (d-1) * F (r • θ)) r) = 0 := by
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,inter_comm]
    exact he
  refine Eq.trans ?_ cut
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  by_cases hr' : r < R <;> simp [indicator,norm_smul,hθ,Real.norm_eq_abs,abs_of_pos (mem_Ioi.mp hr),hr']

/-- Integrand in Green's identity for Δ = (1/2) Δ_real. -/
def pairing (f a : ℝ → ℝ) (ξ : E → ℝ) (x : E) :=
  2 * f ‖x‖ * ξ x + a ‖x‖ * fderiv ℝ ξ x (‖x‖⁻¹ • x)

omit [Nontrivial E] [ν.IsAddHaarMeasure] in
theorem pairing_integrable {f a : ℝ → ℝ} {ξ : E → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hf : IntegrableOn (fun x => f ‖x‖) (ball (0 : E) R) ν)
    (ha : IntegrableOn (fun x => a ‖x‖) (ball (0 : E) R) ν) :
    IntegrableOn (pairing f a ξ) (ball 0 R) ν := by
  have cont := hξ.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hξ.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn cont.continuousOn
  have me : Measurable (fun x => fderiv ℝ ξ x (‖x‖⁻¹ • x)) := by fun_prop
  unfold pairing
  refine ((hf.const_mul 2).mul_bdd (c := C) hξ.continuous.aestronglyMeasurable ?_).add
    (ha.mul_bdd (c := D) me.aestronglyMeasurable ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC _ (ball_subset_closedBall hx)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    refine ((fderiv ℝ ξ x).le_opNorm _).trans (le_trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_) (hD _ (ball_subset_closedBall hx)))
    by_cases h : x = 0
    · simp [h]
    simp [norm_smul,h]

theorem weak_ball {f a : ℝ → ℝ} {ξ : E → ℝ} (hξ : ContDiff ℝ 1 ξ) (hR : 0 < R)
    (hf : IntegrableOn (fun x => f ‖x‖) (ball (0 : E) R) ν)
    (ha : IntegrableOn (fun x => a ‖x‖) (ball (0 : E) R) ν)
    (ray : ∀ v v' : ℝ → ℝ, (∀ r ∈ Icc 0 R, HasDerivAt v (v' r) r) →
      IntervalIntegrable v' volume 0 R →
      (∫ r in (0 : ℝ)..R, r ^ (d-1) * (2 * f r * v r + a r * v' r)) = 0) :
    (∫ y in ball 0 R, pairing f a ξ y ∂ν) = 0 := by
  apply ball_zero hR (pairing_integrable hξ hf ha)
  intro θ hθ
  have dξ : ∀ r ∈ Icc 0 R, HasDerivAt (fun t : ℝ => ξ (t • θ)) (fderiv ℝ ξ (r • θ) θ) r := by
    intro r _
    simpa [Function.comp_def] using ((hξ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).smul_const θ))
  have cont : Continuous (fun r : ℝ => fderiv ℝ ξ (r • θ) θ) :=
    ((hξ.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  refine Eq.trans ?_ (ray _ _ dξ (cont.intervalIntegrable _ _))
  rw [intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_of_le hR.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp [pairing,norm_smul,hθ,Real.norm_eq_abs,abs_of_pos hr.1,inv_smul_smul₀ hr.1.ne']

end LCMA.RayGreen
