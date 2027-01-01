module

public import Kahler.LogKernelAverage
public import Kahler.LogKernelLaplacian
import Kahler.WeightedProbability
import Mathlib.Tactic.NormNum

/-! # Logarithmic potentials with bounded total mass

The exponential is scaled by an upper bound for the mass. The estimate
is uniform even for densities whose mass tends to zero.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric Set

/-- Factor a nonnegative weight into its mass and a probability on
the given set. For zero mass any probability on the set works. -/
theorem exists_probability_of_nonneg_weight
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {s : Set X} {w : X → ℝ}
    (hs : MeasurableSet s) (hne : s.Nonempty) (hw : IntegrableOn w s ν)
    (nn : ∀ y ∈ s, 0 ≤ w y) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, y ∈ s) ∧
      ∀ f : X → ℝ, (∫ y in s, w y * f y ∂ν) = (∫ y in s, w y ∂ν) * ∫ y, f y ∂μ := by
  have nonneg : 0 ≤ᵐ[ν.restrict s] w := (ae_restrict_mem hs).mono nn
  rcases (integral_nonneg_of_ae nonneg).eq_or_lt with zero | pos
  · obtain ⟨p, hp⟩ := hne
    refine ⟨Measure.dirac p, inferInstance, (ae_dirac_iff hs).mpr hp, fun f => ?_⟩
    rw [← zero, zero_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nonneg hw).mp zero.symm] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]
  let m := ∫ y in s, w y ∂ν
  have hi : Integrable (fun y => w y / m) (ν.restrict s) := hw.div_const m
  have hn : 0 ≤ᵐ[ν.restrict s] (fun y => w y / m) :=
    nonneg.mono fun _ hy => div_nonneg hy pos.le
  refine ⟨weightMeasure (ν.restrict s) (fun y => w y / m), ?_,
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hs), fun f => ?_⟩
  · constructor
    rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div, div_self pos.ne', ENNReal.ofReal_one]
  · rw [weightMeasure, integral_withDensity_eq_integral_toReal_smul₀
      hi.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hn] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ pos.ne']

/-- On a set of finite measure, positive exponential integrability
persists after multiplying the exponent by any factor in [0,1]. -/
theorem integral_exp_mul_le
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {s : Set X}
    {F : X → ℝ} {a : ℝ} (hs : ν s ≠ ⊤)
    (hi : IntegrableOn (fun x => Real.exp (F x)) s ν) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    IntegrableOn (fun x => Real.exp (a * F x)) s ν ∧
      (∫ x in s, Real.exp (a * F x) ∂ν) ≤ ν.real s + ∫ x in s, Real.exp (F x) ∂ν := by
  have mf : AEMeasurable F (ν.restrict s) := by
    simpa only [Real.log_exp] using hi.aemeasurable.log
  have point (x : X) : Real.exp (a * F x) ≤ 1 + Real.exp (F x) := by
    rcases le_total (F x) 0 with hn | hp
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha hn)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left hp ha1)).trans
        (le_add_of_nonneg_left zero_le_one)
  have one : IntegrableOn (fun _ => (1 : ℝ)) s ν := integrableOn_const hs
  have dom : Integrable (fun x => 1 + Real.exp (F x)) (ν.restrict s) := one.add hi
  have lhs := dom.mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (mf.aestronglyMeasurable.const_mul a))
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact point x)
  refine ⟨lhs, (integral_mono lhs dom point).trans_eq ?_⟩
  rw [integral_add one hi, setIntegral_const, smul_eq_mul, mul_one]

/-- Exponential bound on a smaller disk for any nonnegative integrable
density on a disk of radius R, with total mass at most M. -/
theorem log_kernel_density_on {w : ℂ → ℝ} {M δ R r : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hR : 0 ≤ R) (hr : r ≤ R) (hw : IntegrableOn w (closedBall (0 : ℂ) R) volume)
    (nn : ∀ y ∈ closedBall (0 : ℂ) R, 0 ≤ w y) (mass : (∫ y in closedBall (0 : ℂ) R, w y) ≤ M) :
    IntegrableOn (fun x => Real.exp ((∫ y in closedBall (0 : ℂ) R, w y * -logKernel x δ y) / M))
      (closedBall (0 : ℂ) r) volume ∧
      (∫ x in closedBall (0 : ℂ) r,
        Real.exp ((∫ y in closedBall (0 : ℂ) R, w y * -logKernel x δ y) / M)) ≤
      volume.real (closedBall (0 : ℂ) r) + ∫ z in closedBall (0 : ℂ) (2 * R), ‖z‖⁻¹ := by
  obtain ⟨μ, hμ, supp, transfer⟩ := exists_probability_of_nonneg_weight measurableSet_closedBall
    ⟨0, mem_closedBall_self hR⟩ hw nn
  let F (x : ℂ) := ∫ y, -logKernel x δ y ∂μ
  have avg : IntegrableOn (fun x => Real.exp (F x)) (closedBall (0 : ℂ) R) volume ∧
      (∫ x in closedBall (0 : ℂ) R, Real.exp (F x)) ≤
      ∫ z in closedBall (0 : ℂ) (2 * R), ‖z‖⁻¹ := by
    simpa only [F, logKernel, neg_div] using log_kernel_average_le supp hδ
  let a := (∫ y in closedBall (0 : ℂ) R, w y) / M
  have ha : 0 ≤ a := div_nonneg (setIntegral_nonneg measurableSet_closedBall nn) hM.le
  have eq (x : ℂ) : (∫ y in closedBall (0 : ℂ) R, w y * -logKernel x δ y) / M = a * F x := by
    unfold a F
    rw [transfer (fun y => -logKernel x δ y), div_mul_eq_mul_div]
  simp_rw [eq]
  have inc := closedBall_subset_closedBall (x := (0 : ℂ)) hr
  have bound := integral_exp_mul_le measure_closedBall_lt_top.ne (avg.1.mono_set inc)
    ha ((div_le_one hM).mpr mass)
  refine ⟨bound.1, bound.2.trans (add_le_add le_rfl ?_)⟩
  exact (setIntegral_mono_set avg.1 (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall inc)).trans avg.2

/-- The unit disk estimate for poles lying within distance three. -/
theorem log_kernel_density_le {w : ℂ → ℝ} {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (cw : ContinuousOn w (closedBall (0 : ℂ) 3))
    (nn : ∀ y ∈ closedBall (0 : ℂ) 3, 0 ≤ w y) (mass : (∫ y in closedBall (0 : ℂ) 3, w y) ≤ M) :
    IntegrableOn (fun x => Real.exp ((∫ y in closedBall (0 : ℂ) 3, w y * -logKernel x δ y) / M))
      (closedBall (0 : ℂ) 1) volume ∧
      (∫ x in closedBall (0 : ℂ) 1,
        Real.exp ((∫ y in closedBall (0 : ℂ) 3, w y * -logKernel x δ y) / M)) ≤
      volume.real (closedBall (0 : ℂ) 1) + ∫ z in closedBall (0 : ℂ) 6, ‖z‖⁻¹ := by
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
    log_kernel_density_on (r := 1) hM hδ (by norm_num) (by norm_num)
      (cw.integrableOn_compact (isCompact_closedBall _ _)) nn mass

end Kahler
