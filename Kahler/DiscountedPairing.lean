module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite time estimate for a shifted equation in duality

Pair a heat path with the shifted solution and with its source.
Only the first pairing is differentiated, at positive times.
-/
@[expose] public section
namespace Kahler
open Set MeasureTheory

variable {t r ε M I : ℝ} {p q : ℝ → ℝ}

/-- The terminal term retains the exact exponential discount. -/
theorem discounted_pairing (hr : 0 ≤ r)
    (cp : ContinuousOn p (Icc 0 r)) (cq : ContinuousOn q (Icc 0 r))
    (der : ∀ s ∈ Ioo 0 r, HasDerivAt p (t⁻¹ * p s - q s) s) :
    p 0 = (∫ s in (0:ℝ)..r, Real.exp (-t⁻¹ * s) * q s) + Real.exp (-t⁻¹ * r) * p r := by
  let W (s : ℝ) := Real.exp (-t⁻¹ * s)
  have cw : Continuous W := (continuous_const.mul continuous_id).rexp
  have d (s : ℝ) (hs : s ∈ Ioo 0 r) :
      HasDerivAt (fun y => W y * p y) (-(W s * q s)) s := by
    have dw : HasDerivAt W (W s * -t⁻¹) s := by
      simpa only [mul_one] using! ((hasDerivAt_id' s).const_mul (-t⁻¹)).exp
    convert dw.mul (der s hs) using 1
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
    (cw.continuousOn.mul cp) d
    ((cw.continuousOn.mul cq).neg.intervalIntegrable_of_Icc hr)
  rw [intervalIntegral.integral_neg,Pi.mul_apply,Pi.mul_apply,show W 0 = 1 by simp [W],one_mul] at eq
  change p 0 = (∫ s in (0:ℝ)..r, W s * q s) + W r * p r
  linarith only [eq]

/-- Split the source pairing at ε. The small-time bound and the
integral over the remaining times may come from different estimates. -/
theorem discounted_pairing_split (ht : 0 < t) (ht₁ : t ≤ 1) (he : 0 < ε) (le : ε ≤ r)
    (cp : ContinuousOn p (Icc 0 r)) (cq : ContinuousOn q (Icc 0 r))
    (der : ∀ s ∈ Ioo 0 r, HasDerivAt p (t⁻¹ * p s - q s) s)
    (pos : ∀ s ∈ Icc 0 r, 0 ≤ q s)
    (early : ∀ s ∈ Icc 0 ε, q s ≤ M)
    (late : (∫ s in ε..r, q s) ≤ I) :
    |p 0| ≤ ε * M + I + Real.exp (-r) * |p r| := by
  have hr := he.le.trans le
  rw [discounted_pairing (t := t) hr cp cq der]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · let f (s : ℝ) := Real.exp (-t⁻¹ * s) * q s
    have cf : ContinuousOn f (Icc 0 r) :=
      ((continuous_const.mul continuous_id).rexp.continuousOn).mul cq
    have cmp : |∫ s in (0:ℝ)..r, f s| ≤ ∫ s in (0:ℝ)..r, q s := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hr).trans
        (intervalIntegral.integral_mono_on hr (cf.intervalIntegrable_of_Icc hr).norm
          (cq.intervalIntegrable_of_Icc hr) ?_)
      intro s hs
      have hs' := pos s hs
      rw [Real.norm_of_nonneg (show 0 ≤ f s from mul_nonneg (Real.exp_pos _).le hs')]
      exact mul_le_of_le_one_left hs' (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr ht).le) hs.1))
    refine cmp.trans ?_
    have i₁ := (cq.mono (Icc_subset_Icc_right le)).intervalIntegrable_of_Icc he.le
      (μ := volume)
    have i₂ := (cq.mono (Icc_subset_Icc_left he.le)).intervalIntegrable_of_Icc le
      (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
    refine add_le_add ((intervalIntegral.integral_mono_on he.le i₁
      (intervalIntegrable_const (c := M)) early).trans_eq ?_) late
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · rw [abs_mul,abs_of_pos (Real.exp_pos _),neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (neg_le_neg (le_mul_of_one_le_left hr ((one_le_inv₀ ht).mpr ht₁)))) (abs_nonneg _)

/-- The borderline time decay 1/s produces exactly log(r/ε). -/
theorem time_integral_le_log (he : 0 < ε) (le : ε ≤ r)
    (cq : ContinuousOn q (Icc ε r)) (cap : ∀ s ∈ Icc ε r, q s ≤ M * s⁻¹) :
    (∫ s in ε..r, q s) ≤ M * Real.log (r / ε) := by
  have ci : ContinuousOn (fun s : ℝ => M * s⁻¹) (Icc ε r) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun _ h => (he.trans_le h.1).ne')
  refine (intervalIntegral.integral_mono_on le (cq.intervalIntegrable_of_Icc le)
    (ci.intervalIntegrable_of_Icc le) cap).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos he (he.trans_le le)]

end Kahler
