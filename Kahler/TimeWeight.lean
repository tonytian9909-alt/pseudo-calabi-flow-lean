module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! # Time weights for parabolic moment inequalities

The scalar arguments work on any finite half-open time interval.
No initial bound for the moment enters the estimates.
-/

@[expose] public section
noncomputable section
namespace Kahler.TimeWeight
open Set

/-- A weighted derivative bound yields a bound linear in elapsed time.
The unweighted value at the left endpoint need only be finite and continuous. -/
theorem integrate_linear {Y : ℝ → ℝ} {s T γ J : ℝ} (hγ : 0 < γ)
    (hc : ContinuousOn Y (Ico s T))
    (hd : ∀ r ∈ Ioo s T, ∃ d : ℝ, HasDerivAt Y d r ∧
      γ * (r-s) ^ (γ-1) * Y r + (r-s) ^ γ * d ≤ J) :
    ∀ t ∈ Ioo s T, (t-s) ^ γ * Y t ≤ J * (t-s) := by
  intro t ht
  let Z : ℝ → ℝ := fun r => (r-s) ^ γ * Y r - J * (r-s)
  have hzc : ContinuousOn Z (Icc s t) := by
    have hw : Continuous (fun r => (r-s) ^ γ) :=
      (Real.continuous_rpow_const hγ.le).comp (continuous_id.sub continuous_const)
    exact (hw.continuousOn.mul (hc.mono (Icc_subset_Ico_right ht.2))).sub
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hzd : ∀ r ∈ interior (Icc s t), DifferentiableAt ℝ Z r ∧ deriv Z r ≤ 0 := by
    rw [interior_Icc]
    intro r hr
    obtain ⟨d, hder, hb⟩ := hd r ⟨hr.1, hr.2.trans ht.2⟩
    have hsub := (hasDerivAt_id' r).sub_const s
    have hpow := hsub.rpow_const (p := γ) (Or.inl (sub_pos.mpr hr.1).ne')
    have hz : HasDerivAt Z _ r := (hpow.mul hder).sub (hsub.const_mul J)
    refine ⟨hz.differentiableAt, ?_⟩
    rw [hz.deriv]
    linarith only [hb]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s t) hzc
    (fun r hr => (hzd r hr).1.differentiableWithinAt) (fun r hr => (hzd r hr).2)
  have h := hanti (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le
  simp only [Z, sub_self, Real.zero_rpow hγ.ne', zero_mul, mul_zero] at h
  exact sub_nonpos.mp h

/-- Integrate a weighted derivative on any translated time window. Only
continuity at the left endpoint is needed there. -/
theorem integrate {Y : ℝ → ℝ} {s L γ J : ℝ} (hγ : 0 < γ)
    (hc : ContinuousOn Y (Ico s (s+L)))
    (hd : ∀ r ∈ Ioo s (s+L), ∃ d : ℝ, HasDerivAt Y d r ∧
      γ * (r-s) ^ (γ-1) * Y r + (r-s) ^ γ * d ≤ J) :
    ∀ t ∈ Ioo s (s+L), (t-s) ^ γ * Y t ≤ max J 0 * L := by
  intro t ht
  have h := integrate_linear hγ hc hd t ht
  exact h.trans (mul_le_mul (le_max_left _ _) (by linarith [ht.2])
    (sub_nonneg.mpr ht.1.le) (le_max_right _ _))

/-- Above the threshold the dissipative term dominates the linear one. -/
theorem riccati_comparison {p b k x : ℝ} (hp : 0 < p) (hb : 0 ≤ b) (hk : 0 < k)
    (hx : 0 ≤ x) : b * x - k * x ^ (1 + p⁻¹) ≤ b * (b / k) ^ p := by
  rcases le_total x ((b / k) ^ p) with h | h
  · exact (sub_le_self _ (mul_nonneg hk.le (Real.rpow_nonneg hx _))).trans
      (mul_le_mul_of_nonneg_left h hb)
  have h' : b / k ≤ x ^ p⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (div_nonneg hb hk.le) hx hp).mpr h
  rw [Real.rpow_one_add' hx (by positivity)]
  apply le_trans _ (mul_nonneg hb (Real.rpow_nonneg (div_nonneg hb hk.le) p))
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp h') hx]

/-- A bound for the derivative of the time-weighted moment. -/
def slopeBound (p k C T : ℝ) : ℝ :=
  (p + 1) * ((p + 1) / k) ^ p + C * T ^ (p + 1)

theorem weighted_slope {p k C T t y d : ℝ} (hp : 0 < p) (hk : 0 < k) (hC : 0 ≤ C)
    (ht : t ∈ Ioo 0 T) (hy : 0 ≤ y) (hd : d ≤ -k * y ^ (1 + p⁻¹) + C) :
    (p + 1) * t ^ p * y + t ^ (p + 1) * d ≤ slopeBound p k C T := by
  have ht0 := ht.1.le
  have he : (t ^ p * y) ^ (1 + p⁻¹) = t ^ (p + 1) * y ^ (1 + p⁻¹) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht0 _) hy, ← Real.rpow_mul ht0, mul_add, mul_one,
      mul_inv_cancel₀ hp.ne']
  have h1 := riccati_comparison hp (show 0 ≤ p + 1 by positivity) hk
    (mul_nonneg (Real.rpow_nonneg ht0 p) hy)
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg ht0 (p + 1))
  have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2.le
    (show 0 ≤ p + 1 by positivity)) hC
  unfold slopeBound
  linarith only [h1, h2, h3]

/-- The mean value theorem gives a factor of t, hence also the stronger
bound for t^p y(t) after cancellation at positive times. -/
theorem time_weight {p k C T : ℝ} {y : ℝ → ℝ} (hp : 0 < p) (hk : 0 < k) (hC : 0 ≤ C)
    (hc : ContinuousOn y (Ico 0 T)) (hy : ∀ t ∈ Ioo 0 T, 0 ≤ y t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d, HasDerivAt y d t ∧ d ≤ -k * y t ^ (1 + p⁻¹) + C)
    (t : ℝ) (ht : t ∈ Ioo 0 T) : t ^ p * y t ≤ slopeBound p k C T := by
  have h : t ^ (p+1) * y t ≤ slopeBound p k C T * t := by
    have hh : ∀ r ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt y d r ∧
        (p+1) * (r-0) ^ (p+1-1) * y r + (r-0) ^ (p+1) * d ≤ slopeBound p k C T := by
      intro r hr
      obtain ⟨d, hd', hdis⟩ := hd r hr
      refine ⟨d, hd', ?_⟩
      simpa only [sub_zero, add_sub_cancel_right] using weighted_slope hp hk hC hr (hy r hr) hdis
    simpa only [sub_zero] using integrate_linear (by positivity : 0 < p+1) hc hh t ht
  rw [Real.rpow_add_one ht.1.ne', mul_right_comm] at h
  exact le_of_mul_le_mul_right h ht.1

end Kahler.TimeWeight
