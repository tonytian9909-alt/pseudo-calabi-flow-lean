module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global quadratic remainder for the complex power

Bernoulli's inequality at the complementary exponent bounds the
remainder from below even when the base vanishes. The upper bound
uses the squared norm, whose linear part is twice the real part.
-/
@[expose] public section
namespace Kahler

/-- A quadratic lower bound for the concave power on the closed half-line. -/
theorem rpow_quadratic_lower {b x : ℝ} (hb : 0 < b) (hi : b ≤ 1) (hx : 0 ≤ x) :
    1 + b * (x - 1) - (1 - b) * (x - 1)^2 ≤ x ^ b := by
  have h := rpow_one_add_le_one_add_mul_self (show -1 ≤ x - 1 by linarith)
    (sub_nonneg.mpr hi) (show 1 - b ≤ 1 by linarith)
  rw [add_sub_cancel] at h
  have pos : 0 < 1 + (1 - b) * (x - 1) := by
    linarith only [hb, mul_nonneg (sub_nonneg.mpr hi) hx]
  apply (mul_le_mul_iff_left₀ pos).mp
  calc
    _ = x - x * ((1 - b) * (x - 1))^2 := by ring
    _ ≤ x := sub_le_self _ (mul_nonneg hx (sq_nonneg _))
    _ = x ^ b * x ^ (1 - b) := by
      rw [← Real.rpow_add_of_nonneg hx hb.le (sub_nonneg.mpr hi), add_sub_cancel,
        Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx b)

/-- The two signs have different constants for general powers in (0,1]. -/
theorem complex_power_bounds {b : ℝ} (hb : 0 < b) (hi : b ≤ 1) (z : ℂ) :
    -(1 - b) * ‖z‖^2 ≤ ‖1 + z‖^b - 1 - b * z.re ∧
    ‖1 + z‖^b - 1 - b * z.re ≤ b/2 * ‖z‖^2 := by
  constructor
  · have re : z.re ≤ ‖1 + z‖ - 1 := by
      simpa [le_sub_iff_add_le, add_comm] using Complex.re_le_norm (1 + z)
    have rev : |‖1 + z‖ - 1| ≤ ‖z‖ := by
      simpa using abs_norm_sub_norm_le (1 + z) (1 : ℂ)
    have sq := pow_le_pow_left₀ (abs_nonneg _) rev 2
    rw [sq_abs] at sq
    linarith only [rpow_quadratic_lower hb hi (norm_nonneg (1 + z)),
      mul_le_mul_of_nonneg_left re hb.le, mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr hi)]
  · have norm : ‖1 + z‖^2 = 1 + (2 * z.re + ‖z‖^2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    have h := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ 2 * z.re + ‖z‖^2 by linarith only [norm, sq_nonneg ‖1 + z‖])
      (half_pos hb).le (show b/2 ≤ 1 by linarith)
    rw [← norm, ← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ b (two_ne_zero : (2 : ℝ) ≠ 0)] at h
    linarith only [h]

/-- Tian–Zheng (3.13b). The constant 1 − b is attained at z = −1. -/
theorem complex_power_bound {b : ℝ} (hb : 0 < b) (hi : b ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |‖1 + z‖^b - 1 - b*z.re| ≤ C * ‖z‖^2 := by
  refine ⟨1 - b, by linarith, fun z => abs_le.mpr ?_⟩
  obtain ⟨lo,up⟩ := complex_power_bounds hb (by linarith) z
  rw [neg_mul] at lo
  exact ⟨lo,up.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

end Kahler
