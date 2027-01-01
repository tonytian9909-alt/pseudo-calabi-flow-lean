module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # Passing from Hermitian form bounds to the rescaled distance exponents -/
@[expose] public section
namespace PCF.LCMA

variable {r c : ℝ}

private theorem sqrt_pow (hr : 0 < r) (a : ℝ) : Real.sqrt (r ^ a) = r ^ (a/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hr.le]
  ring_nf

theorem lower_rescale (hc : 0 < c) (hr : 0 < r) (η d : ℝ) :
    (Real.sqrt (c * r ^ (1-η)))⁻¹ * d =
      (Real.sqrt c)⁻¹ * r ^ (η/2) * (d / Real.sqrt r) := by
  rw [Real.sqrt_mul hc.le, sqrt_pow hr, show (1-η)/2 = 1/2 - η/2 by ring,
    Real.rpow_sub hr, ← Real.sqrt_eq_rpow, mul_inv, inv_div]
  ring

theorem upper_rescale (hc : 0 < c) (hr : 0 < r) (p d : ℝ) :
    Real.sqrt (c * r ^ (-p)) * d / Real.sqrt r =
      Real.sqrt c / r ^ ((1+p)/2) * d := by
  rw [Real.sqrt_mul hc.le, sqrt_pow hr, neg_div,Real.rpow_neg hr.le,
    show (1+p)/2 = 1/2 + p/2 by ring,Real.rpow_add hr,← Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end PCF.LCMA
