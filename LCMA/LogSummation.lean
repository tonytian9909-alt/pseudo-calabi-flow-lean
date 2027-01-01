module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic summation in Tian–Zheng §5.4.3

The terms are nonnegative extended norms. We construct a summable
majorant before using a real-valued geometric series. The initial
cutoff R depends only on t, whereas the ratio depends only on δ.
-/
@[expose] public section
noncomputable section
namespace LCMA.LogModulus
open scoped ENNReal

variable {δ R t d Λ C S : ℝ}

/-- Lower edge of the first logarithmic band. -/
def radius (t : ℝ) : ℝ := 1 + Real.log (1 / t) / 2

theorem weight_pos (hd : 0 < d) (le : d ≤ 1) : 0 < Real.log (Real.exp 1 / d) := by
  rw [Real.log_div (Real.exp_pos _).ne' hd.ne',Real.log_exp]
  exact sub_pos.mpr ((Real.log_nonpos hd.le le).trans_lt one_pos)

theorem one_le_radius (ht : 0 < t) (le : t ≤ 1) : 1 ≤ radius t := by
  rw [radius, one_div, Real.log_inv]
  exact le_add_of_nonneg_right (div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.le le)) zero_le_two)

theorem radius_eq (ht : 0 < t) : radius t = (1 + Real.log (Real.exp 1 / t)) / 2 := by
  rw [radius, one_div, Real.log_inv, Real.log_div (Real.exp_pos _).ne' ht.ne', Real.log_exp]
  ring

/-- This identity handles the low band without a separate square root estimate. -/
theorem low_eq (ht : 0 < t) : t * Real.exp (radius t) = Real.exp 2 * Real.exp (-radius t) := by
  calc
    _ = Real.exp (Real.log t + radius t) := by rw [Real.exp_add,Real.exp_log ht]
    _ = _ := by rw [← Real.exp_add, radius, one_div, Real.log_inv]; congr 1; ring

/-- Explicit choice Cδ = δ^δ for the exponential tail. -/
theorem exp_neg_le (hδ : 0 < δ) (hR : 0 < R) :
    Real.exp (-R) ≤ δ ^ δ * R ^ (-δ) := by
  have bd := mul_le_mul_of_nonneg_right (Real.log_le_self (div_pos hR hδ).le) hδ.le
  rw [Real.log_div hR.ne' hδ.ne', div_mul_cancel₀ _ hδ.ne'] at bd
  rw [Real.rpow_def_of_pos hδ, Real.rpow_def_of_pos hR, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [bd])

theorem geometric (hδ : 0 < δ) (hR : 0 < R) :
    HasSum (fun j : ℕ => ((2:ℝ)^j * R) ^ (-δ))
      ((1 - (2 : ℝ) ^ (-δ))⁻¹ * R ^ (-δ)) := by
  have rate := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)
  have series := (hasSum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) rate).mul_right
    (R ^ (-δ))
  convert series using 1
  ext j
  rw [Real.mul_rpow (pow_nonneg zero_le_two j) hR.le, ← Real.rpow_natCast_mul zero_le_two,
    mul_comm (j : ℝ), Real.rpow_mul_natCast zero_le_two]

/-- S is K^(1/n) in Claim 5.22. C multiplies both summands in that claim. -/
def bandConstant (δ C S : ℝ) :=
  C * (δ ^ δ + S) * (1 - (2:ℝ) ^ (-δ))⁻¹

theorem bandConstant_nonneg (hδ : 0 < δ) (hC : 0 ≤ C) (hS : 0 ≤ S) :
    0 ≤ bandConstant δ C S := by
  have rate := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)
  exact mul_nonneg (mul_nonneg hC (add_nonneg (Real.rpow_nonneg hδ.le _) hS))
    (inv_nonneg.mpr (sub_nonneg.mpr rate.le))

theorem sum_le {z : ℕ → ℝ≥0∞} (hδ : 0 < δ) (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (cap : ∀ j : ℕ, let b := (2 : ℝ)^j * R
      z j ≤ ENNReal.ofReal (C * (Real.exp (-b) + S * b ^ (-δ)))) :
    ∑' j, z j ≤ ENNReal.ofReal (bandConstant δ C S * R ^ (-δ)) := by
  have geom := (geometric hδ hR).mul_left (C * (δ ^ δ + S))
  rw [bandConstant,mul_assoc (C * _),← geom.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun j => by positivity) geom.summable]
  apply tsum_le_tsum
  intro j
  have pos := mul_pos (pow_pos zero_lt_two j) hR
  refine (cap j).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (exp_neg_le hδ pos) le_rfl) hC

/-- Coefficient of log(e/t)^(-δ) in (5.42). -/
def coefficient (δ Λ C S : ℝ) :=
  Λ * (Real.exp 2 * δ ^ δ + bandConstant δ C S) * (2:ℝ) ^ δ

theorem coefficient_nonneg (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hS : 0 ≤ S) :
    0 ≤ coefficient δ Λ C S :=
  mul_nonneg (mul_nonneg hΛ (add_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hδ.le _)) (bandConstant_nonneg hδ hC hS)))
    (Real.rpow_nonneg zero_le_two _)

/-- Combine the low band of Claim 5.21 and all terms of Claim 5.22.
There is no a priori finiteness hypothesis on the error or the series. -/
theorem of_bands {err : ℝ≥0∞} {z : ℕ → ℝ≥0∞} (ht : 0 < t) (le : t ≤ 1)
    (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (split : err ≤ ENNReal.ofReal Λ *
      (ENNReal.ofReal (t * Real.exp (radius t)) + ∑' j, z j))
    (cap : ∀ j : ℕ, let b := (2 : ℝ)^j * radius t
      z j ≤ ENNReal.ofReal (C * (Real.exp (-b) + S * b ^ (-δ)))) :
    err ≤ ENNReal.ofReal (coefficient δ Λ C S * Real.log (Real.exp 1 / t) ^ (-δ)) := by
  have hR := one_pos.trans_le (one_le_radius ht le)
  have hL := weight_pos ht le
  have nn := bandConstant_nonneg hδ hC hS
  have shrink : radius t ^ (-δ) ≤ (2:ℝ) ^ δ * Real.log (Real.exp 1 / t) ^ (-δ) := by
    have cmp : Real.log (Real.exp 1 / t) / 2 ≤ radius t := by
      rw [radius_eq ht]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) zero_le_two
    refine (Real.rpow_le_rpow_of_nonpos (half_pos hL) cmp (neg_nonpos.mpr hδ.le)).trans_eq ?_
    rw [Real.div_rpow hL.le zero_le_two,Real.rpow_neg zero_le_two,div_inv_eq_mul,mul_comm]
  refine split.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sum_le hδ hR hC hS cap)) zero_le).trans ?_)
  rw [← ENNReal.ofReal_add (mul_pos ht (Real.exp_pos _)).le
    (mul_nonneg nn (Real.rpow_nonneg hR.le _)), ← ENNReal.ofReal_mul hΛ, low_eq ht]
  apply ENNReal.ofReal_le_ofReal
  have lo := mul_le_mul_of_nonneg_left (exp_neg_le hδ hR) (Real.exp_pos 2).le
  have first := mul_le_mul_of_nonneg_left (add_le_add lo
    (le_refl (bandConstant δ C S * radius t ^ (-δ)))) hΛ
  rw [← mul_assoc (Real.exp 2),← add_mul,← mul_assoc] at first
  refine first.trans ?_
  rw [coefficient,mul_assoc (Λ * _)]
  exact mul_le_mul_of_nonneg_left shrink (by positivity)

end LCMA.LogModulus
