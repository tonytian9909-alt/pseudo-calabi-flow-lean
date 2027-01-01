module

public import LCMA.LogSummation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The critical sum in Tian–Zheng Remark 5.23 -/
@[expose] public section
noncomputable section
namespace LCMA.LogModulus
open scoped ENNReal

variable {t C U : ℝ}

theorem exp_neg_radius_le (ht : 0 < t) : Real.exp (-radius t) ≤ Real.sqrt t := by
  rw [← Real.exp_log (Real.sqrt_pos.mpr ht),Real.log_sqrt ht.le, Real.exp_le_exp,
    radius,one_div,Real.log_inv]
  linarith

theorem dyadic_exp_le (ht : 0 < t) (le : t ≤ 1) (j : ℕ) :
    Real.exp (-(2^j * radius t)) ≤ Real.sqrt t * Real.exp (-1) ^ j := by
  have hj : (j : ℝ) + 1 ≤ 2^j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have one := one_le_radius ht le
  have step : (j:ℝ) + radius t ≤ 2^j * radius t := by
    have prod := mul_le_mul_of_nonneg_right hj (zero_le_one.trans one)
    have lower := le_mul_of_one_le_right (Nat.cast_nonneg j : (0:ℝ) ≤ j) one
    linarith only [prod,lower]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_neg_radius_le ht) (by positivity))
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [step]

def criticalConstant (C : ℝ) : ℝ :=
  max (Real.exp 2 + C * (1 - Real.exp (-1))⁻¹) C

/-- The second summand is a local mass, not the global moment.
A uniform constant per band would give a divergent series. -/
theorem critical_sum {v : ℕ → ℝ} {z : ℕ → ℝ≥0∞}
    (ht : 0 < t) (le : t ≤ 1) (hC : 0 ≤ C)
    (vn : ∀ j, 0 ≤ v j) (hs : Summable v) (bound : ∑' j, v j ≤ U)
    (cap : ∀ j : ℕ, z j ≤ ENNReal.ofReal (C * (Real.exp (-(2^j * radius t)) + v j))) :
    ENNReal.ofReal (t * Real.exp (radius t)) + ∑' j, z j ≤
      ENNReal.ofReal (criticalConstant C * (Real.sqrt t + U)) := by
  let r := Real.exp (-1)
  have hr : 0 < r := Real.exp_pos _
  have lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have geom := (hasSum_geometric_of_lt_one hr.le lt).mul_left (Real.sqrt t)
  have series := (geom.add hs.hasSum).mul_left C
  have nn : 0 ≤ ∑' j, v j := tsum_nonneg vn
  have high : ∑' j, z j ≤ ENNReal.ofReal
      (C * (Real.sqrt t * (1 - r)⁻¹ + ∑' j, v j)) := by
    rw [← series.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun j =>
      mul_nonneg hC (add_nonneg (by positivity) (vn j))) series.summable]
    exact tsum_le_tsum fun j => (cap j).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add (dyadic_exp_le ht le j) le_rfl) hC))
  refine (add_le_add le_rfl high).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by have := sub_pos.mpr lt; positivity),low_eq ht]
  apply ENNReal.ofReal_le_ofReal
  rw [criticalConstant,mul_add C,← add_assoc,mul_add (max _ _)]
  refine add_le_add ?_ (mul_le_mul (le_max_right _ _) bound nn (hC.trans (le_max_right _ _)))
  refine (add_le_add (mul_le_mul_of_nonneg_left (exp_neg_radius_le ht) (Real.exp_pos 2).le)
    le_rfl).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  unfold r
  ring

end LCMA.LogModulus
