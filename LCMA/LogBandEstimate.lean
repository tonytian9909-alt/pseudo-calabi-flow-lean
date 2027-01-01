module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Numerical bounds for a logarithmic band

Tian–Zheng, Claim 5.22. The band is b < log(e+|f|) ≤ 2b with b ≥ 1.
The bounds M and N are its L∞ and Lⁿ norms. The split inequality
(5.43b) and the late-time term I of (5.44) are supplied separately,
so the prefactors below are independent of b and the resolvent time.
-/
@[expose] public section
noncomputable section
namespace LCMA.LogBandEstimate

variable {n : ℕ} {a r b C K m Z M N I : ℝ}

def cutoff (r b : ℝ) : ℝ := r * Real.exp (-3 * b)

def steps (a b : ℝ) : ℕ := ⌈3 * b / |Real.log a|⌉₊

theorem cutoff_pos (hr : 0 < r) (b : ℝ) : 0 < cutoff r b := mul_pos hr (Real.exp_pos _)

theorem cutoff_lt (hr : 0 < r) (hb : 1 ≤ b) : cutoff r b < r :=
  mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by norm_num) (one_pos.trans_le hb)))

theorem log_ratio (hr : 0 < r) (b : ℝ) : Real.log (r / cutoff r b) = 3 * b := by
  rw [cutoff, Real.log_div hr.ne' (mul_pos hr (Real.exp_pos _)).ne',
    Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem one_le_steps (ha : 0 < a) (ha₁ : a < 1) (hb : 1 ≤ b) : 1 ≤ steps a b :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) (one_pos.trans_le hb))
    (abs_pos.mpr (Real.log_neg ha ha₁).ne))

/-- Exact least-index characterization. Equality with the cutoff
belongs to this step, without increasing J by one. -/
theorem steps_le_iff (ha : 0 < a) (ha₁ : a < 1) (hr : 0 < r) {j : ℕ} :
    steps a b ≤ j ↔ a ^ j * r ≤ cutoff r b := by
  rw [steps, Nat.ceil_le, div_le_iff₀ (abs_pos.mpr (Real.log_neg ha ha₁).ne),
    abs_of_neg (Real.log_neg ha ha₁), cutoff, mul_comm r, mul_le_mul_iff_left₀ hr,
    ← Real.log_le_log_iff (pow_pos ha _) (Real.exp_pos _), Real.log_pow, Real.log_exp,
    neg_mul, mul_neg, le_neg]

theorem step_radius_le (ha : 0 < a) (ha₁ : a < 1) (hr : 0 < r) (b : ℝ) :
    a ^ steps a b * r ≤ cutoff r b :=
  (steps_le_iff ha ha₁ hr).mp le_rfl

theorem steps_upper (hb : 1 ≤ b) (a : ℝ) :
    (steps a b : ℝ) ≤ (1 + 3 / |Real.log a|) * b := by
  have hn : 0 ≤ 3 * b / |Real.log a| :=
    div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hb)) (abs_nonneg _)
  refine (Nat.ceil_lt_add_one hn).le.trans ((add_le_add le_rfl hb).trans_eq ?_)
  ring

/-- Absorption in (5.43b) for a late-time bound I ≤ D·B. -/
theorem absorb {D B : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hB : 0 ≤ B)
    (sup : M ≤ Real.exp (2 * b))
    (split : (1 - Real.exp (-r)) * Z ≤ cutoff r b * M + I) (late : I ≤ D * B) :
    Z ≤ max 1 D / (1 - Real.exp (-r)) * (Real.exp (-b) + B) := by
  have first : cutoff r b * M ≤ Real.exp (-b) := by
    refine (mul_le_mul_of_nonneg_left sup (cutoff_pos hr b).le).trans ?_
    rw [cutoff, mul_assoc, ← Real.exp_add, show -3 * b + 2 * b = -b by ring]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hr₁
  have pos := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  rw [div_mul_eq_mul_div, le_div_iff₀' pos, mul_add]
  exact split.trans (add_le_add
    (first.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)))
    (late.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)))

/-- Constants of (5.44) are measured before replacing J by a multiple of b. -/
def higherConstant (n : ℕ) (a r C : ℝ) : ℝ :=
  max 1 (C * (1 + 3 / |Real.log a|) ^ (((n : ℝ) - 1) / n)) / (1 - Real.exp (-r))

def curveConstant (C : ℝ) : ℝ := max 1 (3 * C) / (1 - Real.exp (-1))

theorem higherConstant_pos (n : ℕ) (a C : ℝ) (hr : 0 < r) : 0 < higherConstant n a r C :=
  div_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)))

theorem curveConstant_pos (C : ℝ) : 0 < curveConstant C :=
  div_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos one_pos)))

/-- The power J^((n-1)/n) costs exactly (n-1)/n in the decay exponent.
There is no positivity requirement on that final exponent for one band. -/
theorem moment_steps (hn : 1 < n) (hb : 1 ≤ b) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (norm : N ≤ K ^ (n : ℝ)⁻¹ * b ^ (-m / n)) (a : ℝ) :
    C * N * (steps a b : ℝ) ^ (((n : ℝ) - 1) / n) ≤
      C * (1 + 3 / |Real.log a|) ^ (((n : ℝ) - 1) / n) *
        (K ^ (n : ℝ)⁻¹ * b ^ (-((m - (n : ℝ) + 1) / n))) := by
  have pos := one_pos.trans_le hb
  have np : 1 < (n : ℝ) := by exact_mod_cast hn
  have theta := div_nonneg (sub_nonneg.mpr np.le) (zero_le_one.trans np.le)
  have cmp := Real.rpow_le_rpow (Nat.cast_nonneg _) (steps_upper hb a) theta
  rw [Real.mul_rpow (by positivity) pos.le] at cmp
  refine (mul_le_mul (mul_le_mul_of_nonneg_left norm hC) cmp
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg hC (hN.trans norm))).trans_eq ?_
  rw [show -((m - (n : ℝ) + 1) / n) = -m / n + ((n : ℝ) - 1) / n by ring,
    Real.rpow_add pos]
  ring

theorem higher (hn : 1 < n) (ha : 0 < a) (ha₁ : a < 1)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hb : 1 ≤ b) (hC : 0 ≤ C) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (sup : M ≤ Real.exp (2 * b))
    (norm : N ≤ K ^ (n : ℝ)⁻¹ * b ^ (-m / n))
    (split : (1 - Real.exp (-r)) * Z ≤ cutoff r b * M + I)
    (late : ∀ j : ℕ, 1 ≤ j → a ^ j * r ≤ cutoff r b →
      I ≤ C * N * (j : ℝ) ^ (((n : ℝ) - 1) / n)) :
    Z ≤ higherConstant n a r C *
      (Real.exp (-b) + K ^ (n : ℝ)⁻¹ * b ^ (-((m - (n : ℝ) + 1) / n))) := by
  have pos := one_pos.trans_le hb
  have band := late _ (one_le_steps ha ha₁ hb) (step_radius_le ha ha₁ hr b)
  refine absorb hr hr₁ (mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg pos.le _))
    sup split (D := C * (1 + 3 / |Real.log a|) ^ (((n : ℝ) - 1) / n)) ?_
  exact band.trans (moment_steps hn hb hC hN norm a)

/-- (5.45b) retains the band mass and is usable for the critical m = 1. -/
theorem curve_moment (hb : 1 ≤ b) (hN : 0 ≤ N)
    (sup : M ≤ Real.exp (2 * b))
    (split : (1 - Real.exp (-1)) * Z ≤ cutoff 1 b * M + I)
    (late : I ≤ C * N * Real.log (1 / cutoff 1 b)) :
    Z ≤ curveConstant C * (Real.exp (-b) + b * N) := by
  refine absorb one_pos le_rfl (mul_nonneg (zero_le_one.trans hb) hN) sup split
    (D := 3 * C) (late.trans_eq ?_)
  rw [log_ratio one_pos]
  ring

theorem curve (hb : 1 ≤ b) (hN : 0 ≤ N)
    (sup : M ≤ Real.exp (2 * b)) (norm : N ≤ K * b ^ (-m))
    (split : (1 - Real.exp (-1)) * Z ≤ cutoff 1 b * M + I)
    (late : I ≤ C * N * Real.log (1 / cutoff 1 b)) :
    Z ≤ curveConstant C * (Real.exp (-b) + K * b ^ (-(m - 1))) := by
  have pos := one_pos.trans_le hb
  refine (curve_moment hb hN sup split late).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (curveConstant_pos C).le)
  refine (mul_le_mul_of_nonneg_left norm pos.le).trans_eq ?_
  rw [show -(m - 1) = 1 + -m by ring, Real.rpow_add pos, Real.rpow_one]
  ring

end LCMA.LogBandEstimate
