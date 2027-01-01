module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed subcritical gain for the entropy Sobolev inequality -/
@[expose] public section
namespace Kahler

/-- Chosen before any density exponent or entropy threshold. -/
noncomputable def nashGain (n : ℝ) : ℝ := 1 + 1 / (2*n)

/-- At entropy order 2n the distance to the upper endpoint is
1 / (2n (2n - 1)). In particular no endpoint estimate is used. -/
theorem nashGain_gap {n : ℝ} (hn : 1 < n) :
    n * (2*n) / (n * (2*n) - 2*n + n) - nashGain n = 1 / (2*n * (2*n-1)) := by
  have pos := zero_lt_one.trans hn
  have d : 0 < 2*n-1 := by linarith
  rw [show n * (2*n) - 2*n + n = n * (2*n-1) by ring, nashGain]
  rw [mul_div_mul_left _ _ pos.ne', sub_add_eq_sub_sub, div_sub_one d.ne',
    sub_sub_cancel, div_sub_div _ _ d.ne' (mul_pos zero_lt_two pos).ne']
  rw [one_mul, mul_one, sub_sub_cancel, mul_comm (2*n-1)]

theorem nashGain_bounds {n : ℝ} (hn : 1 < n) :
    1 < nashGain n ∧ nashGain n < n * (2*n) / (n * (2*n) - 2*n + n) ∧
      nashGain n < n / (n-1) := by
  have pos := zero_lt_one.trans hn
  have d : 0 < 2*n-1 := by linarith
  refine ⟨lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos zero_lt_two pos)), ?_, ?_⟩
  · rw [← sub_pos, nashGain_gap hn]
    exact one_div_pos.mpr (mul_pos (mul_pos zero_lt_two pos) d)
  · rw [nashGain, ← lt_sub_iff_add_lt', show n / (n-1) - 1 = 1 / (n-1) by
        rw [div_sub_one (sub_pos.mpr hn).ne', sub_sub_cancel]]
    exact one_div_lt_one_div_of_lt (sub_pos.mpr hn) (by linarith)

theorem nash_exponent {n : ℝ} (hn : 1 < n) :
    ∃ χ : ℝ, 1 < χ ∧ χ < n * (2*n) / (n * (2*n) - 2*n + n) ∧ χ < n / (n-1) :=
  ⟨nashGain n, nashGain_bounds hn⟩

end Kahler
