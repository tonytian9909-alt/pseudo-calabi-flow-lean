module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Backward dyadic iteration for Tian–Zheng (3.43)–(3.46)

Subtract the fixed point of the affine majorant before iterating.
This keeps track of the full terminal error, even when it is negative.
-/
@[expose] public section
namespace Kahler
open Filter

/-- The exponent halves at each step from the terminal exponent 1/2.
The estimate holds at any starting index. -/
theorem backward_scale_bound {θ C : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1)
    {E : ℕ → ℝ → ℝ} (step : ∀ j : ℕ, ∀ b : ℝ, 0 < b → b ≤ 1/2 →
      E j (b/2) ≤ C + θ * E (j+1) b) (j n : ℕ) :
    E j ((1/2)^(n+1)) - C / (1-θ) ≤ θ^n * (E (j+n) (1/2) - C / (1-θ)) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have half : (1/2:ℝ)^(n+1) ≤ 1/2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    have fixed : C / (1-θ) * (1-θ) = C := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
    have lift := mul_le_mul_of_nonneg_left (ih (j+1)) hθ
    rw [show j+1+n = j+(n+1) by omega, ← mul_assoc, ← pow_succ'] at lift
    rw [show (1/2:ℝ)^(n+1+1) = (1/2:ℝ)^(n+1) / 2 by rw [pow_succ]; ring]
    exact le_trans (by linarith only [fixed,step j _ (by positivity) half]) lift

/-- The depth is chosen before the family E. In (3.45) the coefficient
L can absorb the time-dependent logarithm at a fixed time. The final
bound is independent of L. -/
theorem backward_scale {θ C L : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) (hc : 0 ≤ C) :
    ∃ J : ℕ, 0 < J ∧ ∀ E : ℕ → ℝ → ℝ,
      (∀ j : ℕ, ∀ b : ℝ, 0 < b → b ≤ 1/2 → E j (b/2) ≤ C + θ * E (j+1) b) →
      E J (1/2) ≤ L * (1 + (J:ℝ)) → E 0 ((1/2)^(J+1)) ≤ 1 + C / (1-θ) := by
  have decay := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ ht).add
    (tendsto_self_mul_const_pow_of_lt_one hθ ht)).const_mul L
  rw [add_zero, mul_zero] at decay
  obtain ⟨J,hJ,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (decay.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨J,hJ,fun E step last => ?_⟩
  have shift := div_nonneg hc (sub_pos.mpr ht).le
  have bound := backward_scale_bound hθ ht step 0 J
  rw [zero_add] at bound
  apply sub_le_iff_le_add.mp
  calc
    _ ≤ _ := bound
    _ ≤ θ^J * (L * (1 + (J:ℝ))) :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ shift).trans last) (pow_nonneg hθ _)
    _ = L * (θ^J + J * θ^J) := by ring
    _ ≤ 1 := small.le

end Kahler
