module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Midpoint estimates from adjacent interpolation inequalities

Compare two successive ratios by cross multiplication. A zero at the
index that would be cancelled makes the desired estimate automatic.
The sequence need not be positive or monotone.
-/
@[expose] public section
namespace Kahler

variable (M : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A) (h : ∀ j, 0 ≤ M j)
  (step : ∀ j, M (j+1) ^ 2 ≤ A * (M j * M (j+2)))

include ha h step

/-- Moving two factors one place apart costs one power of `A` for each
index between the two successive ratios. -/
theorem interpolation_cross (i n : ℕ) :
    M (i+1) * M (i+n) ≤ A ^ n * (M i * M (i+n+1)) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    change M (i+1) * M (i+n+1) ≤ A ^ (n+1) * (M i * M (i+n+2))
    rcases (h (i+n+1)).eq_or_lt with zero | pos
    · rw [← zero, mul_zero]
      exact mul_nonneg (pow_nonneg ha _) (mul_nonneg (h _) (h _))
    apply le_of_mul_le_mul_right _ pos
    calc
      _ = M (i+1) * M (i+n+1) ^ 2 := by rw [mul_assoc, sq]
      _ ≤ M (i+1) * (A * (M (i+n) * M (i+n+2))) :=
        mul_le_mul_of_nonneg_left (step (i+n)) (h _)
      _ = (A * M (i+n+2)) * (M (i+1) * M (i+n)) := by ring
      _ ≤ (A * M (i+n+2)) * (A ^ n * (M i * M (i+n+1))) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg ha (h _))
      _ = _ := by rw [pow_succ]; ring

/-- The successive costs from the center outwards have exponents
`1, 3, ..., 2k-1`, with sum `k²`. -/
theorem midpoint_interpolation_from (i k : ℕ) :
    M (i+k) ^ 2 ≤ A ^ (k*k) * (M i * M (i+2*k)) := by
  induction k generalizing i with
  | zero => simp [sq]
  | succ k ih =>
    have inner := ih (i+1)
    rw [show i+1+k = i+k.succ by omega, show i+1+2*k = i+(2*k+1) by omega] at inner
    refine inner.trans ?_
    have outer := interpolation_cross M ha h step i (2*k+1)
    rw [show i+(2*k+1)+1 = i+2*k.succ by omega] at outer
    refine (mul_le_mul_of_nonneg_left outer (pow_nonneg ha (k*k))).trans_eq ?_
    rw [← mul_assoc, ← pow_add, show k*k + (2*k+1) = (k+1)*(k+1) by ring]

theorem midpoint_interpolation (k : ℕ) :
    M k ^ 2 ≤ A ^ (k*k) * (M 0 * M (2*k)) := by
  simpa only [zero_add] using midpoint_interpolation_from M ha h step 0 k

end Kahler
