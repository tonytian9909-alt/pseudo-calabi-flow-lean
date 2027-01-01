module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Real quadratic estimates for mixed terms -/

@[expose] public section
namespace Kahler

/-- Scalar Young bound from a Gram determinant. The pairing may have either sign. -/
theorem gram_young {X Y z w : ℝ} (a : ℝ) (hw : 0 < w) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hz : z^2 ≤ X*Y) :
    a*z ≤ w*X + a^2/(4*w)*Y := by
  rcases hX.eq_or_lt with hx | hx
  · have h : z = 0 := by nlinarith [show z^2 ≤ 0 by simpa [← hx] using hz]
    rw [h, mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4*w*X by positivity)
  have eq : 4*w*X*(a^2/(4*w)*Y) = a^2*(X*Y) := by field_simp
  rw [mul_add, eq]
  linarith only [sq_nonneg (2*w*X-a*z), mul_le_mul_of_nonneg_left hz (sq_nonneg a)]

/-- A signed cross term can be absorbed with no positivity requirement on z. -/
theorem complete_square {S A Q z : ℝ} (hs : 0 < S) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hz : z^2 ≤ A*Q) : 2*z ≤ A*S + Q/S := by
  have h := gram_young 2 hs ha hq hz
  have eq : (2:ℝ)^2/(4*S)*Q = Q/S := by field_simp; ring
  rw [eq, mul_comm S] at h
  exact h

/-- For two Hessian contractions, consume the entire pure Hessian I
and only θ of the mixed Hessian H. The free parameter makes the remaining
coercivity and the price for differentiating the weight explicit. -/
theorem hessian_absorption {A I H x y θ : ℝ} (hθ : 0 < θ) (ha : 0 ≤ A)
    (hi : 0 ≤ I) (hh : 0 ≤ H) (hx : x^2 ≤ A*I) (hy : y^2 ≤ A*H) :
    (1-θ)*H - A/θ ≤ A + I + H + 2*x + 2*y := by
  have h₁ := complete_square zero_lt_one ha hi (z := -x) (by simpa using hx)
  have h₂ := gram_young (-2) hθ hh ha (z := y) (by simpa [mul_comm] using hy)
  have eq : (-2:ℝ)^2/(4*θ)*A = A/θ := by field_simp; ring
  rw [eq] at h₂
  linarith only [h₁, h₂]

end Kahler
