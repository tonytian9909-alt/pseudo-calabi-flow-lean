module

public import Kahler.HolderSpaces.UnitBallInterpolation
public import Kahler.HolderSpaces.UnitBallHolder

/-! # Absorbing a middle derivative norm on a family of unit balls

An estimate of order 2k by order k closes against the zeroth norm.
The constant is fixed before the family of functions and works for
tensor targets as well. For scalar targets one can then bound every
directional Hölder norm of order strictly below 2k.
-/
@[expose] public section
namespace Kahler

/-- Squaring the upper estimate permits cancellation of the high norm
even when the low norm can vanish. -/
theorem absorb_midpoint {low mid high A C : ℝ} (hl : 0 ≤ low) (hh : 0 ≤ high)
    (hc : 0 ≤ C) (interp : mid ^ 2 ≤ C * (low * high)) (est : high ≤ A * mid) :
    high ≤ A ^ 2 * C * low := by
  rcases hh.eq_or_lt with zero | pos
  · exact zero.symm.le.trans (mul_nonneg (mul_nonneg (sq_nonneg _) hc) hl)
  apply le_of_mul_le_mul_right _ pos
  calc
    high * high = high ^ 2 := (sq high).symm
    _ ≤ (A * mid) ^ 2 := pow_le_pow_left₀ hh est _
    _ = A ^ 2 * mid ^ 2 := mul_pow _ _ _
    _ ≤ A ^ 2 * (C * (low * high)) := mul_le_mul_of_nonneg_left interp (sq_nonneg _)
    _ = _ := by simp only [mul_assoc]

namespace Spatial
open Metric

/-- The cost depends only on the middle order and the input estimate. -/
noncomputable def ballAbsorptionCost (k : ℕ) (A : ℝ) : ℝ := max 1 (A ^ 2 * 36 ^ (k*k))

theorem one_le_ballAbsorptionCost (k : ℕ) (A : ℝ) : 1 ≤ ballAbsorptionCost k A :=
  le_max_left _ _

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Finite ι] {A α : ℝ}

theorem OnBalls.absorb {f : ι → E → F} (hf : OnBalls f) (k : ℕ)
    (est : ballNorm f (2*k) ≤ A * ballNorm f k) :
    ballNorm f (2*k) ≤ ballAbsorptionCost k A * ballNorm f 0 :=
  (absorb_midpoint (hf.nonneg _) (hf.nonneg _) (by positivity) (hf.interpolate k) est).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hf.nonneg _))

/-- The Hölder estimate at order j uses only derivatives through order j+1. -/
theorem OnBalls.holder_of_absorption {f : ι → E → ℝ} (hf : OnBalls f) (k : ℕ)
    (est : ballNorm f (2*k) ≤ A * ballNorm f k) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (i : ι) {j : ℕ} (hj : j+1 ≤ 2*k) :
    Bound α (ball (0 : E) 1) (2 * (ballAbsorptionCost k A * ballNorm f 0)) j (f i) :=
  (hf.holder ha ha' i j).mono Set.Subset.rfl
    (mul_le_mul_of_nonneg_left ((hf.mono hj).trans (hf.absorb k est)) zero_le_two)

end Spatial
end Kahler
