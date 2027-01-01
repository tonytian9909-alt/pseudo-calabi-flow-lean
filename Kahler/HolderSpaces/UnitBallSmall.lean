module

public import Kahler.HolderSpaces.UnitBallHolder
public import Kahler.HolderSpaces.UnitBallInterpolation
import Mathlib.Tactic.Positivity

/-! # Uniform smallness of spatial Hölder norms by interpolation

The threshold depends only on the order, the high norm bound and the
desired accuracy. The same threshold works for every exponent in [0,1].
-/
@[expose] public section
namespace Kahler.Spatial
open Metric

variable {ι : Type*} [Finite ι] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bound at order 2k converts a pointwise tolerance into a bound at
order k. The denominator stays positive even if the high norm vanishes. -/
theorem OnBalls.norm_le_of_small {f : ι → E → F} (hf : OnBalls f) (k : ℕ)
    {B ε : ℝ} (pos : 0 ≤ ε) (high : ballNorm f (2*k) ≤ B)
    (small : ∀ i, ∀ x ∈ ball 0 1, ‖f i x‖ ≤ ε^2 / (36^(k*k) * max 1 B)) :
    ballNorm f k ≤ ε := by
  have den : 0 < (36:ℝ)^(k*k) * max 1 B := by positivity
  have low : ballNorm f 0 ≤ ε^2 / (36^(k*k) * max 1 B) := by
    refine ballNorm_le (div_nonneg (sq_nonneg _) den.le) fun i j hj x hx => ?_
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
    exact small i x hx
  apply (sq_le_sq₀ (hf.nonneg _) pos).mp
  refine (hf.interpolate k).trans ?_
  calc
    _ ≤ 36^(k*k) * (ballNorm f 0 * max 1 B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (high.trans (le_max_right _ _)) (hf.nonneg 0)) (by positivity)
    _ = ballNorm f 0 * (36^(k*k) * max 1 B) := mul_left_comm _ _ _
    _ ≤ ε^2 := (le_div_iff₀ den).mp low

/-- Each directional Hölder bound costs twice the norm at order k+1. -/
theorem small_holder (k : ℕ) (B : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ f : ι → E → ℝ, OnBalls f → ballNorm f (2*(k+1)) ≤ B →
      (∀ i, ∀ x ∈ ball 0 1, |f i x| ≤ η) →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ i, Bound α (ball 0 1) ε k (f i) := by
  refine ⟨(ε/2)^2 / (36^((k+1)*(k+1)) * max 1 B),by positivity,?_⟩
  intro f hf high small α ha ha' i
  refine (hf.holder ha ha' i k).mono Set.Subset.rfl ?_
  apply (le_div_iff₀' zero_lt_two).mp
  exact hf.norm_le_of_small (k+1) (half_pos pos).le high
    (fun j x hx => by rw [Real.norm_eq_abs]; exact small j x hx)

end Kahler.Spatial
