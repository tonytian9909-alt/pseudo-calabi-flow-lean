module

public import Kahler.HolderSpaces.UnitBallNorm
import Kahler.DiscreteInterpolation
import Kahler.HolderSpaces.UnitBallDerivativeBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Spatial interpolation with a constant independent of the charts -/
@[expose] public section
namespace Kahler.Spatial
open Metric
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Curry on the right so that the next application of the first-order
estimate has an operator space as its target. -/
theorem landau_derivative (j : ℕ) {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B)
    {f : E → F} (hf : ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ ∞ f x)
    (low : ∀ x ∈ ball (0:E) 1, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (high : ∀ x ∈ ball (0:E) 1, ‖iteratedFDeriv ℝ (j+2) f x‖ ≤ B)
    (x : E) (hx : x ∈ ball (0:E) 1) :
    ‖iteratedFDeriv ℝ (j+1) f x‖ ^ 2 ≤ 36 * (A * B) := by
  induction j generalizing F with
  | zero =>
    rw [norm_iteratedFDeriv_one]
    apply unitBall_landau (fun y hy => ((hf y hy).of_le (by simp)).contDiffWithinAt)
      ha hab _ _ x hx
    · simpa only [norm_iteratedFDeriv_zero] using low
    · intro y hy
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact high y hy
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    refine ih (fun y hy => (hf y hy).fderiv_right (by simp)) ?_ ?_
    · simpa only [norm_iteratedFDeriv_fderiv] using low
    · simpa only [norm_iteratedFDeriv_fderiv] using high

variable {ι : Type*} [Finite ι] [FiniteDimensional ℝ E] {f : ι → E → F}

theorem OnBalls.adjacent (hf : OnBalls f) (j : ℕ) :
    ballNorm f (j+1) ^ 2 ≤ 36 * (ballNorm f j * ballNorm f (j+2)) := by
  have a := hf.nonneg j
  have b := hf.mono (show j ≤ j+2 by omega)
  have p := mul_nonneg a (a.trans b)
  apply (Real.le_sqrt (hf.nonneg _) (mul_nonneg (by norm_num) p)).mp
  refine ballNorm_le (Real.sqrt_nonneg _) fun i m hm x hx => ?_
  apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg (by norm_num) p)).mpr
  rcases m with _ | m
  · have h := hf.le i (Nat.zero_le j) hx
    rw [sq]
    exact (mul_le_mul h (h.trans b) (norm_nonneg _) a).trans (le_mul_of_one_le_left p (by norm_num))
  · exact landau_derivative m a b (fun _ hy => hf.at_ball i hy)
      (fun _ hy => hf.le i (by omega) hy) (fun _ hy => hf.le i (by omega) hy) x hx

/-- The order-dependent cost does not involve the function, dimension
or number of charts. In particular it does not change a decay exponent. -/
theorem OnBalls.interpolate (hf : OnBalls f) (k : ℕ) :
    ballNorm f k ^ 2 ≤ 36 ^ (k*k) * (ballNorm f 0 * ballNorm f (2*k)) :=
  midpoint_interpolation _ (by norm_num) hf.nonneg hf.adjacent k

end Kahler.Spatial
