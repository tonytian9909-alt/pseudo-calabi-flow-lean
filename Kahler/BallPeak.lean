module

public import Kahler.HolderSpaces.UnitBallInterpolation
public import Kahler.DiscreteInterpolation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Detecting peaks by interior balls

A value near the supremum persists on a smaller ball whose center
is shifted towards the origin. Interpolation of the first derivative
makes the fourth power estimate independent of the peak height.
-/
@[expose] public section
namespace Kahler

/-- Interpolate the first term with the two endpoints. The successive
cost exponents are `1, 2, ..., k`. -/
theorem interpolation_first (M : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A) (h : ∀ j, 0 ≤ M j)
    (step : ∀ j, M (j+1) ^ 2 ≤ A * (M j * M (j+2))) (k : ℕ) :
    M 1 ^ (k+1) ≤ A ^ (k*(k+1)/2) * (M 0 ^ k * M (k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have cross := interpolation_cross M ha h step 0 (k+1)
    simp only [zero_add] at cross
    have cost : (k+1)*(k+2)/2 = k*(k+1)/2 + (k+1) := by
      rw [show (k+1)*(k+2) = k*(k+1)+2*(k+1) by ring, Nat.add_mul_div_left _ _ (by decide)]
    calc
      M 1 ^ (k+1+1) = M 1 ^ (k+1) * M 1 := pow_succ _ _
      _ ≤ (A ^ (k*(k+1)/2) * (M 0 ^ k * M (k+1))) * M 1 :=
        mul_le_mul_of_nonneg_right ih (h 1)
      _ = (A ^ (k*(k+1)/2) * M 0 ^ k) * (M 1 * M (k+1)) := by ring
      _ ≤ (A ^ (k*(k+1)/2) * M 0 ^ k) * (A ^ (k+1) * (M 0 * M (k+2))) :=
        mul_le_mul_of_nonneg_left cross (mul_nonneg (pow_nonneg ha _) (pow_nonneg (h 0) _))
      _ = _ := by rw [cost, pow_add, pow_succ (M 0)]; ring

namespace Spatial
open Metric

variable {ι : Type*} [Finite ι]

/-- The constant depends only on the derivative order and the high norm bound. -/
noncomputable def peakCost (n : ℕ) (A : ℝ) : ℝ :=
  (4 * 4^n * 36^(n*(n-1)/2) * A)^2

theorem peakCost_nonneg (n : ℕ) (A : ℝ) : 0 ≤ peakCost n A := sq_nonneg _

private theorem peak_algebra {n : ℕ} {A D m p r : ℝ} (hn : 1 ≤ n)
    (hm : 0 < m) (hr : 0 < r) (eq : 4 * p * r = m)
    (first : p^n ≤ 36^(n*(n-1)/2) * (m^(n-1) * A))
    (test : (m/4)^2 * r^(2*n) ≤ D) : m^4 ≤ peakCost n A * D := by
  have lower : m ≤ 4^n * 36^(n*(n-1)/2) * A * r^n := by
    apply le_of_mul_le_mul_left _ (pow_pos hm (n-1))
    calc
      m^(n-1) * m = m^n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      _ = 4^n * p^n * r^n := by rw [← mul_pow, ← mul_pow, eq]
      _ ≤ 4^n * (36^(n*(n-1)/2) * (m^(n-1) * A)) * r^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left first (by positivity))
          (pow_nonneg hr.le _)
      _ = _ := by ring
  calc
    m^4 = (m*m)^2 := by ring
    _ ≤ (m * (4^n * 36^(n*(n-1)/2) * A * r^n))^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left lower hm.le) _
    _ = peakCost n A * ((m/4)^2 * r^(2*n)) := by
      rw [peakCost, Nat.mul_comm 2 n, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left test (peakCost_nonneg _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : ι → E → ℝ} {n : ℕ} {A D : ℝ}

namespace OnBalls

theorem first_power {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F}
    (hf : OnBalls f) (hn : 1 ≤ n) (bound : ballNorm f n ≤ A) :
    ballNorm f 1 ^ n ≤ 36^(n*(n-1)/2) * (ballNorm f 0 ^ (n-1) * A) := by
  have first := interpolation_first _ (by norm_num) hf.nonneg hf.adjacent (n-1)
  rw [Nat.sub_add_cancel hn, Nat.mul_comm (n-1)] at first
  exact first.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left bound (pow_nonneg (hf.nonneg 0) _)) (by positivity))

/-- The peak is sought on the open ball. Neither the supremum nor any
derivative is required to attain its norm there. -/
theorem peak_ball (hf : OnBalls f) (hm : 0 < ballNorm f 0) :
    ∃ j y r, 0 < r ∧ r ≤ 1 ∧ 4 * ballNorm f 1 * r = ballNorm f 0 ∧
      ball y r ⊆ ball 0 1 ∧ ∀ z ∈ ball y r, ballNorm f 0 / 4 ≤ |f j z| := by
  let m := ballNorm f 0
  let p := ballNorm f 1
  have near : ∃ j, ∃ x ∈ ball (0:E) 1, 3*m/4 < ‖f j x‖ := by
    by_contra! h
    have le : m ≤ 3*m/4 := by
      refine ballNorm_le (by unfold m; positivity) fun i k hk x hx => ?_
      rw [Nat.eq_zero_of_le_zero hk, norm_iteratedFDeriv_zero]
      exact h i x hx
    change 0 < m at hm
    linarith
  obtain ⟨j,x,hx,high⟩ := near
  have mp : m ≤ p := hf.mono zero_le_one
  have hp : 0 < p := hm.trans_le mp
  let r := m / (4*p)
  have hr : 0 < r := div_pos hm (by positivity)
  have small : r ≤ 1 := (div_le_one (by positivity : 0 < 4*p)).mpr (by linarith)
  have eq : 4*p*r = m := mul_div_cancel₀ _ (by positivity)
  let y := (1-r) • x
  have inside : ball y r ⊆ ball 0 1 := by
    apply ball_subset_ball'
    unfold y
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr small)]
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr small) (mem_ball_zero_iff.mp hx).le]
  have shift : dist x y ≤ r := by
    rw [dist_eq_norm, show x - y = r • x by simp [y, sub_smul], norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.mp hx).le
  refine ⟨j,y,r,hr,small,eq,inside,fun z hz => ?_⟩
  have cap : ∀ w ∈ ball (0:E) 1, ‖fderiv ℝ (f j) w‖ ≤ p := by
    intro w hw
    rw [← norm_iteratedFDeriv_one]
    exact hf.le j le_rfl hw
  have diff : ‖f j x - f j z‖ ≤ p * (r+r) := by
    refine ((convex_ball (0:E) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hf.at_ball j hw).differentiableAt (by simp)) cap (inside hz) hx).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ((dist_triangle_right x z y).trans
      (add_le_add shift (mem_ball.mp hz).le)) hp.le
  rw [← Real.norm_eq_abs]
  change m/4 ≤ _
  linarith only [high, eq, diff, norm_sub_norm_le (f j x) (f j z)]

variable (hf : OnBalls f) (hn : 1 ≤ n) (bound : ballNorm f n ≤ A)
include hf hn bound

theorem peak_bound (hd : 0 ≤ D)
    (test : ∀ j y r a, 0 < r → r ≤ 1 → 0 ≤ a → ball y r ⊆ ball 0 1 →
      (∀ z ∈ ball y r, a ≤ |f j z|) → a^2 * r^(2*n) ≤ D) :
    ballNorm f 0 ^ 4 ≤ peakCost n A * D := by
  rcases (hf.nonneg 0).eq_or_lt with h | hm
  · rw [← h, zero_pow (by decide : 4 ≠ 0)]
    exact mul_nonneg (peakCost_nonneg _ _) hd
  obtain ⟨j,y,r,hr,small,eq,inside,low⟩ := hf.peak_ball hm
  exact peak_algebra hn hm hr eq (hf.first_power hn bound)
    (test j y r _ hr small (by positivity) inside low)

theorem peak_point (test : ∀ j y r a, 0 < r → r ≤ 1 → 0 ≤ a → ball y r ⊆ ball 0 1 →
      (∀ z ∈ ball y r, a ≤ |f j z|) → a^2 * r^(2*n) ≤ D)
    (i : ι) {x : E} (hx : x ∈ ball (0:E) 1) :
    |f i x|^4 ≤ peakCost n A * D := by
  have hd : 0 ≤ D := by
    simpa using test i 0 1 0 zero_lt_one le_rfl le_rfl (by rfl) (fun _ _ => abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hf.point i 0 hx) _).trans (hf.peak_bound hn bound hd test)

end OnBalls
end Spatial
end Kahler
