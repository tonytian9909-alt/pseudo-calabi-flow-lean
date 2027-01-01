module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A boundary-uniform Landau inequality on the open unit ball

Move the base point towards the centre before taking a directional
difference. Both ends of the difference stay inside the ball even if
the base point is closer to the boundary than the step size.
-/
@[expose] public section
namespace Kahler
open Metric Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {A B : ℝ}

/-- A difference between two nearby points controls the derivative at
a third point. The three points need not be collinear. -/
private theorem difference_bound (h : ContDiffOn ℝ 2 f (ball 0 1)) (hb : 0 ≤ B)
    (hf : ∀ x ∈ ball (0:E) 1, ‖f x‖ ≤ A)
    (hd : ∀ x ∈ ball (0:E) 1, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    {x y z : E} (hx : x ∈ ball (0:E) 1) {r : ℝ}
    (hy : y ∈ ball (0:E) 1 ∩ closedBall x r) (hz : z ∈ ball (0:E) 1 ∩ closedBall x r) :
    ‖fderiv ℝ f x (z - y)‖ ≤ A + A + B * r * ‖z - y‖ := by
  have reg (w) (hw : w ∈ ball (0:E) 1) := h.contDiffAt (isOpen_ball.mem_nhds hw)
  have dd (w) (hw : w ∈ ball (0:E) 1) : DifferentiableAt ℝ (fderiv ℝ f) w :=
    ((reg w hw).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have bound (w) (hw : w ∈ ball (0:E) 1 ∩ closedBall x r) :
      ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ B * r :=
    ((convex_ball (0:E) 1).norm_image_sub_le_of_norm_fderiv_le
      dd hd hx hw.1).trans
        (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hw.2) hb)
  have df' (w) (hw : w ∈ ball (0:E) 1 ∩ closedBall x r) : DifferentiableAt ℝ f w :=
    (reg w hw.1).differentiableAt (by norm_num)
  have cv := (convex_ball (0:E) 1).inter (convex_closedBall x r)
  have rem := cv.norm_image_sub_le_of_norm_fderiv_le' df' bound hy hz
  exact (norm_le_norm_add_norm_sub (f z - f y) _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (hf z hz.1) (hf y hy.1))) rem)

/-- The second order estimate needs no regularity at the boundary. -/
theorem unitBall_landau (h : ContDiffOn ℝ 2 f (ball 0 1)) (ha : 0 ≤ A) (hab : A ≤ B)
    (hf : ∀ x ∈ ball (0:E) 1, ‖f x‖ ≤ A)
    (hd : ∀ x ∈ ball (0:E) 1, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (x : E) (hx : x ∈ ball (0:E) 1) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ 36 * (A * B) := by
  rcases ha.eq_or_lt with e | pos
  · subst A
    have vanish : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact norm_le_zero_iff.mp (hf y hy)
    simp [vanish.fderiv_eq]
  have hb := pos.trans_le hab
  let t := Real.sqrt (A / B)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos pos hb)
  have le : t ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hb).mpr hab)
  have scale : t ^ 2 * B = A :=
    (congrArg (· * B) (Real.sq_sqrt (div_nonneg ha hb.le))).trans (div_mul_cancel₀ A hb.ne')
  let p (w : E) := (1 - t) • x + t • w
  have inside (w : E) (hw : ‖w‖ < 1) : p w ∈ ball (0:E) 1 ∩ closedBall x (2 * t) := by
    refine ⟨convex_ball (0:E) 1 hx (mem_ball_zero_iff.mpr hw)
      (sub_nonneg.mpr le) ht.le (sub_add_cancel _ _), ?_⟩
    rw [mem_closedBall, dist_eq_norm, show p w - x = t • (w - x) by
      simp only [p,sub_smul,one_smul,smul_sub]; abel, norm_smul,Real.norm_of_nonneg ht.le, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ht.le
    linarith only [hw,mem_ball_zero_iff.mp hx]
  have estimate : ‖fderiv ℝ f x‖ ≤ 6 * t * B := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have d := difference_bound h hb.le hf hd hx (inside 0 (by simp))
      (inside ((1 / 2 : ℝ) • v) (by norm_num [norm_smul,hv]))
    have diff : p ((1 / 2 : ℝ) • v) - p 0 = (t / 2) • v := by
      simp [p,smul_smul,div_eq_mul_inv]
    rw [diff, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (half_pos ht).le, hv] at d
    apply le_of_mul_le_mul_left _ ht
    linarith only [d,scale]
  calc
    _ ≤ (6 * t * B)^2 := pow_le_pow_left₀ (norm_nonneg _) estimate _
    _ = 36 * (A * B) := by rw [← scale]; ring

end Kahler
