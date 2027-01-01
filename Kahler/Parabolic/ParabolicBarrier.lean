module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A quadratic barrier on an unbounded spatial cylinder -/
@[expose] public section
namespace Kahler
open Set Metric Function

/-- A positive value of a bounded function with nonpositive initial
values gives a positive maximum after a small coercive perturbation.
The penalty slope K is chosen before the perturbation size. -/
theorem positive_barrier_max {W : Type*} [NormedAddCommGroup W] [ProperSpace W]
    {u : ℝ → W → ℝ} {T K M t : ℝ} {x : W}
    (hc : ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ))
    (cap : ∀ s ∈ Icc (0:ℝ) T, ∀ y, u s y ≤ M) (ini : ∀ y, u 0 y ≤ 0)
    (hk : 0 ≤ K) (ht : t ∈ Icc 0 T) (hp : 0 < u t x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r ∈ Ioc (0:ℝ) T, ∃ z : W,
      ∀ s ∈ Icc (0:ℝ) T, ∀ y,
        u s y - ε * ‖y‖^2 - ε*K*s ≤ u r z - ε * ‖z‖^2 - ε*K*r := by
  have tn := ht.1
  have ht' : 0 < ‖x‖^2 + K*t + 1 := by positivity
  let ε := u t x / (‖x‖^2 + K*t + 1)
  have he : 0 < ε := div_pos hp ht'
  let v (p : ℝ × W) := u p.1 p.2 - ε * ‖p.2‖^2 - ε*K*p.1
  have pos : 0 < v (t,x) := by
    have eq := div_mul_cancel₀ (u t x) ht'.ne'
    change ε * (‖x‖^2 + K*t + 1) = u t x at eq
    change 0 < u t x - ε * ‖x‖^2 - ε*K*t
    linarith only [eq,he]
  let B := closedBall (0:W) (Real.sqrt (M / ε))
  have inside (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) (y : W) (hy : 0 < v (s,y)) : y ∈ B := by
    unfold B
    rw [mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ he]
    change 0 < u s y - ε * ‖y‖^2 - ε*K*s at hy
    linarith only [cap s hs y, hy, mul_nonneg (mul_nonneg he.le hk) hs.1]
  have comp : IsCompact (Icc (0:ℝ) T ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have cv : ContinuousOn v (Icc (0:ℝ) T ×ˢ univ) :=
    (hc.sub (continuous_const.mul (continuous_snd.norm.pow 2)).continuousOn).sub
      (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨r,z⟩,⟨hr,_⟩,hm⟩ := comp.exists_isMaxOn
    ⟨(t,x),ht,inside t ht x pos⟩ (cv.mono (prod_mono Subset.rfl (subset_univ B)))
  have pp : 0 < v (r,z) := pos.trans_le (hm (a := (t,x)) ⟨ht,inside t ht x pos⟩)
  change r ∈ Icc (0:ℝ) T at hr
  have rp : 0 < r := by
    rcases hr.1.eq_or_lt with eq|lt
    · subst r
      change 0 < u 0 z - ε * ‖z‖^2 - ε*K*0 at pp
      linarith only [pp,ini z,mul_nonneg he.le (sq_nonneg ‖z‖)]
    exact lt
  refine ⟨ε,he,r,⟨rp,hr.2⟩,z,fun s hs y => ?_⟩
  rcases le_or_gt (v (s,y)) 0 with h|h
  · exact h.trans pp.le
  exact hm (a := (s,y)) ⟨hs,inside s hs y h⟩

end Kahler
