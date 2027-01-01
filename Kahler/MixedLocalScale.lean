module

public import Kahler.MixedPencil
import Kahler.Density
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-! # Local homogeneity of mixed volume tests

Scaling the reference form by a constant on the nonzero set of a
test scales the k-th mixed coefficient by the complementary power.
No global rescaling of a Kähler class is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Polynomial MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [Countable κ] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  {b c w : a.Potential} (u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {r : ℝ}

local notation "n" => Fintype.card ι

/-- Evaluate an affine pencil against any one fixed volume. -/
theorem volumePencil_integral (b c : a.Potential) (f : M → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    c.volumePencil u ν f t = ∫ x,
      (c.metric (a.index x) (a.point x) + t • u.metric (a.index x) (a.point x)).det.re /
      (b.metric (a.index x) (a.point x)).det.re * f x ∂b.volume ν := by
  rw [volumePencil, b.volume_ratio ν _, integral_exp_density (b.continuous_ratio _),
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  have ratio := b.exp_ratio (c.segment u (t/(1+t))) (a.point_mem x)
  rw [a.point_eq] at ratio
  rw [ratio, ← c.pencil_metric u ht (a.point_mem x), Matrix.det_smul_of_tower, Complex.smul_re,
    smul_eq_mul]
  ring

theorem volumePencil_local_scale {f : M → ℝ}
    (scale : ∀ i y, y ∈ (a.e i).source → f (a.e i y) ≠ 0 → c.metric i y = r • b.metric i y)
    (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    c.volumePencil u ν f (r*t) = r ^ n * b.volumePencil u ν f t := by
  rw [volumePencil_integral u ν b c f (mul_nonneg hr ht), volumePencil_integral u ν b b f ht,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases hx : f x = 0
  · simp only [hx, mul_zero]
  have h := scale _ _ (a.point_mem x) (by rw [a.point_eq]; exact hx)
  rw [h, ← smul_smul, ← smul_add, Matrix.det_smul_of_tower, Complex.smul_re, smul_eq_mul]
  ring

variable [CompactSpace M] {g : C(M,ℝ)}

theorem mixedPower_local_scale (hr : 0 < r)
    (scale : ∀ i y, y ∈ (a.e i).source → g (a.e i y) ≠ 0 → c.metric i y = r • b.metric i y)
    {k : ℕ} (hk : k ≤ n) :
    c.mixedPower u ν k g = r ^ (n - k) * b.mixedPower u ν k g := by
  have pol : (c.testedPolynomial u ν g).comp (C r * X) =
      C (r ^ n) * b.testedPolynomial u ν g := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro t ht
    have pos : 0 < t := ht
    change eval t _ = eval t _
    rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C,
      c.testedPolynomial_eval _ _ _ _ (mul_pos hr pos).le,
      b.testedPolynomial_eval _ _ _ _ pos.le]
    exact volumePencil_local_scale u ν (f := g) scale hr.le pos.le
  have h := congrArg (fun p : ℝ[X] => p.coeff k) pol
  rw [comp_C_mul_X_coeff, coeff_C_mul] at h
  apply mul_right_cancel₀ (pow_ne_zero k hr.ne')
  rw [mixedPower, h, mixedPower, mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]

theorem mixedPower_segment_scale (hr : 0 < r)
    (scale : ∀ i y, y ∈ (a.e i).source → g (a.e i y) ≠ 0 → w.metric i y = (1+r) • b.metric i y)
    {k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (b.segment w s).mixedPower u ν k g = (1+s*r) ^ (n-k) * b.mixedPower u ν k g := by
  refine mixedPower_local_scale u ν (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hs.1 hr.le)) ?_ hk
  intro i y hy hg
  rw [b.segment_metric w hs hy, scale i y hy hg, add_smul, one_smul, add_sub_cancel_left,
    smul_smul, add_smul, one_smul]

end Kahler.ComplexCover.Potential
