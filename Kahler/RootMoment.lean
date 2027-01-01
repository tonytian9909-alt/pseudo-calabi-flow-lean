module

public import Kahler.IntegralGram
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! # Square-root mass from an exponential moment

The two factors in the Cauchy–Schwarz estimate are integrated against
the same finite measure. Only the density w has unit mass.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

/-- The Cauchy–Schwarz step in Tian–Zheng, Claim 3.18. The constant 1
accounts for the region where f is below the threshold m. -/
theorem root_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w f : X → ℝ} {D m M V : ℝ} (hd : 0 < D) (hf : Measurable f)
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ) (one : ∫ x, w x ∂μ = 1)
    (he : Integrable (fun x => Real.exp (D * (f x - m)) * w x) μ)
    (cap : (∫ x, Real.exp (D * (f x - m)) * w x ∂μ) ≤ M)
    (ann : (∫ x, Real.exp (-D * max (f x - m) 0) ∂μ) ≤ V) :
    Integrable (fun x => Real.sqrt (w x)) μ ∧
      (∫ x, Real.sqrt (w x) ∂μ)^2 ≤ (1 + M) * V := by
  have root : Integrable (fun x => Real.sqrt (w x)) μ := by
    refine (hi.add (integrable_const (1 : ℝ))).mono'
      hi.aemeasurable.sqrt.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (w x) ≤ w x + 1
    linarith only [sq_nonneg (Real.sqrt (w x) - 1), Real.sq_sqrt (hw x), Real.sqrt_nonneg (w x)]
  let a (x : X) := w x + Real.exp (D * (f x - m)) * w x
  let b (x : X) := Real.exp (-D * max (f x - m) 0)
  have ia : Integrable a μ := hi.add he
  have ib : Integrable b μ := by
    have mb : Measurable b :=
      (measurable_const.mul ((hf.sub measurable_const).max measurable_const)).exp
    refine (integrable_const (1 : ℝ)).mono' mb.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (le_max_right _ _))
  have pa (x : X) : 0 ≤ a x := add_nonneg (hw x) (mul_nonneg (Real.exp_pos _).le (hw x))
  have pb (x : X) : 0 ≤ b x := (Real.exp_pos _).le
  have cmp (x : X) : Real.sqrt (w x) ^ 2 ≤ a x * b x := by
    rw [Real.sq_sqrt (hw x)]
    unfold a b
    rcases le_total (f x - m) 0 with l | h
    · rw [max_eq_right l, mul_zero, Real.exp_zero, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hw x))
    rw [max_eq_left h, add_mul, mul_right_comm (Real.exp _), ← Real.exp_add,
      neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (hw x) (Real.exp_pos _).le)
  refine ⟨root,(integral_gram ia ib root pa pb cmp).trans ?_⟩
  have first : (∫ x, a x ∂μ) ≤ 1 + M := by
    unfold a
    rw [integral_add hi he,one]
    exact add_le_add_right cap _
  exact mul_le_mul first ann (integral_nonneg pb) ((integral_nonneg pa).trans first)

end Kahler
