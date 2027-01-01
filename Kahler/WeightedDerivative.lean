module

public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Pointwise gluing of directional estimates

For weights summing to one, only errors relative to the common value c
multiply derivatives of the weights. The function providing c need not
have any derivative. Inactive summands need no local estimates.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w g : ι → E → ℝ} {x : E} {c A ε : ℝ}

/-- The bound is independent of the number of active indices when the
sum of the absolute directional derivatives of the weights is controlled. -/
theorem weighted_derivative (v : E) (he : 0 ≤ ε)
    (one : ∀ y, ∑ i, w i y = 1) (pos : ∀ i, 0 ≤ w i x)
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (near : ∀ i, w i =ᶠ[𝓝 x] 0 ∨
      |g i x - c| ≤ ε ∧ |fderiv ℝ (g i) x v| ≤ A) :
    |(∑ i, w i x * g i x) - c| ≤ ε ∧
    |fderiv ℝ (fun y => ∑ i, w i y * g i y) x v| ≤
      A + ε * ∑ i, |fderiv ℝ (w i) x v| := by
  let D (i : ι) (y : E) := w i y * (g i y - c)
  have eq (y) : (∑ i, w i y * g i y) - c = ∑ i, D i y := by
    simp only [D,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul]
  have item (i : ι) : |D i x| ≤ w i x * ε ∧
      |fderiv ℝ (D i) x v| ≤ w i x * A + ε * |fderiv ℝ (w i) x v| := by
    rcases near i with off | ⟨e,b⟩
    · have off' : D i =ᶠ[𝓝 x] 0 := by
        filter_upwards [off] with y hy using (show w i y * (g i y - c) = 0 by
          rw [hy,Pi.zero_apply,zero_mul])
      simp [off'.eq_of_nhds,off'.fderiv_eq,off.eq_of_nhds, mul_nonneg he (abs_nonneg _)]
    · unfold D
      rw [fderiv_fun_mul (hw i) ((hg i).sub_const c), fderiv_sub_const,
        abs_mul,abs_of_nonneg (pos i)]
      change _ ∧ |w i x * fderiv ℝ (g i) x v + (g i x - c) * fderiv ℝ (w i) x v| ≤ _
      refine ⟨mul_le_mul_of_nonneg_left e (pos i),(abs_add_le _ _).trans ?_⟩
      rw [abs_mul,abs_mul,abs_of_nonneg (pos i)]
      exact add_le_add (mul_le_mul_of_nonneg_left b (pos i))
        (mul_le_mul_of_nonneg_right e (abs_nonneg _))
  constructor
  · rw [eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i _ => (item i).1)).trans_eq ?_)
    rw [← Finset.sum_mul,one,one_mul]
  · have diff (i : ι) : DifferentiableAt ℝ (D i) x := (hw i).mul ((hg i).sub_const c)
    rw [← fderiv_sub_const c, funext eq, fderiv_fun_sum (fun i _ => diff i), _root_.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i _ => (item i).2)).trans_eq ?_)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,one,one_mul,Finset.mul_sum]

end Kahler
