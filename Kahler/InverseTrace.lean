module

public import Kahler.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted inverse trace in a background normal frame

w is the diagonal of the inverse moving metric. All derivatives are taken
in a fixed frame. The Ricci contraction uses the background metric.
-/
@[expose] public section
noncomputable section
namespace Kahler.InverseTrace
open Wedge
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : ι → ℝ} {R : ι → ι → ℝ} {B : ℝ}

/-- With Ric = −ddᶜ log det g and background normal coordinates,
R i j = −∂ⱼ∂̄ⱼ gᵢᵢ. Differentiating the background factor contributes
−wᵢwⱼ R i j, and the background Ricci contraction contributes wᵢ² R i j. -/
def curvature (w : ι → ℝ) (R : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, R i j * (w i ^ 2 - w i * w j)

/-- At the background metric the two curvature terms cancel pointwise. -/
@[simp] theorem curvature_one (R : ι → ι → ℝ) : curvature (fun _ => 1) R = 0 := by
  simp [curvature]

/-- Bisectional symmetry makes a one-sided curvature bound sufficient. -/
theorem curvature_eq (w : ι → ℝ) (hs : ∀ i j, R i j = R j i) :
    curvature w R = (∑ i, ∑ j, R i j * (w i - w j)^2) / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  unfold curvature
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

theorem curvature_lower_exact (w : ι → ℝ) (hs : ∀ i j, R i j = R j i)
    (hr : ∀ i j, -B ≤ R i j) :
    -B * ((Fintype.card ι : ℝ) * (∑ i, w i ^ 2) - trace w ^ 2) ≤ curvature w R := by
  calc
    _ = curvature w (fun _ _ => -B) := by
      simp only [curvature, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, trace, sq, ← Finset.sum_mul]
      simp_rw [mul_left_comm _ (Fintype.card ι : ℝ), ← Finset.mul_sum]
    _ ≤ _ := by
      rw [curvature_eq w (R := fun _ _ => -B) (fun _ _ => rfl), curvature_eq w hs]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr i j) (sq_nonneg _))
        (by norm_num)

theorem curvature_lower (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ B)
    (hs : ∀ i j, R i j = R j i) (hr : ∀ i j, -B ≤ R i j) :
    -(((Fintype.card ι : ℝ)-1)*B)*trace w ^ 2 ≤ curvature w R := by
  have h := remainder_nonneg hw
  rw [remainder_eq] at h
  exact le_trans (by
    linarith only [mul_nonneg (mul_nonneg hb (Nat.cast_nonneg (Fintype.card ι) (α := ℝ))) h])
    (curvature_lower_exact w hs hr)

/-- y k i j represents the k derivative of the ij entry of the metric. -/
def third (w : ι → ℝ) (y : ι → ι → ι → E) : ℝ :=
  ∑ k, w k * ∑ i, ∑ j, w i * w j ^ 2 * ‖y k i j‖^2

def gradient (w : ι → ℝ) (y : ι → ι → ι → E) (k : ι) : E :=
  -∑ i, (w i ^ 2) • y k i i

/-- Complete the diagonal squares before summing. -/
theorem square_lower (hw : ∀ i, 0 ≤ w i) (h : ι → E) (y : ι → ι → ι → E) :
    0 ≤ metric w h h * trace w + 2 * metric w h (gradient w y) + third w y := by
  unfold metric third
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [mul_assoc, mul_left_comm (2 : ℝ), ← mul_add, ← mul_add]
  refine mul_nonneg (hw k) ?_
  unfold trace gradient
  rw [inner_neg_right, inner_sum, mul_neg, Finset.mul_sum, Finset.mul_sum, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  have hd := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => w i * w j ^ 2 * ‖y k i j‖^2)
    (fun j _ => mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _))
    (Finset.mem_univ i)
  have hs := mul_nonneg (hw i) (sq_nonneg ‖h k - w i • y k i i‖)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)] at hs
  rw [real_inner_self_eq_norm_sq, real_inner_smul_right]
  linarith only [hd, hs]

/-- Given the local second derivative identity and product rule,
bound the weighted Laplacian. f is the diagonal complex Hessian of F.
We allow (n+1)B here, weakening the preceding (n−1)B estimate. -/
theorem lower (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ B) (hs : ∀ i j, R i j = R j i)
    (hr : ∀ i j, -B ≤ R i j)
    (f : ι → ℝ) (h : ι → E) (y : ι → ι → ι → E) {L Δh ΔT : ℝ}
    (identity : ΔT = curvature w R + third w y - ∑ i, w i ^ 2 * f i)
    (product : L = (Δh + metric w h h)*trace w + ΔT + 2*metric w h (gradient w y)) :
    Δh*trace w - ((Fintype.card ι : ℝ)+1)*B*trace w^2 + contract w f -
      (∑ i, w i * f i)*trace w ≤ L := by
  rw [contract_eq]
  linarith only [product, identity, curvature_lower hw hb hs hr,
    mul_nonneg hb (sq_nonneg (trace w)), square_lower hw h y]

end Kahler.InverseTrace
