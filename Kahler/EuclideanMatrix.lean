module

public import Kahler.EuclideanSchauder
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! # Matrix coordinates for the real principal part

The Hessian acts on an ordered pair of vectors. The coefficient functional
can have a skew part, which drops out on symmetric second derivatives.
Testing on rank one yields the same ellipticity constant in Euclidean units.
-/
@[expose] public section
noncomputable section
namespace Kahler.Schauder

variable {d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin d)

abbrev axis (i : Fin d) : W := EuclideanSpace.single i (1 : ℝ)

/-- The elementary bilinear form `(x,y) ↦ x i * y j`. -/
def coordTensor (i j : Fin d) : Hess W :=
  (EuclideanSpace.proj i : W →L[ℝ] ℝ).smulRight (EuclideanSpace.proj j : W →L[ℝ] ℝ)

theorem coordTensor_apply (i j : Fin d) (x y : W) : coordTensor i j x y = x i * y j := rfl

theorem norm_coordTensor_le (i j : Fin d) : ‖coordTensor i j‖ ≤ 1 := by
  have proj (k : Fin d) : ‖(EuclideanSpace.proj k : W →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact PiLp.norm_apply_le x k
  rw [coordTensor, ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_mul (proj i) (proj j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The full basis expansion, without symmetry. -/
theorem hess_eq_sum (H : Hess W) :
    H = ∑ i, ∑ j, H (axis i) (axis j) • coordTensor i j := by
  have split (x : W) : x = ∑ i, x i • axis i := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, axis]
      using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  ext x y
  nth_rw 1 [split x, split y]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    coordTensor_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Each entry has weight one, including when the entry bounds differ. -/
theorem hess_norm_le_sum (H : Hess W) :
    ‖H‖ ≤ ∑ i, ∑ j, ‖H (axis i) (axis j)‖ := by
  nth_rw 1 [hess_eq_sum H]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_coordTensor_le i j)

/-- A uniform entry bound controls the full bilinear norm. This also
works in dimension zero, when the family of entry bounds is empty. -/
theorem hess_norm_le_of_entries {H : Hess W} {D : ℝ}
    (h : ∀ i j, ‖H (axis i) (axis j)‖ ≤ D) : ‖H‖ ≤ (d : ℝ)^2 * D := by
  apply (hess_norm_le_sum H).trans
  simpa [sq, mul_assoc] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j)

/-- Symmetric coefficients extracted from a general linear functional. -/
def matrixCoeff (A : Hess W →L[ℝ] ℝ) (i j : Fin d) : ℝ :=
  (A (coordTensor i j) + A (coordTensor j i)) / 2

theorem matrixCoeff_symm (A : Hess W →L[ℝ] ℝ) (i j : Fin d) :
    matrixCoeff A i j = matrixCoeff A j i := by
  rw [matrixCoeff, matrixCoeff, add_comm]

theorem abs_matrixCoeff_le (A : Hess W →L[ℝ] ℝ) (i j : Fin d) :
    |matrixCoeff A i j| ≤ ‖A‖ := by
  have h (k l : Fin d) : |A (coordTensor k l)| ≤ ‖A‖ := by
    rw [← Real.norm_eq_abs]
    exact (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_coordTensor_le k l))
  rw [matrixCoeff, abs_div, abs_of_pos (zero_lt_two : (0:ℝ) < 2), div_le_iff₀ zero_lt_two]
  exact (abs_add_le _ _).trans ((add_le_add (h i j) (h j i)).trans_eq (mul_two _).symm)

theorem abs_matrixCoeff_sub_le (A B : Hess W →L[ℝ] ℝ) (i j : Fin d) :
    |matrixCoeff A i j - matrixCoeff B i j| ≤ ‖A - B‖ := by
  have diff : matrixCoeff A i j - matrixCoeff B i j = matrixCoeff (A - B) i j := by
    simp only [matrixCoeff, _root_.sub_apply]
    ring
  rw [diff]
  exact abs_matrixCoeff_le _ i j

theorem apply_eq_matrixCoeff (A : Hess W →L[ℝ] ℝ) (H : Hess W) (hs : ∀ x y, H x y = H y x) :
    A H = ∑ i, ∑ j, matrixCoeff A i j * H (axis i) (axis j) := by
  have fwd : A H = ∑ i, ∑ j, A (coordTensor i j) * H (axis i) (axis j) := by
    nth_rw 1 [hess_eq_sum H]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have rev : A H = ∑ i, ∑ j, A (coordTensor j i) * H (axis i) (axis j) := by
    rw [fwd, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (hs _ _)
  simp only [matrixCoeff, div_mul_eq_mul_div, add_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, ← fwd, ← rev]
  ring

theorem matrixCoeff_elliptic {A : Hess W →L[ℝ] ℝ} {c : ℝ}
    (h : ∀ ξ : W →L[ℝ] ℝ, c * ‖ξ‖^2 ≤ A (ξ.smulRight ξ)) (z : W) :
    c * ‖z‖^2 ≤ ∑ i, ∑ j, matrixCoeff A i j * z i * z j := by
  let ξ := innerSL ℝ z
  have ev (i : Fin d) : ξ (axis i) = z i := by
    simpa only [EuclideanSpace.basisFun_apply, axis, ξ, innerSL_apply_apply]
      using EuclideanSpace.inner_basisFun_real (Fin d) z i
  have symm (x y : W) : ξ.smulRight ξ x y = ξ.smulRight ξ y x := mul_comm (ξ x) (ξ y)
  have est := h ξ
  rw [show ‖ξ‖ = ‖z‖ from innerSL_apply_norm ℝ z, apply_eq_matrixCoeff A _ symm] at est
  simpa only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, ev, mul_assoc]
    using est

end Kahler.Schauder
