module

public import Kahler.InverseTrace
import Mathlib.Tactic.Ring

/-! # Cancellation in the Laplacian of the inverse trace

Fix a background normal frame diagonalizing the second metric at one
point. The mixed derivatives of the inverse and of the log determinant
are separate inputs. Only Kähler symmetry of the *moving* metric is
needed for this cancellation, independently of any curvature bound.
-/
public section
namespace Kahler.InverseTrace
open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  {w f : ι → ℝ} {R h d : ι → ι → ℝ} {y : ι → ι → ι → E}

/-- Exchange the two indices of the Hermitian derivative in the second
quadratic term. After summation this is the surviving positive square. -/
private theorem swap (w : ι → ℝ) (y : ι → ι → ι → E) (k : ι) :
    (∑ i, ∑ j, w i^2 * w j * ‖y k j i‖^2) =
      ∑ i, ∑ j, w i * w j^2 * ‖y k i j‖^2 := by
  rw [sum_comm]
  simp_rw [mul_comm (_^2 : ℝ) (w _)]

/-- h k i = ∂ₖ∂̄ₖ g'ᵢᵢ and d k i = ∂ₖ∂̄ₖ (g'⁻¹)ᵢᵢ.
In a background normal frame the derivatives of the background factor
add −wᵢ Rᵢₖ. The log density has the opposite background Ricci term.
The input derivatives y k i j are taken in the fixed frame. -/
theorem of_components
    (symm : ∀ k i j, y k i j = y i k j) (mixed : ∀ k i, h k i = h i k)
    (inv : ∀ k i, d k i = -w i^2 * h k i +
      ∑ j, w i^2 * w j * (‖y k i j‖^2 + ‖y k j i‖^2))
    (logdet : ∀ i, f i = ∑ k, (R i k + w k * (h i k - ∑ j, w j * ‖y i k j‖^2))) :
    (∑ k, w k * ∑ i, (d k i - w i * R i k)) =
      curvature w R + third w y - ∑ i, w i^2 * f i := by
  have row (k : ι) :
      (∑ i, (d k i - w i * R i k)) =
        (∑ i, (-w i^2 * (h i k - ∑ j, w j * ‖y i k j‖^2) - w i * R i k)) +
          ∑ i, ∑ j, w i * w j^2 * ‖y k i j‖^2 := by
    rw [← swap, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inv, mixed k i]
    simp only [mul_add, sum_add_distrib, ← mul_assoc, symm k i, mul_sub, neg_mul,
      mul_sum, sum_neg_distrib]
    ring
  simp_rw [row, mul_add, logdet]
  rw [sum_add_distrib, ← sub_add_eq_add_sub, third]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm, curvature, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

end Kahler.InverseTrace
