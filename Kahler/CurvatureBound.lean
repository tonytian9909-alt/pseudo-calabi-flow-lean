module

public import Kahler.ComplexCoordinates
public import Kahler.PatchComparison
import Mathlib.Tactic.Ring

/-! # The mixed second derivatives of metric coefficients in a normalized frame

The inner congruence acts on the two derivative indices of each scalar
coefficient. The outer congruence acts on its two metric indices. Both
are evaluated at one point and use the same bound on the Jacobian rows.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open Matrix MatrixCalculus ComplexHessian CompactPatch
open scoped Matrix.Norms.Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : (ι → ℂ) → ι → ℂ} {z : ι → ℂ} {G : (ι → ℂ) → Matrix ι ι ℂ} {L D : ℝ}

/-- Pull back the mixed Hessian of a single entry of G. The entry
need not be real, as is the case for off-diagonal metric coefficients. -/
theorem mixed_pullback_entry (hf : ContDiffAt ℂ 2 f z) (hg : ContDiffAt ℝ 2 G (f z))
    (k i j : ι) :
    mixedMat X Y k (G ∘ f) z i j =
      (jac f z * gram X Y (fun w => G w i j) (f z) * (jac f z)ᴴ) k k := by
  rw [mixedMat_entry X Y (hg.comp z (hf.restrict_scalars ℝ))]
  exact congrArg (fun A : Matrix ι ι ℂ => A k k)
    ((hol hf).hessian (contDiffAt_entries.mp hg i j))

/-- Contract only the two derivative indices at a time. -/
theorem mixed_entry_bound (hf : ContDiffAt ℂ 2 f z) (hg : ContDiffAt ℝ 2 G (f z))
    (hl : (((L^2 : ℝ) : ℂ) • G (f z) - 1).PosSemidef)
    (h₀ : jac f z * G (f z) * (jac f z)ᴴ = 1)
    (hd : ∀ i j p q, ‖gram X Y (fun w => G w i j) (f z) p q‖ ≤ D) (k i j : ι) :
    ‖mixedMat X Y k (G ∘ f) z i j‖ ≤ (Fintype.card ι : ℝ) * L^2 * D := by
  have hD := (norm_nonneg _).trans (hd i i k k)
  have hw : weights (fun _ : ι => 1) = jac f z * G (f z) * (jac f z)ᴴ := by
    rw [h₀]
    simp [weights]
  have row (j : ι) : (Fintype.card ι : ℝ) * (∑ p, ‖jac f z j p‖^2) ≤
      (Fintype.card ι : ℝ) * L^2 := by
    exact mul_le_mul_of_nonneg_left ((row_sq_of_reference hl hw j).trans_eq (mul_one _))
      (Nat.cast_nonneg _)
  rw [mixed_pullback_entry hf hg]
  exact (diagonal_norm (hd i j) k).trans (mul_le_mul_of_nonneg_right (row k) hD)

end Kahler.ComplexCoordinates
