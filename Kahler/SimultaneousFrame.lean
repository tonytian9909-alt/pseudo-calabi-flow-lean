module

public import Kahler.DiagonalVariation
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! # Simultaneous normal frame at one point

Normalize the reference form using its invertible Gram factor.
Diagonalize the transformed second form by a unitary change.
All matrices act on holomorphic covectors on the left.
-/

@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Matrix ι ι ℂ}

private theorem positive_diagonal (hg : G.PosDef) :
    ∃ (U : Matrix ι ι ℂ) (a : ι → ℝ), (∀ i, 0 < a i) ∧ U * Uᴴ = 1 ∧ U * G * Uᴴ = weights a := by
  let Q := hg.isHermitian.eigenvectorUnitary
  refine ⟨(Q : Matrix ι ι ℂ)ᴴ, hg.isHermitian.eigenvalues, hg.eigenvalues_pos, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose]
    exact Unitary.coe_star_mul_self Q
  · rw [conjTranspose_conjTranspose]
    have e := hg.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    exact e

omit [DecidableEq ι] in
private theorem congr_comp (A B G : Matrix ι ι ℂ) :
    A * B * G * (A * B)ᴴ = A * (B * G * Bᴴ) * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Normalization of one form already implies invertibility of the frame. -/
theorem unit_of_normalized {A : Matrix ι ι ℂ} (h : A * G * Aᴴ = 1) :
    IsUnit A.det :=
  Matrix.isUnit_det_of_right_inverse ((Matrix.mul_assoc A G Aᴴ).symm.trans h)

/-- Reduction of a positive reference form to the identity. -/
theorem normalizing_frame (hg : G.PosDef) :
    ∃ B : Matrix ι ι ℂ, IsUnit B.det ∧ B * G * Bᴴ = 1 := by
  obtain ⟨B, hu, hG⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hg.isStrictlyPositive
  lift B to (Matrix ι ι ℂ)ˣ using hu
  refine ⟨↑B⁻¹, (Matrix.isUnit_iff_isUnit_det _).mp (B⁻¹).isUnit, ?_⟩
  rw [hG, star_eq_conjTranspose, ← Matrix.mul_assoc, Units.inv_mul, one_mul,
    ← conjTranspose_mul, Units.inv_mul, conjTranspose_one]

/-- Simultaneous normalization of a reference metric and diagonalization of a
second positive Hermitian metric. The change of frame is pointwise. -/
theorem simultaneous_frame (hg : G.PosDef) (hh : H.PosDef) :
    ∃ (A : Matrix ι ι ℂ) (a : ι → ℝ), IsUnit A.det ∧ (∀ i, 0 < a i) ∧
      A * G * Aᴴ = 1 ∧ A * H * Aᴴ = weights a := by
  obtain ⟨B, hB, hg'⟩ := normalizing_frame hg
  have hh' := hh.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit
    (B.isUnit_iff_isUnit_det.mpr hB))
  obtain ⟨U, a, ha, hU, hd⟩ := positive_diagonal hh'
  have hn : U * B * G * (U * B)ᴴ = 1 := by rw [congr_comp, hg', mul_one, hU]
  exact ⟨U * B, a, unit_of_normalized hn, ha, hn, (congr_comp U B H).trans hd⟩

end Kahler.MatrixCalculus
