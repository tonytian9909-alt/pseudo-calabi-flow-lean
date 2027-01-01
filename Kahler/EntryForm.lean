module

public import Kahler.CompactForms
import Kahler.PatchComparison

/-! # From entry bounds to bounds on Hermitian forms

An entrywise estimate controls the form on every vector. Repeating a
single covector as the rows of a matrix reduces the quadratic estimate
to the diagonal estimate for congruences.
-/
@[expose] public section
namespace Kahler.MatrixCalculus
open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {D : ℝ}

theorem entry_form_bounds (hh : H.IsHermitian) (hd : ∀ i j, ‖H i j‖ ≤ D) :
    (H + (((Fintype.card ι : ℝ) * D : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef ∧
    ((((Fintype.card ι : ℝ) * D : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := by
  apply form_bounds_of_quadratic isHermitian_one hh
  intro v
  rw [one_mulVec]
  rcases isEmpty_or_nonempty ι with h | h
  · simp [dotProduct]
  obtain ⟨i⟩ := h
  let B : Matrix ι ι ℂ := Matrix.of fun _ j => star (v j)
  have e : (B * H * Bᴴ) i i = star v ⬝ᵥ H *ᵥ v := by
    rw [Matrix.mul_assoc]
    simp only [B, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, star_star,
      dotProduct, Pi.star_apply, mulVec]
  have q : (star v ⬝ᵥ v).re = ∑ j, ‖B i j‖^2 := by
    simp only [B, Matrix.of_apply, Complex.norm_conj, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← e, q, mul_right_comm]
  exact CompactPatch.diagonal_re hd i

theorem entry_form_upper (hh : H.IsHermitian) (hd : ∀ i j, ‖H i j‖ ≤ D) :
    ((((Fintype.card ι : ℝ) * D : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef :=
  (entry_form_bounds hh hd).2

end Kahler.MatrixCalculus
