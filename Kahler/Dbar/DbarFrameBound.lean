module

public import Kahler.MixedGradient
public import Kahler.CofactorChange
import Kahler.PatchComparison

/-! # Componentwise bounds after leaving a unitary frame

For a vector, only a diagonal entry of the inverse metric enters the
bound. For its antiholomorphic derivative the direction slot costs
the corresponding diagonal entry of the metric. Each estimate uses
the full squared Euclidean norm in the unitary frame.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix MixedGradient
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G A : Matrix ι ι ℂ} (unit : IsUnit A.det) (frame : A * G * Aᴴ = 1)

omit [DecidableEq ι] in
theorem vecMul_component_sq (u : ι → ℂ) (T : Matrix ι ι ℂ) (j : ι) :
    ‖(u ᵥ* T) j‖^2 ≤ mass (Tᵀ j) * mass u := by
  rw [vecMul, dotProduct_comm, dotProduct]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

include unit frame

theorem inverse_diagonal_mass (j : ι) :
    (G⁻¹ j j).re = mass (Aᵀ j) := by
  rw [← inv_congruence unit G, frame, inv_one, mul_one]
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, mass, transpose_apply]

theorem diagonal_mass (i : ι) :
    (G i i).re = mass ((A⁻¹).map conj i) := by
  have e := CompactPatch.reverse_congruence (nonsing_inv_mul A unit) frame.symm
  rw [e, mul_one]
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, mass, Matrix.map_apply,
    Complex.norm_conj]

theorem frame_vector_bound (u : ι → ℂ) (j : ι) :
    ‖(u ᵥ* A) j‖^2 ≤ (G⁻¹ j j).re * mass u := by
  rw [inverse_diagonal_mass unit frame]
  exact vecMul_component_sq _ _ _

theorem frame_dbar_bound (S : Matrix ι ι ℂ) (i j : ι) :
    ‖((A⁻¹).map conj * (S * A)) i j‖^2 ≤
      (G i i).re * (G⁻¹ j j).re * energy S := by
  have e : mass ((S * A)ᵀ j) ≤ (G⁻¹ j j).re * energy S := by
    unfold mass energy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => frame_vector_bound unit frame (S k) j
  rw [diagonal_mass unit frame, mul_assoc]
  refine (vecMul_component_sq ((A⁻¹).map conj i) (S * A) j).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left e (mass_nonneg _)

end Kahler.MatrixCalculus
