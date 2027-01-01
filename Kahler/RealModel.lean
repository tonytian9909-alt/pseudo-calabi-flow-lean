module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Real dimension of a complex chart model -/
@[expose] public section
namespace Kahler.ComplexCover

theorem real_model_dimension (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (ι → ℂ) = 2 * Fintype.card ι := by
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]

end Kahler.ComplexCover
