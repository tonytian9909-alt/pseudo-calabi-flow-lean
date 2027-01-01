module

public import Kahler.GramVariation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Positivity of the Gram volume density in any real basis -/
@[expose] public section
namespace Kahler

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

theorem gramDensity_pos (b : Module.Basis ι ℝ E)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (symm : ∀ v w, B x v w = B x w v) (pos : ∀ v, v ≠ 0 → 0 < B x v v) :
    0 < gramDensity b B x := by
  have h := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b
    (B x).toBilinForm ⟨symm⟩).mp pos
  have eq : (B x).toBilinForm.toMatrix b = Matrix.of fun i j => B x (b i) (b j) := by
    ext i j
    simp
  rw [eq] at h
  exact Real.sqrt_pos.mpr h.det_pos

end Kahler
