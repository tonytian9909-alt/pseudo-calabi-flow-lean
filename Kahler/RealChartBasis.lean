module

public import Kahler.RealGram
import Mathlib.Tactic.FinCases

/-! # Coordinate bounds for the real basis of a complex chart

The coordinate norm on `ι → ℂ` is the maximum of the complex moduli.
Both inserting one real axis and reading one real component have norm one.
-/
@[expose] public section
namespace Kahler.MatrixCalculus
open ComplexCoordinates

variable {ι : Type*} [Fintype ι]

theorem realCoordinateBasis_real [DecidableEq ι] (i : ι) :
    realCoordinateBasis (i, 0) = X i := by
  rw [realCoordinateBasis, Module.Basis.reindex_apply, Pi.basis_apply]
  simp [X]

theorem realCoordinateBasis_imag [DecidableEq ι] (i : ι) :
    realCoordinateBasis (i, 1) = Y i := by
  rw [realCoordinateBasis, Module.Basis.reindex_apply, Pi.basis_apply]
  simp [Y]

theorem realCoordinateBasis_norm (j : ι × Fin 2) : ‖realCoordinateBasis j‖ = 1 := by
  classical
  obtain ⟨i, k⟩ := j
  fin_cases k <;> simp [realCoordinateBasis_real, realCoordinateBasis_imag, X, Y, Pi.norm_single]

theorem realCoordinateBasis_norm_le (j : ι × Fin 2) : ‖realCoordinateBasis j‖ ≤ 1 :=
  (realCoordinateBasis_norm j).le

theorem realCoordinateBasis_components (v : ι → ℂ) (i : ι) (k : Fin 2) :
    realCoordinateBasis.repr v (i, k) = ![(v i).re, (v i).im] k := by
  rw [realCoordinateBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Pi.basis_repr]
  rfl

theorem realCoordinateBasis_repr_le (v : ι → ℂ) (j : ι × Fin 2) :
    |realCoordinateBasis.repr v j| ≤ ‖v‖ := by
  obtain ⟨i, k⟩ := j
  rw [realCoordinateBasis_components]
  apply le_trans _ (norm_le_pi_norm v i)
  fin_cases k
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

theorem realCoordinateBasis_coord_le (j : ι × Fin 2) (v : ι → ℂ) :
    |realCoordinateBasis.coord j v| ≤ ‖v‖ :=
  realCoordinateBasis_repr_le v j

end Kahler.MatrixCalculus
