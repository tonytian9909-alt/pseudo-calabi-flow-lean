module

public import Kahler.LinearizedTrace
public import Mathlib.Analysis.Matrix.Order
import Kahler.FrameContinuity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Continuous normalization of Hermitian matrices

The positive inverse square root gives a continuous frame even at a
repeated eigenvalue. In this frame the pointwise norm of a Hermitian
tensor is the ordinary Euclidean norm of its matrix entries.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G D : Matrix ι ι ℂ}

def normalizer (G : Matrix ι ι ℂ) : Matrix ι ι ℂ := CFC.sqrt G⁻¹

open scoped Matrix.Norms.L2Operator in
theorem continuousOn_normalizer :
    ContinuousOn (normalizer (ι := ι)) {G | G.PosDef} := by
  refine CFC.continuousOn_sqrt.comp (f := Inv.inv) ?_ (fun G hg => ?_)
  · intro G hg
    exact (continuousAt_matrix_inv G (NormedRing.inverse_continuousAt
      (isUnit_iff_ne_zero.mpr (show G.PosDef from hg).det_pos.ne').unit)).continuousWithinAt
  · exact (show G.PosDef from hg).inv.posSemidef.nonneg

theorem normalizer_sq (hg : G.PosDef) :
    normalizer G * normalizer G = G⁻¹ :=
  CFC.sqrt_mul_sqrt_self _ hg.inv.posSemidef.nonneg

theorem normalizer_posDef (hg : G.PosDef) : (normalizer G).PosDef := by
  have h : (normalizer G).PosSemidef := (CFC.sqrt_nonneg G⁻¹).posSemidef
  rw [h.posDef_iff_isUnit, ← isUnit_mul_self_iff, normalizer_sq hg]
  exact hg.inv.isUnit

theorem normalizer_metric (hg : G.PosDef) :
    normalizer G * G * (normalizer G)ᴴ = 1 := by
  have h := normalizer_posDef hg
  apply h.isUnit.mul_left_cancel
  rw [h.isHermitian.eq, ← mul_assoc, ← mul_assoc, normalizer_sq hg,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg.isUnit), one_mul, mul_one]

theorem normalizer_pair (hg : G.PosDef) (hd : D.IsHermitian) :
    ∑ i, ∑ j, ‖(normalizer G * D * (normalizer G)ᴴ) i j‖ ^ 2 =
      relativePair G D D := by
  have unit := (isUnit_iff_isUnit_det _).mp (normalizer_posDef hg).isUnit
  have h := relative_square_change unit (normalizer_metric hg).symm (H := D) rfl
  rw [inv_one, one_mul, mul_one, hd.eq] at h
  rw [← trace_adjoint_re, h]
  rfl

end Kahler.MatrixCalculus
