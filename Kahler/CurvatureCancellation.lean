module

public import Kahler.ConnectionCurvature
public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Curvature cancellation in a real coordinate space

The commutator of covariant derivatives minus the Lie bracket term
only depends on the three vector values. The second derivatives of the
third field cancel by symmetry. No symmetry of the connection is needed.
-/
@[expose] public section
noncomputable section
namespace Kahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {U V W : E → E} {x : E}

def modelDerivative (Γ : E → E →L[ℝ] E →L[ℝ] E) (U V : E → E) (x : E) : E :=
  fderiv ℝ V x (U x) + Γ x (U x) (V x)

theorem differentiableAt_modelDerivative (d : DifferentiableAt ℝ Γ x)
    (du : DifferentiableAt ℝ U x) (dv : ContDiffAt ℝ 2 V x) :
    DifferentiableAt ℝ (modelDerivative Γ U V) x := by
  have dd := (dv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (dd.clm_apply du).add ((d.clm_apply du).clm_apply (dv.differentiableAt (by norm_num)))

private theorem derivative_modelDerivative (d : DifferentiableAt ℝ Γ x)
    (dv : DifferentiableAt ℝ V x) (dw : ContDiffAt ℝ 2 W x) (u : E) :
    fderiv ℝ (modelDerivative Γ V W) x u =
      (fderiv ℝ W x (fderiv ℝ V x u) + fderiv ℝ (fderiv ℝ W) x u (V x)) +
      (Γ x (V x) (fderiv ℝ W x u) +
        (Γ x (fderiv ℝ V x u) (W x) + fderiv ℝ Γ x u (V x) (W x))) := by
  have dd := (dw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dw' := dw.differentiableAt (by norm_num)
  unfold modelDerivative
  rw [fderiv_fun_add (dd.clm_apply dv) ((d.clm_apply dv).clm_apply dw'),
    fderiv_clm_apply dd dv, fderiv_clm_apply (d.clm_apply dv) dw', fderiv_clm_apply d dv]
  rfl

theorem modelCurvature_eq (d : DifferentiableAt ℝ Γ x) (du : DifferentiableAt ℝ U x)
    (dv : DifferentiableAt ℝ V x) (dw : ContDiffAt ℝ 2 W x) :
    modelDerivative Γ U (modelDerivative Γ V W) x -
      modelDerivative Γ V (modelDerivative Γ U W) x -
      modelDerivative Γ (VectorField.lieBracket ℝ U V) W x =
      curvatureEnd Γ x (V x) (W x) (U x) := by
  change (fderiv ℝ (modelDerivative Γ V W) x (U x) + Γ x (U x) (modelDerivative Γ V W x)) -
    (fderiv ℝ (modelDerivative Γ U W) x (V x) + Γ x (V x) (modelDerivative Γ U W x)) - _ = _
  rw [derivative_modelDerivative d dv dw, derivative_modelDerivative d du dw,
    dw.isSymmSndFDerivAt (by simp) (U x) (V x)]
  simp [modelDerivative, VectorField.lieBracket, curvatureEnd]
  abel

end Kahler
