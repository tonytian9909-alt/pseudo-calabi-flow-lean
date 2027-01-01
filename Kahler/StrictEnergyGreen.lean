module

public import Kahler.LocalMixedGreen
import Kahler.GradientCofactor
import Kahler.LocalMAConstant
import Kahler.SpeedDual
import Mathlib.Tactic.Ring

/-! # The Green identities for the two energy variations

Taking the test w²/2 against the constant function produces the sign
of the second variation without a boundary regularity assumption.
-/
@[expose] public section
noncomputable section
namespace Kahler.LocalMixed
open ComplexCoordinates ComplexHessian MeasureTheory MatrixCalculus Set
open PotentialChart (complexify)
open scoped ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => (ι → ℂ)
variable {D : Set (ι → ℂ)} {P w : (ι → ℂ) → ℝ}

/-- First variation of the Hessian determinant in the direction w. -/
def densityVariation (P w : E → ℝ) (x : E) : ℝ :=
  (form P x).det.re * ((form P x)⁻¹ * form w x).trace.re

variable (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (op : IsOpen D) (hp : ContDiffOn ℝ 3 P D) (pos : ∀ x ∈ D, (form P x).PosDef)
  (hw : ContDiffOn ℝ 2 w D) (cp : HasCompactSupport w) (sub : tsupport w ⊆ D)

include op hp pos hw cp sub

theorem integrable_variation : IntegrableOn (fun x => P x * densityVariation P w x) D ν := by
  simpa only [densityVariation,form,mul_assoc] using
    (local_pencil_integrable ν op hp pos (hp.of_le (by norm_num)) hw cp sub).2

theorem integral_variation :
    (∫ x in D, P x * densityVariation P w x ∂ν) =
      Fintype.card ι * ∫ x in D, w x * (form P x).det.re ∂ν := by
  simp only [densityVariation,form,← mul_assoc]
  rw [← local_pencil_green ν op hp pos (hp.of_le (by norm_num)) hw cp sub,
    ← integral_const_mul]
  apply setIntegral_congr_fun op.measurableSet
  intro x hx
  change w x * (form P x).det.re * ((form P x)⁻¹ * form P x).trace.re =
    _ * (w x * (form P x).det.re)
  rw [Matrix.nonsing_inv_mul _ (pos x hx).det_pos.ne'.isUnit, Matrix.trace_one,
    Complex.natCast_re,mul_comm]

theorem integral_variation_nonpos :
    (∫ x in D, w x * densityVariation P w x ∂ν) ≤ 0 := by
  let q (x : E) := w x ^ 2 / 2
  have hq : ContDiffOn ℝ 2 q D := (hw.pow 2).div_const _
  have z : (fun t : ℝ => t^2 / 2) 0 = 0 := by norm_num
  have cq : HasCompactSupport q := cp.comp_left (g := fun t : ℝ => t^2 / 2) z
  have sq : tsupport q ⊆ D := (tsupport_comp_subset (g := fun t : ℝ => t^2 / 2) z w).trans sub
  have c : ContDiffOn ℝ 2 (fun _ : E => (1 : ℝ)) D := contDiffOn_const
  have zero := (local_pencil_green ν op hp pos c hq cq sq).symm
  simp only [show gram X Y (complexify fun _ : E => (1 : ℝ)) =
    (fun _ => 0) from funext (form_const 1),Matrix.trace_zero,Complex.zero_re,
    mul_zero,integral_zero] at zero
  refine le_trans ?_ zero.le
  have iw := (local_pencil_integrable ν op hp pos hw hw cp sub).1
  have iq := (local_pencil_integrable ν op hp pos c hq cq sq).2
  simp only [densityVariation,form,← mul_assoc]
  apply setIntegral_mono_on iw iq op.measurableSet
  intro x hx
  have dw : ContDiffAt ℝ 2 (complexify w) x :=
    contDiff_ofReal (hw.contDiffAt (op.mem_nhds hx))
  have eq : complexify q = fun y => complexify w y ^ 2 / 2 := by
    funext y
    simp [complexify,q]
  rw [eq,gram_halfSquare X Y dw,gradientProduct_eq_tensor X Y
    (dw.differentiableAt (by norm_num)) (Filter.Eventually.of_forall fun _ => Complex.conj_ofReal _),
    Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    Complex.add_re,show complexify w x = (w x : ℂ) from rfl,Complex.re_ofReal_mul,
    one_mul,mul_add]
  rw [mul_comm (w x), mul_assoc]
  refine le_add_of_nonneg_left (mul_nonneg (Complex.pos_iff.mp (pos x hx).det_pos).1.le ?_)
  rw [Matrix.trace_mul_comm]
  exact tensor_trace_nonneg (pos x hx) _

end Kahler.LocalMixed
