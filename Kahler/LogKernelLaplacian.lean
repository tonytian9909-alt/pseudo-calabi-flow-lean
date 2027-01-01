module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The regularized logarithmic kernel on the complex plane

The derivatives act in the second spatial variable. The Laplacian
is the real trace on the orthonormal basis 1, i.
-/
@[expose] public section
noncomputable section
namespace Kahler
open InnerProductSpace Laplacian
open scoped RealInnerProductSpace ContDiff

/-- A regularization of the logarithmic distance with pole x. -/
def logKernel (x : ℂ) (δ : ℝ) (y : ℂ) : ℝ :=
  Real.log (‖x - y‖ ^ 2 + δ) / 2

variable {x y : ℂ} {δ : ℝ}

private theorem denom_pos (x y : ℂ) (hδ : 0 < δ) : 0 < ‖x - y‖ ^ 2 + δ :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) hδ

theorem logKernel_smooth (x : ℂ) (hδ : 0 < δ) : ContDiff ℝ ∞ (logKernel x δ) := by
  have sub : ContDiff ℝ ∞ (fun y : ℂ => x - y) := contDiff_const.sub contDiff_id
  exact (((sub.norm_sq ℝ).add contDiff_const).log fun y => (denom_pos x y hδ).ne').div_const 2

theorem logKernel_fderiv (x y : ℂ) (hδ : 0 < δ) :
    fderiv ℝ (logKernel x δ) y = -(‖x - y‖ ^ 2 + δ)⁻¹ • innerSL ℝ (x - y) := by
  have d := (((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x).norm_sq.add_const δ).log
    (denom_pos x y hδ).ne'
  simp only [id_eq] at d
  unfold logKernel
  simp only [div_eq_mul_inv, (d.mul_const (2 : ℝ)⁻¹).fderiv]
  ext v
  simp
  ring

theorem logKernel_fderiv_le (hδ : 0 < δ) (h : 1 ≤ ‖x - y‖) :
    ‖fderiv ℝ (logKernel x δ) y‖ ≤ 1 := by
  rw [logKernel_fderiv x y hδ, norm_smul, norm_neg, norm_inv,
    Real.norm_of_nonneg (denom_pos x y hδ).le, innerSL_apply_norm,
    inv_mul_le_iff₀ (denom_pos x y hδ), mul_one]
  exact (le_self_pow₀ h two_ne_zero).trans (le_add_of_nonneg_right hδ.le)

theorem logKernel_second (x y v w : ℂ) (hδ : 0 < δ) :
    fderiv ℝ (fderiv ℝ (logKernel x δ)) y v w =
      ⟪v,w⟫ / (‖x - y‖ ^ 2 + δ) -
        2 * ⟪x - y,v⟫ * ⟪x - y,w⟫ / (‖x - y‖ ^ 2 + δ) ^ 2 := by
  have sub := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have inv := (hasDerivAt_inv (denom_pos x y hδ).ne').comp_hasFDerivAt y
    (sub.norm_sq.add_const δ)
  have lin := (innerSL ℝ (E := ℂ)).hasFDerivAt.comp y sub
  have eq : fderiv ℝ (logKernel x δ) =
      fun z => -(‖x - z‖ ^ 2 + δ)⁻¹ • innerSL ℝ (x - z) :=
    funext fun z => logKernel_fderiv x z hδ
  rw [eq]
  have d := (inv.fun_neg.fun_smul lin).fderiv
  simp only [Function.comp_def, id_eq] at d
  rw [d]
  change -(‖x - y‖ ^ 2 + δ)⁻¹ * ⟪-v,w⟫ +
    -(-((‖x - y‖ ^ 2 + δ) ^ 2)⁻¹ * (2 • ⟪x - y,-v⟫)) * ⟪x - y,w⟫ = _
  rw [inner_neg_left, inner_neg_right, two_smul]
  ring

theorem logKernel_laplacian (x y : ℂ) (hδ : 0 < δ) :
    Δ (logKernel x δ) y = 2 * δ / (‖x - y‖ ^ 2 + δ) ^ 2 := by
  have norm : ⟪x - y, (1 : ℂ)⟫ ^ 2 + ⟪x - y, Complex.I⟫ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.inner]
    ring
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, logKernel_second _ _ _ _ hδ,
    real_inner_self_eq_norm_sq, norm_one, Complex.norm_I, one_pow]
  have pos := denom_pos x y hδ
  field_simp
  rw [← norm]
  ring

end Kahler
