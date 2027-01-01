module

public import Kahler.ComplexCoordinates
import Mathlib.Tactic.Ring

/-! # Quadratic holomorphic changes tangent to the identity

The first two slots of C index directions and the last one is the
output component. Both slots contribute to the derivative of the
quadratic term. The factor 1/2 cancels exactly for symmetric C.
-/
@[expose] public section
noncomputable section
namespace Kahler.QuadraticChange
open ComplexCoordinates ComplexHessian
open scoped ContDiff

variable {ι : Type*} [Fintype ι] (C : ι → ι → ι → ℂ)

def change (z : ι → ℂ) (j : ι) := z j - (∑ k, ∑ i, C k i j * z k * z i) / 2

@[simp] theorem change_zero : change C 0 = 0 := by
  funext j
  simp [change]

def coord (i : ι) : (ι → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (φ := fun _ => ℂ) i

/-- The bilinear map represented by C, before symmetrizing. -/
def form : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ∑ k, (coord k).smulRight (∑ i, (coord i).smulRight (C k i))

theorem form_apply (u v : ι → ℂ) (j : ι) :
    form C u v j = ∑ k, ∑ i, C k i j * u k * v i := by
  simp only [form, sum_apply, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, coord,
    ContinuousLinearMap.proj_apply, smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem change_eq : change C = fun z => z - (2:ℂ)⁻¹ • (form C z z) := by
  funext z j
  rw [change, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, form_apply, div_eq_inv_mul]

theorem smooth : ContDiff ℂ ∞ (change C) := by
  rw [change_eq]
  exact contDiff_id.sub (((form C).contDiff.clm_apply contDiff_id).const_smul _)

theorem smooth_real : ContDiff ℝ 4 (change C) :=
  ((smooth C).restrict_scalars ℝ).of_le (by simp)

/-- Full complex derivative in arbitrary directions. -/
theorem derivative (z v : ι → ℂ) :
    fderiv ℂ (change C) z v = v - (2:ℂ)⁻¹ • (form C z v + form C v z) := by
  have hi := hasFDerivAt_id (𝕜 := ℂ) z
  have h := hi.sub (((form C).hasFDerivAt.clm_apply hi).const_smul ((2:ℂ)⁻¹))
  rw [change_eq]
  exact DFunLike.congr_fun h.fderiv v

theorem fderiv_zero : fderiv ℂ (change C) 0 = ContinuousLinearMap.id ℂ (ι → ℂ) := by
  ext v j
  simp [derivative]

variable [DecidableEq ι]

theorem form_basis (k i : ι) : form C (X k) (X i) = C k i := by
  funext j
  simp [form_apply, X, Pi.single_apply, mul_ite]

theorem jac_zero : jac (change C) 0 = 1 := by
  ext i j
  rw [jac_apply ((smooth C).differentiable (by simp) 0), fderiv_zero,
    ContinuousLinearMap.id_apply, X, Pi.single_apply, Matrix.one_apply]
  simp [eq_comm]

/-- The linear part of each entry of the row Jacobian. -/
def correction (i j : ι) : (ι → ℂ) →L[ℂ] ℂ :=
  (2:ℂ)⁻¹ • (coord j).comp ((form C).flip (X i) + form C (X i))

theorem jac_eq (i j : ι) :
    (fun z => jac (change C) z i j) = fun z => X i j - correction C i j z := by
  funext z
  rw [jac_apply ((smooth C).differentiable (by simp) z), derivative]
  rfl

private theorem dz_affine (L : (ι → ℂ) →L[ℂ] ℂ) (b : ℂ) (k : ι) (z : ι → ℂ) :
    dz (X k) (Y k) (fun y => b - L y) z = -L (X k) := by
  have h : fderiv ℝ (fun y => L y) z = L.restrictScalars ℝ :=
    (L.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [dz, fderiv_const_sub, h, Y_eq]
  change (-L (X k) - Complex.I * -L (Complex.I • X k)) / 2 = _
  rw [map_smul, smul_eq_mul, mul_neg, ← mul_assoc, Complex.I_mul_I]
  ring

/-- Without symmetry the two derivative slots enter through their average. -/
theorem dz_jac_general (z : ι → ℂ) (k i j : ι) :
    dz (X k) (Y k) (fun y => jac (change C) y i j) z =
      -((C k i j + C i k j) / 2) := by
  rw [jac_eq, dz_affine]
  change -((2:ℂ)⁻¹ * (form C (X k) (X i) j + form C (X i) (X k) j)) = _
  rw [form_basis, form_basis, div_eq_inv_mul]

variable {C}
theorem dz_jac (h : ∀ k i j, C k i j = C i k j) (k i j : ι) :
    dz (X k) (Y k) (fun z => jac (change C) z i j) 0 = -C k i j := by
  rw [dz_jac_general, h i k j]
  ring

end Kahler.QuadraticChange
