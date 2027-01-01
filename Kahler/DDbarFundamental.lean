module

public import Kahler.FundamentalForm
public import Kahler.ComplexHessianForm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A real primitive of the complex Hessian

With the convention `dᶜ f = -df ∘ J / 2`, the exterior derivative of
`dᶜ f` is the fundamental two-form of the complex Hessian, with no
positivity requirement on the Hessian.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open MatrixCalculus ComplexHessian
open PotentialChart (complexify)
open scoped ContDiff

variable {ι : Type*} [Fintype ι]
local notation "W" => (ι → ℂ)

/-- The real linear operation on covectors taking `df` to `dᶜ f`. -/
def dcLinear : (W →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] ℝ :=
  let J : W →L[ℝ] W := Complex.I • ContinuousLinearMap.id ℝ W
  (-(2 : ℝ)⁻¹) • (ContinuousLinearMap.compL ℝ W W ℝ).flip J

theorem dcLinear_apply (L : W →L[ℝ] ℝ) (v : W) :
    dcLinear L v = -L (Complex.I • v) / 2 := by
  change (-(2 : ℝ)⁻¹) * L (Complex.I • v) = _
  ring

def dc (f : W → ℝ) (z : W) : W →L[ℝ] ℝ := dcLinear (fderiv ℝ f z)

theorem dc_apply (f : W → ℝ) (z v : W) :
    dc f z v = -fderiv ℝ f z (Complex.I • v) / 2 :=
  dcLinear_apply _ _

variable {f : (ι → ℂ) → ℝ} {z : ι → ℂ} {U : Set (ι → ℂ)}

theorem dc_smooth (hf : ContDiffOn ℝ ∞ f U) (op : IsOpen U) :
    ContDiffOn ℝ ∞ (dc f) U :=
  (dcLinear (ι := ι)).contDiff.comp_contDiffOn (hf.fderiv_of_isOpen op (by simp))

theorem fderiv_dc (hf : ContDiffAt ℝ 2 f z) (v w : W) :
    fderiv ℝ (dc f) z v w = -fderiv ℝ (fderiv ℝ f) z v (Complex.I • w) / 2 := by
  have d := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dd : HasFDerivAt (dc f) (dcLinear.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    dcLinear.hasFDerivAt.comp z d.hasFDerivAt
  rw [dd.fderiv, ContinuousLinearMap.comp_apply, dcLinear_apply]

variable [DecidableEq ι]

/-- The coordinate identity `i∂∂̄f = ddᶜf`, evaluated on two real tangent vectors. -/
theorem fundamental_gram (hf : ContDiffAt ℝ 2 f z) (v w : W) :
    fundamental (gram X Y (complexify f) z) ![v,w] =
      fderiv ℝ (dc f) z v w - fderiv ℝ (dc f) z w v := by
  have herm : (gram X Y (complexify f) z).IsHermitian := by
    ext i j : 1
    exact conj_metric X Y (contDiff_ofReal hf) (fun _ => Complex.conj_ofReal _) j i
  have neg_apply (L : W →L[ℝ] ℝ) (u : W) : (-L) u = -L u := rfl
  rw [fundamental_metric herm, realMetricForm_gram hf, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_neg, neg_apply,
    hf.isSymmSndFDerivAt (by simp) (Complex.I • v) w, fderiv_dc hf, fderiv_dc hf]
  ring

end Kahler.ComplexCoordinates
