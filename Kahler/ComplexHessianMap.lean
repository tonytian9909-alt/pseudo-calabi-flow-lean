module

public import Kahler.UpperClassical

/-! # The complex Hessian as a linear image of a real second derivative -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexHessian
open ComplexCoordinates
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => ι → ℂ
local notation "Hess" => (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ

/-- Apply ∂̄ in the second slot and ∂ in the first, with a factor of 1/2
for each complex derivative. The input need not be symmetric. -/
def fromRealSecond : Hess →L[ℝ] Matrix ι ι ℂ :=
  let entry (u v : E) : Hess →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u))
  let bar (u : E) (j : ι) : Hess →L[ℝ] ℂ :=
    (2 : ℂ)⁻¹ • (entry u (X j) + Complex.I • entry u (Y j))
  let coeff (i j : ι) : Hess →L[ℝ] ℂ :=
    (2 : ℂ)⁻¹ • (bar (X i) j + (-Complex.I) • bar (Y i) j)
  let mat : (ι → ι → ℂ) ≃L[ℝ] Matrix ι ι ℂ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  mat.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (coeff i))

theorem fromRealSecond_apply (D : Hess) (i j : ι) :
    fromRealSecond D i j =
      (((D (X i) (X j) : ℂ) + Complex.I * D (X i) (Y j)) / 2 -
        Complex.I * (((D (Y i) (X j) : ℂ) + Complex.I * D (Y i) (Y j)) / 2)) / 2 := by
  simp only [div_eq_inv_mul, sub_eq_add_neg, ← neg_mul]
  rfl

theorem gram_eq_fromRealSecond {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) :
    gram X Y (PotentialChart.complexify f) x = fromRealSecond (fderiv ℝ (fderiv ℝ f) x) := by
  ext i j : 1
  rw [gram, Matrix.of_apply, metric, dz, fderiv_dbar_real h, fderiv_dbar_real h,
    fromRealSecond_apply]

private theorem pair_bound {a b : ℂ} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖(a + b) / 2‖ ≤ C := by
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_two]
  exact (norm_add_le a b).trans (add_le_add ha hb)

theorem fromRealSecond_entry (D : Hess) (i j : ι) :
    ‖fromRealSecond D i j‖ ≤ ‖D‖ := by
  have unit (k : ι) : ‖X k‖ = 1 ∧ ‖Y k‖ = 1 := by
    simp only [X,Y,Pi.norm_single,norm_one,Complex.norm_I,and_self]
  have coord (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖(D u v : ℂ)‖ ≤ ‖D‖ := by
    rw [Complex.norm_real]
    exact ((D u).le_opNorm v).trans (by simpa only [hu,hv,mul_one] using D.le_opNorm u)
  have half (u : E) (hu : ‖u‖ = 1) :
      ‖((D u (X j) : ℂ) + Complex.I * D u (Y j)) / 2‖ ≤ ‖D‖ := by
    apply pair_bound (coord _ _ hu (unit j).1)
    rw [norm_mul,Complex.norm_I,one_mul]
    exact coord _ _ hu (unit j).2
  rw [fromRealSecond_apply,sub_eq_add_neg]
  apply pair_bound (half _ (unit i).1)
  rw [norm_neg,norm_mul,Complex.norm_I,one_mul]
  exact half _ (unit i).2

/-- The factor comes only from the row sums in the matrix operator norm. -/
theorem fromRealSecond_bound (D : Hess) :
    ‖fromRealSecond D‖ ≤ (Fintype.card ι : ℝ) * ‖D‖ := by
  apply (Matrix.linfty_opNorm_le_card_nsmul_norm _).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff (norm_nonneg D)).mpr
    (fromRealSecond_entry D)) (Nat.cast_nonneg _)

end Kahler.ComplexHessian
