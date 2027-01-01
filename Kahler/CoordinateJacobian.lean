module

public import Kahler.ComplexCoordinates

/-! # Composition and affine changes in row coordinates -/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open Matrix ComplexHessian
open scoped Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {f g : (ι → ℂ) → ι → ℂ} {z : ι → ℂ}

theorem expand (v : ι → ℂ) : v = ∑ j, v j • X j := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [X]
  · intro j _ h
    simp [X, Pi.single_eq_of_ne h.symm]

theorem jac_comp (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) :
    jac (g ∘ f) z = jac f z * jac g (f z) := by
  ext i j : 1
  rw [jac_apply (hg.comp z hf), fderiv_comp z hg hf, ContinuousLinearMap.comp_apply,
    Matrix.mul_apply]
  conv_lhs => rw [expand (fderiv ℂ f z (X i))]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    jac_apply hg, jac_apply hf]

omit [Fintype ι] in
theorem jac_id (z : ι → ℂ) : jac id z = 1 := by
  ext i j : 1
  simp [jac, X, Matrix.one_apply, Pi.single_apply, eq_comm]

omit [Fintype ι] in
theorem jac_congr (h : f =ᶠ[𝓝 z] g) : jac f z = jac g z := by
  simp only [jac, h.fderiv_eq (𝕜 := ℝ)]

theorem jac_left_inverse (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z)
    (h : g ∘ f =ᶠ[𝓝 z] id) : jac f z * jac g (f z) = 1 := by
  rw [← jac_comp hg hf, jac_congr h, jac_id]

theorem jac_left_unit (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z)
    (h : g ∘ f =ᶠ[𝓝 z] id) : IsUnit (jac f z).det := by
  have e := congrArg Matrix.det (jac_left_inverse hg hf h)
  rw [det_mul, det_one] at e
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one e)

theorem fderiv_id_of_jac (hf : DifferentiableAt ℂ f z) (h : jac f z = 1) :
    fderiv ℝ f z = ContinuousLinearMap.id ℝ (ι → ℂ) := by
  have e (i : ι) : fderiv ℂ f z (X i) = X i := by
    funext j
    rw [← jac_apply hf, h]
    simp [Matrix.one_apply, X, Pi.single_apply, eq_comm]
  rw [hf.fderiv_restrictScalars ℝ]
  ext v j
  change fderiv ℂ f z v j = v j
  rw [expand v]
  simp only [map_sum, map_smul, e]

def affine (p : ι → ℂ) (A : Matrix ι ι ℂ) (v : ι → ℂ) := p + Aᵀ *ᵥ v

omit [DecidableEq ι] in
theorem affine_zero (p : ι → ℂ) (A : Matrix ι ι ℂ) : affine p A 0 = p := by simp [affine]

omit [DecidableEq ι] in
theorem affine_smooth (p : ι → ℂ) (A : Matrix ι ι ℂ) {n : WithTop ℕ∞} :
    ContDiff ℂ n (affine p A) :=
  contDiff_const.add Aᵀ.mulVecLin.toContinuousLinearMap.contDiff

theorem affine_jac (p : ι → ℂ) (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    jac (affine p A) v = A := by
  have d : HasFDerivAt (affine p A) Aᵀ.mulVecLin.toContinuousLinearMap v :=
    Aᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt.const_add p
  ext i j : 1
  rw [jac_apply d.differentiableAt, d.fderiv]
  change (Aᵀ *ᵥ Pi.single i 1) j = A i j
  rw [Matrix.mulVec_single_one]
  rfl

theorem gram_pullback (hf : ContDiffAt ℂ 2 f z) {b : (ι → ℂ) → ℂ}
    (hb : ContDiffAt ℝ 2 b (f z)) :
    gram X Y (b ∘ f) z = jac f z * gram X Y b (f z) * (jac f z)ᴴ :=
  (hol hf).hessian hb

theorem gram_affine (p : ι → ℂ) (A : Matrix ι ι ℂ) {b : (ι → ℂ) → ℂ}
    (hb : ContDiffAt ℝ 2 b p) :
    gram X Y (b ∘ affine p A) 0 = A * gram X Y b p * Aᴴ := by
  rw [gram_pullback (affine_smooth p A).contDiffAt (by rw [affine_zero]; exact hb),
    affine_jac, affine_zero]

end Kahler.ComplexCoordinates
