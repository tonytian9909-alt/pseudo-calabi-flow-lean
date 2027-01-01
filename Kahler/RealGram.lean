module

public import Kahler.RealMetricForm
public import Kahler.ComplexJacobian
import Mathlib.Tactic.FinCases

/-! # Riemannian volume density in complex coordinates

Use the real basis (eᵢ, I eᵢ) for each complex coordinate. With conjugation
on the right, the complex map acting on the first vector is the transpose
of G. Its real determinant is the squared modulus of the complex determinant.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- The real and imaginary axes in each complex coordinate. -/
def realCoordinateBasis : Module.Basis (ι × Fin 2) ℝ (ι → ℂ) :=
  (Pi.basis (fun _ : ι => Complex.basisOneI)).reindex (Equiv.sigmaEquivProd _ _)

theorem realCoordinateBasis_repr (v : ι → ℂ) (j : ι × Fin 2) :
    realCoordinateBasis.repr v j = (v ⬝ᵥ star (realCoordinateBasis j)).re := by
  classical
  rcases j with ⟨i,r⟩
  rw [realCoordinateBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply,
    Module.Basis.reindex_apply, Pi.basis_repr, Pi.basis_apply, Pi.star_single,
    dotProduct_single]
  fin_cases r <;> simp

/-- Matrix of a real bilinear form, for instance a pulled-back tangent metric. -/
def realGram (B : (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Matrix.of fun i j => B (realCoordinateBasis i) (realCoordinateBasis j)

theorem realGram_apply (B : (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ) (i j : ι × Fin 2) :
    realGram B i j = B (realCoordinateBasis i) (realCoordinateBasis j) := rfl

variable [DecidableEq ι]

theorem realGram_eq (G : Matrix ι ι ℂ) :
    realGram (realMetricForm G) = (2 : ℝ) • (LinearMap.toMatrix realCoordinateBasis realCoordinateBasis
      (Gᵀ.mulVecLin.restrictScalars ℝ))ᵀ := by
  ext i j
  rw [realGram_apply, realMetricForm_apply, dotProduct_mulVec, Matrix.smul_apply, smul_eq_mul,
    transpose_apply, LinearMap.toMatrix_apply, realCoordinateBasis_repr,
    LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, mulVec_transpose]

theorem det_realGram (G : Matrix ι ι ℂ) :
    (realGram (realMetricForm G)).det = (2 ^ Fintype.card ι * ‖G.det‖) ^ 2 := by
  rw [realGram_eq, det_smul, det_transpose, LinearMap.det_toMatrix,
    ComplexCoordinates.det_restrictScalars, Matrix.det_mulVecLin, det_transpose,
    Complex.normSq_eq_norm_sq, Fintype.card_prod, Fintype.card_fin, pow_mul, mul_pow]

theorem sqrt_det_realGram {G : Matrix ι ι ℂ} (h : G.PosDef) :
    Real.sqrt (realGram (realMetricForm G)).det = 2 ^ Fintype.card ι * G.det.re := by
  rw [det_realGram, Real.sqrt_sq (mul_nonneg (pow_nonneg zero_le_two _) (norm_nonneg _))]
  exact congrArg (2 ^ Fintype.card ι * ·)
    (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg h.det_pos.le).symm)

end Kahler.MatrixCalculus
