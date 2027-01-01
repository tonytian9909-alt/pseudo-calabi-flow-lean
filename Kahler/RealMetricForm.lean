module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Real bilinear form associated to a complex metric

Coordinates act as row vectors. Conjugation therefore goes on the right,
and the convention ω = i∂∂̄P supplies the factor two.
-/

@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Matrix
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

def realMetricForm (G : Matrix ι ι ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ :=
  let B : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v w => 2 * (v ⬝ᵥ G *ᵥ star w).re)
    (fun _ _ _ => by rw [add_dotProduct, Complex.add_re, mul_add])
    (fun _ _ _ => by rw [smul_dotProduct, Complex.smul_re, smul_eq_mul, smul_eq_mul, mul_left_comm])
    (fun _ _ _ => by rw [star_add, mulVec_add, dotProduct_add, Complex.add_re, mul_add])
    (fun _ _ _ => by
      rw [star_smul, star_trivial, mulVec_smul, dotProduct_smul, Complex.smul_re,
        smul_eq_mul, smul_eq_mul, mul_left_comm])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

theorem realMetricForm_apply (G : Matrix ι ι ℂ) (v w : ι → ℂ) :
    realMetricForm G v w = 2 * (v ⬝ᵥ G *ᵥ star w).re := rfl

theorem realMetricForm_symm {G : Matrix ι ι ℂ} (h : G.IsHermitian) (v w : ι → ℂ) :
    realMetricForm G v w = realMetricForm G w v := by
  rw [realMetricForm_apply, realMetricForm_apply, dotProduct_mulVec, dotProduct_star,
    star_vecMul, h.eq, Complex.star_def, Complex.conj_re]

theorem realMetricForm_pos {G : Matrix ι ι ℂ} (h : G.PosDef) (v : ι → ℂ) (hv : v ≠ 0) :
    0 < realMetricForm G v v := by
  have pos := (Complex.pos_iff.mp (h.dotProduct_mulVec_pos (star_ne_zero.mpr hv))).1
  rw [star_star] at pos
  exact mul_pos zero_lt_two pos

/-- Dependence on the matrix coefficients is real linear, including for
families that do not stay in the positive cone. -/
def realMetricFormCLM : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := realMetricForm
    map_add' := by
      intro G H
      ext v w
      change _ = realMetricForm G v w + realMetricForm H v w
      rw [realMetricForm_apply, add_mulVec, dotProduct_add, Complex.add_re, mul_add]
      rfl
    map_smul' := by
      intro t G
      ext v w
      change _ = t * realMetricForm G v w
      rw [realMetricForm_apply, smul_mulVec, dotProduct_smul, Complex.smul_re,
        smul_eq_mul, mul_left_comm]
      rfl }

theorem realMetricFormCLM_apply (G : Matrix ι ι ℂ) : realMetricFormCLM G = realMetricForm G := rfl

end Kahler.MatrixCalculus
