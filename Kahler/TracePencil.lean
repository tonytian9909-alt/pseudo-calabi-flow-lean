module

public import Kahler.DetPencil

/-! # A determinant weighted by an inverse trace

Cramer's rule replaces one column of the pencil by a fixed column of
the test matrix. The linear coefficient matrix then has a zero column,
so the determinant loses its highest possible degree.
-/
@[expose] public section
namespace Kahler.MatrixCalculus
open Polynomial
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A singular slope eliminates the top coefficient, including for a
pencil whose constant term is itself singular. -/
theorem det_pencil_poly_of_det_eq_zero (B A : Matrix ι ι ℂ) (ha : A.det = 0) :
    ∃ q : ℝ[X], q.natDegree ≤ Fintype.card ι - 1 ∧
      ∀ t : ℝ, (B + t • A).det.re = q.eval t := by
  obtain ⟨q, h, e⟩ := re_eval_real ((X : ℂ[X]) • A.map C + B.map C).det
  refine ⟨q, h.trans ?_, fun t => ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have le : Fintype.card ι ≤ k := by omega
    rcases le.eq_or_lt with rfl | lt
    · rw [coeff_det_X_add_C_card, ha]
    · exact coeff_eq_zero_of_natDegree_lt ((natDegree_det_X_add_C_le A B).trans_lt lt)
  · rw [← e, ← coe_evalRingHom, RingHom.map_det]
    congr 2
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul, add_comm]
    exact mul_comm _ _

/-- The same polynomial works at every parameter with positive real
determinant. No simultaneous diagonalization of the matrices is required. -/
theorem det_trace_pencil_poly (B A R : Matrix ι ι ℂ) :
    ∃ q : ℝ[X], q.natDegree ≤ Fintype.card ι - 1 ∧ ∀ t : ℝ,
      0 < (B + t • A).det →
      (B + t • A).det.re * ((B + t • A)⁻¹ * R).trace.re = q.eval t := by
  choose q degree value using fun i : ι =>
    det_pencil_poly_of_det_eq_zero (B.updateCol i (R.col i)) (A.updateCol i 0)
      (Matrix.det_eq_zero_of_column_eq_zero i (fun j => by simp))
  refine ⟨∑ i, q i, natDegree_sum_le_of_forall_le _ _ (fun i _ => degree i), ?_⟩
  intro t ht
  rw [Matrix.trace, Complex.re_sum, Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have col : (B + t • A).updateCol i (R.col i) =
      B.updateCol i (R.col i) + t • A.updateCol i 0 := by
    ext j k
    by_cases h : k = i <;> simp [h]
  have cr := congrFun ((B + t • A).det_smul_inv_mulVec_eq_cramer (R.col i)
    (isUnit_iff_ne_zero.mpr ht.ne')) i
  rw [Pi.smul_apply, smul_eq_mul, ← Matrix.col_mul_eq_mulVec_col, Matrix.col_apply,
    Matrix.cramer_apply, col] at cr
  rw [← value i t, ← cr, Complex.mul_re, (Complex.pos_iff.mp ht).2.symm,
    zero_mul, sub_zero, Matrix.diag_apply]

end Kahler.MatrixCalculus
