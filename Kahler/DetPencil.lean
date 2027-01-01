module

public import Kahler.DetDerivative
public import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! # Real variations of complex determinants

Restriction to a real line preserves the degree bound on the real
part, even if none of the matrix entries are real. Only the derivative
formula below needs positivity of the determinant at the base point.
-/
@[expose] public section
noncomputable section
namespace Kahler.MatrixCalculus
open Polynomial
open scoped Matrix.Norms.Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem re_eval_real (p : ℂ[X]) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree ∧ ∀ t : ℝ, (p.eval (t : ℂ)).re = q.eval t := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i).re * X ^ i, ?_, fun t => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · rw [eval_eq_sum_range, Complex.re_sum, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem det_pencil_poly (B A : Matrix ι ι ℂ) :
    ∃ q : ℝ[X], q.natDegree ≤ Fintype.card ι ∧
      ∀ t : ℝ, (B + t • A).det.re = q.eval t := by
  obtain ⟨q, h, e⟩ := re_eval_real ((X : ℂ[X]) • A.map C + B.map C).det
  refine ⟨q, h.trans (natDegree_det_X_add_C_le A B), fun t => ?_⟩
  rw [← e, ← coe_evalRingHom, RingHom.map_det]
  congr 2
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul, add_comm]
  exact mul_comm _ _

theorem det_pencil_deriv (B A : Matrix ι ι ℂ) (h : 0 < B.det) :
    HasDerivAt (fun t : ℝ => (B + t • A).det.re)
      (B.det.re * (B⁻¹ * A).trace.re) 0 := by
  have da : HasDerivAt (fun t : ℝ => B + t • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const A).const_add B
  have d := det_hasDerivAt da (by simpa using isUnit_iff_ne_zero.mpr h.ne')
  rw [zero_smul, add_zero] at d
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re,
    (Complex.pos_iff.mp h).2.symm, zero_mul, sub_zero] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) d

end Kahler.MatrixCalculus
