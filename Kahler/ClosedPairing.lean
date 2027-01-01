module

public import Kahler.LichnerowiczEnergy
import Mathlib.Tactic.Ring

/-! # Integrating Hessian contractions against a Poisson potential

If the traces of two locally Hessian forms sum to a constant, their
gradient pairings integrate to minus their Hessian contractions against
the test itself. Neither individual trace has to be constant.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {T S : a.Form} {c : ℝ}
include w

theorem integral_contract_gradient (hT : T.LocallyHessian) (v : a.Test4) :
    (∫ x, v.val x * T.contractTest b v x ∂b.probability ν) +
      (∫ x, b.formGradient T v.val x ∂b.probability ν) =
      ∫ x, b.formTrace T x * b.laplacian (Test4.halfSquare v).val x ∂b.probability ν := by
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (b.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv := Test4.twice v
  have cv := a.continuous_test hv
  have ct := b.continuous_formTrace T
  have h := b.integral_lapPair_gradient w ν hT v
  rw [← sub_eq_zero] at h
  erw [← integral_sub (int (cv.mul ((ct.mul (b.continuous_laplacian hv)).sub
    (T.contractTest b v).continuous))) (int ((b.continuous_formGradient T hv).sub
      (ct.mul (b.continuous_gradEnergy hv))))] at h
  erw [← integral_add (int (cv.mul (T.contractTest b v).continuous))
    (int (b.continuous_formGradient T hv)), ← sub_eq_zero, ← neg_eq_zero]
  erw [← integral_sub (int ((cv.mul (T.contractTest b v).continuous).add
    (b.continuous_formGradient T hv))) (int (ct.mul (b.continuous_laplacian
      (Test4.twice (Test4.halfSquare v))))), ← integral_neg]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) h
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, b.laplacian_halfSquare]
  ring

theorem integral_contract_sum (hT : T.LocallyHessian) (hS : S.LocallyHessian)
    (hc : ∀ x, b.formTrace T x + b.formTrace S x = c) (v : a.Test4) :
    (∫ x, v.val x * T.contractTest b v x ∂b.probability ν) +
      (∫ x, v.val x * S.contractTest b v x ∂b.probability ν) =
    -((∫ x, b.formGradient T v.val x ∂b.probability ν) +
      ∫ x, b.formGradient S v.val x ∂b.probability ν) := by
  have int (A : a.Form) : Integrable (fun x => b.formTrace A x *
      b.laplacian (Test4.halfSquare v).val x) (b.probability ν) :=
    ((b.continuous_formTrace A).mul (b.continuous_laplacian (Test4.twice _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [eq_neg_iff_add_eq_zero, add_add_add_comm, b.integral_contract_gradient w ν hT v,
    b.integral_contract_gradient w ν hS v, ← integral_add (int T) (int S)]
  simp_rw [← add_mul, hc]
  rw [integral_const_mul, b.mean_lap w ν (Test4.twice _), mul_zero]

end Kahler.ComplexCover.Potential
