module

public import Kahler.ClosedPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalar curvature direction in the Dirichlet variation

For Δv + R = constant the sum Ric + ∂∂̄v has constant trace.
Use this sum as a single closed test and apply the half-square
identity separately to ∂∂̄v. All derivatives in this file are spatial.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (v : a.Test4) {c : ℝ}
include w

theorem integral_hessian_gradient :
    (∫ x, v.val x * b.hessianPair v.val v.val x ∂b.probability ν) +
        (∫ x, b.formGradient (Form.testHess v) v.val x ∂b.probability ν) =
      (∫ x, v.val x * (b.laplacian v.val x)^2 ∂b.probability ν) +
        ∫ x, b.laplacian v.val x * b.gradEnergy v.val x ∂b.probability ν := by
  have hv := Test4.twice v
  have ht : (Form.testHess v).LocallyHessian := Form.hess_local v.property
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (b.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cq := b.continuous_laplacian hv
  refine (b.integral_contract_gradient w ν ht v).trans ?_
  erw [← integral_add (int ((a.continuous_test hv).mul (cq.pow 2)))
    (int (cq.mul (b.continuous_gradEnergy hv)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply, Pi.pow_apply, b.laplacian_halfSquare]
  rw [show b.formTrace (Form.testHess v) x = b.laplacian v.val x from rfl]
  ring

/-- Spatial reduction of the Dirichlet variation. Only the trace constraint
and its scalar variation are needed, independent of any evolution model. -/
theorem poisson_ricci_variation (regular : b.RegularLogVolume)
    (eq : ∀ x, b.formTrace (Form.ricci b) x + b.laplacian v.val x = c)
    {s : M → ℝ} (change : ∀ x, s x = b.laplacian (b.laplacian v.val) x +
      (Form.ricci b).contractTest b v x) :
    -(∫ x, 2 * v.val x * s x + v.val x * b.hessianPair v.val v.val x +
      v.val x * (b.laplacian v.val x)^2 ∂b.probability ν) =
    -2 * b.lichnerowiczEnergy ν v.val +
        (∫ x, b.formGradient (Form.testHess v) v.val x ∂b.probability ν) +
        ∫ x, b.laplacian v.val x * b.gradEnergy v.val x ∂b.probability ν := by
  have ht : (Form.testHess v).LocallyHessian := Form.hess_local v.property
  have closed : (∫ x, v.val x * (Form.ricci b).contractTest b v x ∂b.probability ν) +
      (∫ x, v.val x * b.hessianPair v.val v.val x ∂b.probability ν) =
      -((∫ x, b.formGradient (Form.ricci b) v.val x ∂b.probability ν) +
        ∫ x, b.formGradient (Form.testHess v) v.val x ∂b.probability ν) :=
    b.integral_contract_sum w ν (b.ricci_local regular) ht eq v
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (b.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cv := a.continuous_test (Test4.twice v)
  have i₁ := int (cv.mul (b.continuous_laplacian (b.twice_laplacian v)))
  have i₂ := int (cv.mul ((Form.ricci b).contractTest b v).continuous)
  have i₃ := int (cv.mul (b.continuous_hessianPair v v))
  have i₄ := int (cv.mul ((b.continuous_laplacian (Test4.twice v)).pow 2))
  have split (x) : 2 * v.val x * s x =
      2 * (v.val x * b.laplacian (b.laplacian v.val) x +
        v.val x * (Form.ricci b).contractTest b v x) := by rw [change]; ring
  simp_rw [split]
  erw [integral_add (((i₁.add i₂).const_mul 2).add i₃) i₄,
    integral_add ((i₁.add i₂).const_mul 2) i₃, integral_const_mul, integral_add i₁ i₂]
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [b.integral_bilaplacian w ν v, b.lichnerowicz_formula w ν v]
  linarith only [closed, b.integral_hessian_gradient w ν v]

end Kahler.ComplexCover.Potential
