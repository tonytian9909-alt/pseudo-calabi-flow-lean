module

public import Kahler.RealGram
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-! # Real divergence of a complex coordinate vector field

The real trace uses both axes of each complex coordinate. The two
diagonal entries give twice the real part of the Wirtinger derivative.
No complex differentiability of the vector field is required.
-/
@[expose] public section
namespace Kahler.ComplexCoordinates
open ComplexHessian MatrixCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → ℂ}

theorem trace_fderiv {F : (ι → ℂ) → ι → ℂ} (h : DifferentiableAt ℝ F y) :
    LinearMap.trace ℝ _ (fderiv ℝ F y).toLinearMap =
      2 * (∑ i, dz (X i) (Y i) (fun z => F z i) y).re := by
  rw [LinearMap.trace_eq_matrix_trace ℝ realCoordinateBasis, Matrix.trace,
    Fintype.sum_prod_type, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, dz, fderiv_apply h i]
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, realCoordinateBasis,
    Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, Pi.basis_apply,
    Pi.basis_repr, X, Y]
  ring

/-- Sum over the flux index first, leaving the differentiating index
as the vector component. This order matches the cofactor divergence. -/
theorem trace_fderiv_sum {J : Type*} [Fintype J] {B : J → ι → (ι → ℂ) → ℂ}
    (h : ∀ j i, DifferentiableAt ℝ (B j i) y) :
    LinearMap.trace ℝ _ (fderiv ℝ (fun z i => ∑ j, B j i z) y).toLinearMap =
      2 * (∑ j, ∑ i, dz (X i) (Y i) (B j i) y).re := by
  have hf : DifferentiableAt ℝ (fun z i => ∑ j, B j i z) y :=
    differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun j _ => h j i
  rw [trace_fderiv hf, Finset.sum_comm (f := fun j i => dz (X i) (Y i) (B j i) y)]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dz, fderiv_fun_sum (fun j _ => h j i), _root_.sum_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

end Kahler.ComplexCoordinates
