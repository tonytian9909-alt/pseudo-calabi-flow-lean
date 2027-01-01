module

public import Kahler.DetDerivative
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # First variation of a Gram volume density

In a fixed real basis the variation of a bilinear form induced by an
endomorphism A is AᵀG + GA. The two equal trace terms in Jacobi's
formula cancel the factor 1/2 from the square root.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Matrix MatrixCalculus
open scoped Matrix.Norms.Operator

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

def gramDensity (b : Module.Basis ι ℝ E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : ℝ :=
  Real.sqrt (Matrix.of fun i j => B x (b i) (b j)).det

/-- Jacobi's formula only needs differentiability at the base point. -/
theorem sqrt_det_variation {g : E → Matrix ι ι ℝ} {x v : E} {C : Matrix ι ι ℝ}
    (hg : DifferentiableAt ℝ g x) (hp : 0 < (g x).det)
    (hc : fderiv ℝ g x v = Cᵀ * g x + g x * C) :
    DifferentiableAt ℝ (fun y => Real.sqrt (g y).det) x ∧
    fderiv ℝ (fun y => Real.sqrt (g y).det) x v = Real.sqrt (g x).det * C.trace := by
  have hu := isUnit_iff_ne_zero.mpr hp.ne'
  have tr : ((g x)⁻¹ * fderiv ℝ g x v).trace = 2 * C.trace := by
    rw [hc, Matrix.mul_add, trace_add, trace_mul_cycle', ← Matrix.mul_assoc,
      mul_nonsing_inv _ hu, one_mul, trace_transpose, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hu, one_mul, two_mul]
  have dd : ContDiffAt ℝ 1 (fun M : Matrix ι ι ℝ => M.det) (g x) :=
    contDiffAt_det (g := id) contDiffAt_id
  have df := ((dd.differentiableAt one_ne_zero).comp x hg).sqrt hp.ne'
  refine ⟨df, ?_⟩
  let line (s : ℝ) := x + s • v
  have h₀ : line 0 = x := by simp [line]
  have hl : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  rw [← h₀] at hg df hu hp tr ⊢
  have jac := (det_hasDerivAt (hg.hasFDerivAt.comp_hasDerivAt 0 hl) hu).sqrt hp.ne'
  refine (df.hasFDerivAt.comp_hasDerivAt 0 hl).unique jac |>.trans ?_
  simp only [Function.comp_apply]
  erw [tr, div_eq_iff (mul_pos zero_lt_two (Real.sqrt_pos.mpr hp)).ne']
  linear_combination -2 * C.trace * Real.sq_sqrt hp.le

variable [FiniteDimensional ℝ E]

private def gramMap (b : Module.Basis ι ℝ E) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F' := Matrix ι ι ℝ) {
    toFun := fun B => Matrix.of fun i j => B (b i) (b j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem gramDensity_variation (b : Module.Basis ι ℝ E)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x v : E} {A : E →L[ℝ] E}
    (hb : DifferentiableAt ℝ B x) (hp : 0 < gramDensity b B x)
    (hc : ∀ u w, fderiv ℝ B x v u w = B x (A u) w + B x u (A w)) :
    DifferentiableAt ℝ (gramDensity b B) x ∧
      fderiv ℝ (gramDensity b B) x v = gramDensity b B x * LinearMap.trace ℝ E A.toLinearMap := by
  let g := gramMap b ∘ B
  have dg := (gramMap b).hasFDerivAt.comp x hb.hasFDerivAt
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  refine sqrt_det_variation (g := g) dg.differentiableAt (Real.sqrt_pos.mp hp) ?_
  unfold g
  rw [dg.fderiv]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  change fderiv ℝ B x v (b i) (b j) = _
  rw [hc]
  congr 1
  · have e := congrArg ((B x).flip (b j)) (b.sum_repr (A (b i)))
    rw [map_sum] at e
    simpa only [map_smul, smul_eq_mul, transpose_apply, LinearMap.toMatrix_apply] using! e.symm
  · have e := congrArg (B x (b i)) (b.sum_repr (A (b j)))
    rw [map_sum] at e
    simpa only [map_smul, smul_eq_mul, mul_comm, LinearMap.toMatrix_apply] using! e.symm

end Kahler
