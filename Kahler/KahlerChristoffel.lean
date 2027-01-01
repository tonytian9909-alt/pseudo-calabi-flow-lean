module

public import Kahler.ComplexHessianForm
public import Kahler.Christoffel
import Mathlib.Tactic.Ring

/-! # Complex linearity of the Kähler connection

In the Koszul formula the first variation of the metric comes from the
J-invariant part of a third derivative. Reversing the outer two slots
of that derivative cancels the terms in the commutator with J.
-/

@[expose] public section
namespace Kahler
open Filter
open scoped Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private theorem form_eval_deriv {B : E → E →L[ℝ] E →L[ℝ] ℝ} (d : DifferentiableAt ℝ B x)
    (u v w : E) : fderiv ℝ (fun y => B y v w) x u = fderiv ℝ B x u v w := by
  let ev := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp x d.hasFDerivAt).fderiv u

/-- Reverse the outer arguments of a real third derivative. -/
theorem third_fderiv_reverse {f : E → ℝ} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x w v u := by
  have h := hf.fderiv_right (m := 2) (by norm_num)
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have eq : (fun y => fderiv ℝ (fderiv ℝ f) y u w) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ f) y w u := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hy.isSymmSndFDerivAt (by norm_num) u w
  rw [h.isSymmSndFDerivAt (by simp) u v, h.isSymmSndFDerivAt (by simp) w v,
    ← form_eval_deriv d, ← form_eval_deriv d, eq.fderiv_eq]

end

namespace MatrixCalculus
open ComplexCoordinates ComplexHessian Matrix
open PotentialChart (complexify)
open scoped ComplexOrder Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι]

theorem realMetricForm_I_right (G : Matrix ι ι ℂ) (v w : ι → ℂ) :
    realMetricForm G v (Complex.I • w) = -realMetricForm G (Complex.I • v) w := by
  rw [realMetricForm_apply, realMetricForm_apply, star_smul, mulVec_smul, dotProduct_smul,
    smul_dotProduct, Complex.star_def, Complex.conj_I, neg_smul, Complex.neg_re, mul_neg]

variable [DecidableEq ι] {x : ι → ℂ} {f : (ι → ℂ) → ℝ}

theorem fderiv_realMetricForm_gram (hf : ContDiffAt ℝ 3 f x) (u v w : ι → ℂ) :
    fderiv ℝ (fun y => realMetricForm (gram X Y (complexify f) y)) x u v w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w +
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u (Complex.I • v) (Complex.I • w)) / 2 := by
  have dg := (realMetricForm_contDiffAt (contDiffAt_entries.mp
    (contDiff_gram (m := 1) X Y (contDiff_ofReal hf) (by norm_num)))).differentiableAt one_ne_zero
  let D := fderiv ℝ (fderiv ℝ f)
  have d : DifferentiableAt ℝ D x := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dv (a b : ι → ℂ) : DifferentiableAt ℝ (fun y => D y a b) x :=
    (d.clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
  have eq : (fun y => realMetricForm (gram X Y (complexify f) y) v w) =ᶠ[𝓝 x]
      fun y => (2 : ℝ)⁻¹ * (D y v w + D y (Complex.I • v) (Complex.I • w)) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    rw [realMetricForm_gram (hy.of_le (by norm_num)), div_eq_inv_mul]
  rw [← form_eval_deriv dg, eq.fderiv_eq, fderiv_const_mul ((dv _ _).fun_add (dv _ _)),
    fderiv_fun_add (dv _ _) (dv _ _), div_eq_inv_mul, ← form_eval_deriv d, ← form_eval_deriv d]
  rfl

/-- The Christoffel map of a Kähler potential commutes with multiplication
by i on the vector being differentiated. -/
theorem christoffel_complex (hf : ContDiffAt ℝ 3 f x) (hp : (gram X Y (complexify f) x).PosDef)
    (u v : ι → ℂ) :
    christoffel (fun y => realMetricForm (gram X Y (complexify f) y)) x u (Complex.I • v) =
      Complex.I • christoffel (fun y => realMetricForm (gram X Y (complexify f) y)) x u v := by
  let B := fun y => realMetricForm (gram X Y (complexify f) y)
  have pos : ∀ z, z ≠ 0 → 0 < B x z z := realMetricForm_pos hp
  apply (metricFlip_invertible pos).injective
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, realMetricForm_I_right,
    christoffel_pair (B := B) (x := x) pos, christoffel_pair (B := B) (x := x) pos]
  have neg_apply (L : (ι → ℂ) →L[ℝ] ℝ) (z : ι → ℂ) : (-L) z = -L z := rfl
  simp only [B, fderiv_realMetricForm_gram hf, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, neg_apply]
  rw [third_fderiv_reverse hf (Complex.I • v) u w,
    third_fderiv_reverse hf (Complex.I • v) (Complex.I • u) (Complex.I • w),
    third_fderiv_reverse hf w (Complex.I • u) v, third_fderiv_reverse hf v u (Complex.I • w)]
  ring

end MatrixCalculus
end Kahler
