module

public import Kahler.ProductGeometry.ProductMetricForm
public import Kahler.Christoffel

/-! # Christoffel symbols of a scaled metric times the Euclidean line

Only the horizontal block of the product metric varies. Its factor
ℓ² appears on both sides of the pairing formula and cancels.
-/

@[expose] public section
namespace Kahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} {l : ℝ}

private theorem fderiv_form_apply (d : DifferentiableAt ℝ B x) (u v w : E) :
    fderiv ℝ (fun y => B y v w) x u = fderiv ℝ B x u v w := by
  rw [fderiv_clm_apply (d.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply d (differentiableAt_const v)]
  simp

theorem fderiv_productMetricForm (l : ℝ) (d : DifferentiableAt ℝ B x)
    (s : ℝ) (u v w : E × ℝ) :
    fderiv ℝ (fun z : E × ℝ => productMetricForm l (B z.1)) (x,s) u v w =
      l^2 * fderiv ℝ B x u.1 v.1 w.1 := by
  have dp : DifferentiableAt ℝ (fun z : E × ℝ => productMetricForm l (B z.1)) (x,s) :=
    differentiableAt_productMetricForm l (d.comp (x,s) differentiableAt_fst)
  have db := (d.clm_apply (differentiableAt_const v.1)).clm_apply (differentiableAt_const w.1)
  rw [← fderiv_form_apply dp, ← fderiv_form_apply d]
  change fderiv ℝ (fun z : E × ℝ => l^2 * ((fun y => B y v.1 w.1) ∘ Prod.fst) z +
    v.2 * w.2) (x,s) u = _
  rw [fderiv_add_const, fderiv_const_mul (db.comp (x,s) differentiableAt_fst),
    fderiv_comp _ db differentiableAt_fst, fderiv_fst]
  rfl

variable [FiniteDimensional ℝ E]

theorem christoffel_product (hl : 0 < l) (pos : ∀ v, v ≠ 0 → 0 < B x v v)
    (d : DifferentiableAt ℝ B x) (s : ℝ) (u v : E × ℝ) :
    christoffel (fun z : E × ℝ => productMetricForm l (B z.1)) (x,s) u v =
      (christoffel B x u.1 v.1, 0) := by
  have hp := productMetricForm_pos hl pos
  apply (metricFlip_invertible hp).injective
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
    christoffel_pair (B := fun z : E × ℝ => productMetricForm l (B z.1)) (x := (x,s)) hp,
    productMetricForm_apply, christoffel_pair pos, fderiv_productMetricForm l d,
    fderiv_productMetricForm l d, fderiv_productMetricForm l d,
    mul_zero, add_zero, ← mul_add, ← mul_sub, mul_div_assoc]

end Kahler
