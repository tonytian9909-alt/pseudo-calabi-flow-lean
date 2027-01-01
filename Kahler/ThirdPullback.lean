module

public import Kahler.CoordinateJacobian
public import Kahler.FrameContinuity

/-! # First derivative of a pulled-back Kähler metric

For a holomorphic map tangent to the identity the first derivative of
the pullback metric is the old derivative plus the holomorphic derivative
of the Jacobian, when the old metric at the centre is the identity.
This calculation does not require either coordinate system to be normal.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open Matrix MatrixCalculus ComplexHessian Filter
open scoped Matrix.Norms.Operator Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {z : ι → ℂ}
  {f : (ι → ℂ) → ι → ℂ} {b : (ι → ℂ) → ℂ}

theorem jac_smooth (h : ContDiffAt ℂ 2 f z) : ContDiffAt ℝ 1 (jac f) z := by
  refine contDiffAt_entries.mpr fun i j => ?_
  exact contDiffAt_pi.mp (((h.restrict_scalars ℝ).fderiv_right (m := 1)
    (by norm_num)).clm_apply (contDiffAt_const (c := X i))) j

theorem zMat_adjoint_jac (h : ContDiffAt ℂ 2 f z) (k : ι) :
    zMat X Y k (fun y => (jac f y)ᴴ) z = 0 := by
  ext i j : 1
  rw [zMat_entry X Y ((contDiffAt_adjoint (jac_smooth h)).differentiableAt one_ne_zero)]
  exact ((hol h).conjugate_jac k j i).2

theorem gram_pullback_germ (h : ContDiffAt ℂ 2 f z) (hb : ContDiffAt ℝ 2 b (f z)) :
    gram X Y (b ∘ f) =ᶠ[𝓝 z] fun y => jac f y * (gram X Y b ∘ f) y * (jac f y)ᴴ := by
  filter_upwards [h.eventually (by simp), h.continuousAt.eventually (hb.eventually (by simp))]
    with y hy hby
  exact gram_pullback hy hby

private theorem tangent_derivative {G : (ι → ℂ) → Matrix ι ι ℂ}
    (h : ContDiffAt ℂ 2 f z) (tangent : jac f z = 1)
    (d : DifferentiableAt ℝ G (f z)) (k : ι) :
    zMat X Y k (G ∘ f) z = zMat X Y k G (f z) := by
  have df := h.differentiableAt (by norm_num)
  unfold zMat direction
  rw [fderiv_comp z d (df.restrictScalars ℝ),
    fderiv_id_of_jac df tangent]
  rfl

theorem metric_derivative (h : ContDiffAt ℂ 2 f z) (tangent : jac f z = 1)
    (hb : ContDiffAt ℝ 3 b (f z)) (unit : gram X Y b (f z) = 1) (k : ι) :
    zMat X Y k (gram X Y (b ∘ f)) z =
      zMat X Y k (jac f) z + zMat X Y k (gram X Y b) (f z) := by
  have da := (jac_smooth h).differentiableAt one_ne_zero
  have dc := (contDiffAt_adjoint (jac_smooth h)).differentiableAt one_ne_zero
  have dg := (contDiff_gram X Y hb (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dp := dg.comp z ((h.restrict_scalars ℝ).differentiableAt (by norm_num))
  unfold zMat
  rw [direction_congr _ _ _ (gram_pullback_germ h (hb.of_le (by norm_num))),
    direction_mul _ _ _ (da.fun_mul dp) dc, direction_mul _ _ _ da dp,
    show direction (X k) (Y k) (-Complex.I) (gram X Y b ∘ f) z = _ from
      tangent_derivative h tangent dg k,
    show direction (X k) (Y k) (-Complex.I) (fun y => (jac f y)ᴴ) z = 0 from
      zMat_adjoint_jac h k, Function.comp_apply, unit, tangent, conjTranspose_one,
    mul_one, one_mul, mul_one, mul_zero, add_zero]
  rfl

theorem third_tangent (h : ContDiffAt ℂ 3 f z) (tangent : jac f z = 1)
    (hb : ContDiffAt ℝ 3 b (f z)) (unit : gram X Y b (f z) = 1) (k i j : ι) :
    third X Y (b ∘ f) z k i j =
      dz (X k) (Y k) (fun y => jac f y i j) z + third X Y b (f z) k i j := by
  have h₂ := h.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  rw [← zMat_gram X Y (hb.comp z (h.restrict_scalars ℝ)),
    metric_derivative h₂ tangent hb unit, Matrix.add_apply,
    zMat_gram X Y hb, zMat_entry X Y ((jac_smooth h₂).differentiableAt one_ne_zero)]

end Kahler.ComplexCoordinates
