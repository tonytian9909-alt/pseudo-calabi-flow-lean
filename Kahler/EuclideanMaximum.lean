module

public import Kahler.EuclideanSchauder
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Kahler.LocalMinimum
import Kahler.LeftSlope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Directional tests at a penalized maximum

The spatial estimate is independent of the state equation. The time
test uses only left slopes, including at the right endpoint.
-/

@[expose] public section
namespace Kahler.Schauder
open Set Filter

/-- A quadratic spatial penalty produces the same Hessian bound in
every direction, with no dimension-dependent factor. -/
theorem hessian_le_of_maximum {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : W → ℝ} (hf : ContDiff ℝ 2 f) {c : ℝ} {x : W}
    (hm : ∀ y, f y - c * ‖y‖^2 ≤ f x - c * ‖x‖^2) (v : W) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 2 * c * ‖v‖^2 := by
  let b (y : W) := c * ‖y‖^2
  have hb : ContDiff ℝ 2 b := contDiff_const.mul (contDiff_norm_sq ℝ)
  have low : IsLocalMin (b - f) x := Eventually.of_forall fun y => by
    simpa only [Pi.sub_apply, b, neg_sub] using neg_le_neg (hm y)
  have cap := d2_nonneg (u := b - f) (hb.sub hf).contDiffAt low v
  let L : W →L[ℝ] W →L[ℝ] ℝ := c • (2 • innerSL ℝ (E := W))
  have first : fderiv ℝ (b - f) = (L : W → W →L[ℝ] ℝ) - fderiv ℝ f := by
    funext y
    rw [fderiv_sub (hb.differentiable (by norm_num) y) (hf.differentiable (by norm_num) y)]
    have norm : DifferentiableAt ℝ (fun y : W => ‖y‖^2) y :=
      (hasStrictFDerivAt_norm_sq y).differentiableAt
    rw [show b = (fun y : W => c * ‖y‖^2) from rfl, fderiv_const_mul norm, fderiv_norm_sq_apply]
    rfl
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [first, fderiv_sub L.differentiableAt (df x), L.hasFDerivAt.fderiv] at cap
  change 0 ≤ L v v - fderiv ℝ (fderiv ℝ f) x v v at cap
  refine (sub_nonneg.mp cap).trans_eq ?_
  change c * ((2:ℕ) • inner ℝ v v) = _
  rw [real_inner_self_eq_norm_sq, two_smul]
  ring

/-- The time derivative at a maximum is nonnegative, even at the
final endpoint where only left slopes are available. -/
theorem left_slope_nonneg {g : ℝ → ℝ} {D t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (pos : 0 < t) (der : HasDerivWithinAt g D (Icc 0 1) t)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, g s ≤ g t) : 0 ≤ D :=
  neg_nonpos.mp (ComplexCover.time_nonpos_of_min (g := -g) ⟨pos,ht.2⟩ der.neg
    (fun s hs => neg_le_neg (hm s hs)))

end Kahler.Schauder
