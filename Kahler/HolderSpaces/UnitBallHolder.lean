module

public import Kahler.Parabolic.SpatialDifferenceQuotient
public import Kahler.HolderSpaces.UnitBallNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-! # From uniform derivative bounds to directional Hölder estimates

On an arbitrary convex set use the mean value inequality at distances
at most one and the uniform bound at larger distances. Evaluation in
a direction of norm at most one preserves the derivative bounds.
-/
@[expose] public section
namespace Kahler.Spatial
open Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {α K : ℝ} {f : E → ℝ} {k : ℕ}

/-- A bounded function with bounded derivative on a convex set admits a
uniform estimate for every Hölder exponent between zero and one. -/
theorem Zero.of_fderiv (ha : 0 ≤ α) (ha' : α ≤ 1) (cv : Convex ℝ U)
    (d : ∀ x ∈ U, DifferentiableAt ℝ f x) (sup : ∀ x ∈ U, ‖f x‖ ≤ K)
    (der : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ K) : Zero α U f (2 * K) := by
  have cost (x) (hx : x ∈ U) : K ≤ 2 * K :=
    le_mul_of_one_le_left ((norm_nonneg _).trans (sup x hx)) one_le_two
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (sup x hx).trans (cost x hx)
  rw [← Real.norm_eq_abs]
  have hK := (norm_nonneg _).trans (sup x hx)
  rcases le_total ‖x-y‖ 1 with near | far
  · have cmp : ‖x-y‖ ≤ ‖x-y‖ ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) near ha ha'
    exact (cv.norm_image_sub_le_of_norm_fderiv_le d der hy hx).trans
      (mul_le_mul (cost x hx) cmp (norm_nonneg _) (hK.trans (cost x hx)))
  · have b := (norm_sub_le (f x) (f y)).trans (add_le_add (sup x hx) (sup y hy))
    rw [← two_mul] at b
    exact b.trans (le_mul_of_one_le_right (hK.trans (cost x hx)) (Real.one_le_rpow far ha))

/-- Operator norms through order k+1 control every ordered directional
derivative through order k, including its spatial Hölder seminorm. -/
theorem Bound.of_iterated (ha : 0 ≤ α) (ha' : α ≤ 1) (cv : Convex ℝ U)
    (reg : ∀ x ∈ U, ContDiffAt ℝ (k+1 : ℕ) f x)
    (cap : ∀ j ≤ k+1, ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ K) :
    Bound α U (2 * K) k f := by
  induction k generalizing f with
  | zero =>
    exact Zero.of_fderiv ha ha' cv (fun x hx => (reg x hx).differentiableAt (by simp))
      (by simpa only [norm_iteratedFDeriv_zero] using cap 0 (Nat.zero_le _))
      (by simpa only [norm_iteratedFDeriv_one] using cap 1 le_rfl)
  | succ k ih =>
    have d (x) (hx : x ∈ U) := (reg x hx).differentiableAt (by simp)
    refine ⟨Zero.of_fderiv ha ha' cv d ?_ ?_,fun v hv => ?_⟩
    · simpa only [norm_iteratedFDeriv_zero] using cap 0 (Nat.zero_le _)
    · simpa only [norm_iteratedFDeriv_one] using cap 1 (Nat.succ_le_succ (Nat.zero_le _))
    refine ⟨fun x => fderiv ℝ f x v, fun x hx => (d x hx).hasFDerivAt.hasLineDerivAt v, ?_⟩
    have dr (x) (hx : x ∈ U) : ContDiffAt ℝ (k+1 : ℕ) (fderiv ℝ f) x :=
      (reg x hx).fderiv_right (by rw [Nat.cast_succ (k+1)])
    refine ih (fun x hx => (dr x hx).clm_apply contDiffAt_const) fun j hj x hx => ?_
    apply (norm_iteratedFDeriv_clm_apply_const (c := v) (dr x hx) (Nat.cast_le.mpr hj)).trans
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (cap _ (Nat.succ_le_succ hj) x hx)

/-- A single constant for all the charts in the family. -/
theorem OnBalls.holder {ι : Type*} [Finite ι] [FiniteDimensional ℝ E]
    {f : ι → E → ℝ} (hf : OnBalls f) (ha : 0 ≤ α) (ha' : α ≤ 1) (i : ι) (k : ℕ) :
    Bound α (ball (0 : E) 1) (2 * ballNorm f (k+1)) k (f i) :=
  Bound.of_iterated ha ha' (convex_ball _ _)
    (fun _ hx => (hf.at_ball i hx).of_le (by simp)) (fun _ hj _ hx => hf.le i hj hx)

end Kahler.Spatial
