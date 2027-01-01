module

public import Kahler.LinearizedTest
public import Kahler.CoverProbability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A weighted bound for the variation of the inverse pairing

Both squared terms have the same integral in the moving metric. Passing
to the source in the reference metric costs a single inverse density.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Fintype κ]
  {a : ComplexCover ι κ X} (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {b g : a.Potential} {f ψ φ : X → ℝ} {B L : ℝ}
include w

/-- Exact change of volume for the square of a Poisson source. -/
theorem Represents.laplacian_sq_source (hg : b.Represents g ψ) {v : X → ℝ}
    (eq : ∀ x, -(Real.exp (b.ratio g x) * g.laplacian v x) = f x) :
    (∫ x, (g.laplacian v x)^2 ∂g.probability ν) =
      ∫ x, Real.exp (-b.ratio g x) * f x ^ 2 ∂b.probability ν := by
  rw [hg.probability_ratio w ν, integral_exp_density (b.continuous_ratio g)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← eq x, neg_sq, mul_pow, sq (Real.exp _), ← mul_assoc, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The total bound uses only a lower bound on the log volume ratio.
The test function φ can have either sign. -/
theorem hessian_variation_le (hg : b.Represents g ψ) (low : ∀ x, -B ≤ b.ratio g x)
    (v : a.Test4) (eq : ∀ x, -(Real.exp (b.ratio g x) * g.laplacian v.val x) = f x)
    (cφ : Continuous φ) (cap : ∀ x, |φ x| ≤ L) (hl : 0 ≤ L) :
    (∫ x, φ x * ((g.laplacian v.val x)^2 - g.hessianPair v.val v.val x) ∂g.probability ν) ≤
      2 * Real.exp B * L * ∫ x, f x ^ 2 ∂b.probability ν := by
  rcases isEmpty_or_nonempty X with empty | inhabited
  · simp only [integral_of_isEmpty, mul_zero, le_refl]
  have int (k : a.Potential) {p : X → ℝ} (h : Continuous p) :
      Integrable p (k.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cl := g.continuous_laplacian (f := v.val) (fun i => (v.property i).of_le (by norm_num))
  have ch : Continuous (g.hessianPair v.val v.val) :=
    (Form.testHess v).continuous_contraction (Form.testHess v) g
  have same : (∫ x, g.hessianPair v.val v.val x ∂g.probability ν) =
      ∫ x, (g.laplacian v.val x)^2 ∂g.probability ν := by
    rw [probability, integral_smul_measure, integral_smul_measure, g.integral_hessian_sq w ν v.property]
  have transfer : (∫ x, (g.laplacian v.val x)^2 ∂g.probability ν) ≤
      Real.exp B * ∫ x, f x ^ 2 ∂b.probability ν := by
    have cr := b.continuous_ratio g
    have cf : Continuous f := (cr.rexp.mul cl).neg.congr eq
    rw [hg.laplacian_sq_source w ν eq, ← integral_const_mul]
    refine integral_mono (int b (cr.neg.rexp.mul (cf.pow 2)))
      ((int b (cf.pow 2)).const_mul _) ?_
    exact fun x => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le.mp (low x))) (sq_nonneg _)
  calc
    _ ≤ ∫ x, L * ((g.laplacian v.val x)^2 + g.hessianPair v.val v.val x) ∂g.probability ν := by
      refine integral_mono (int g (cφ.mul ((cl.pow 2).sub ch)))
        (int g (continuous_const.mul ((cl.pow 2).add ch))) ?_
      intro x
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul (cap x) ?_ (abs_nonneg _) hl
      have pos : 0 ≤ g.hessianPair v.val v.val x := (Form.testHess v).contraction_nonneg g x
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg pos])
    _ = L * (2 * ∫ x, (g.laplacian v.val x)^2 ∂g.probability ν) := by
      have iz : Integrable (fun x => (g.laplacian v.val x)^2) (g.probability ν) :=
        int g (cl.pow 2)
      rw [integral_const_mul, integral_add iz (int g ch), same, two_mul]
    _ ≤ L * (2 * (Real.exp B * ∫ x, f x ^ 2 ∂b.probability ν)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left transfer zero_le_two) hl
    _ = _ := by ring

end Kahler.ComplexCover.Potential
