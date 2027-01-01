module

public import Kahler.DualEnergy
import Mathlib.Tactic.Linarith

/-! # Perturbing the source of a dual energy estimate

Uniform approximation of a source can be used before taking the
supremum over tests. The estimate below keeps the loss in the energy
coefficient explicit, so no restriction on the approximation scale
relative to the Poincaré constant is needed at this step.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} {k : a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  {μ : Measure X} [IsProbabilityMeasure μ] {f g y : X → ℝ} {A P ε : ℝ}

/-- Test the variational bound against a solution for the perturbed
source g. Only the energy identity and a Poincaré bound for y are used. -/
theorem DualBound.approximate (bound : k.DualBound ν μ f A) (cf : Continuous f)
    (cg : Continuous g) (hy : a.Twice y)
    (eq : (∫ x, g x * y x ∂μ) = k.dirichlet ν y)
    (poin : (∫ x, y x ^ 2 ∂μ) ≤ P * k.dirichlet ν y)
    (he : 0 < ε) (close : ∀ x, |g x - f x| ≤ ε) :
    (1 - ε*P) * k.dirichlet ν y ≤ A + ε := by
  have cy := a.continuous_test hy
  have int {v : X → ℝ} (h : Continuous v) : Integrable v μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ig : Integrable (fun x => g x * y x) μ := int (cg.mul cy)
  have iF : Integrable (fun x => f x * y x) μ := int (cf.mul cy)
  have iy : Integrable (fun x => y x ^ 2) μ := int (cy.pow 2)
  have err : (∫ x, 2 * (g x * y x - f x * y x) ∂μ) ≤ ∫ x, ε * (1 + y x^2) ∂μ := by
    refine integral_mono ((ig.sub iF).const_mul _)
      (((integrable_const _).add iy).const_mul _) ?_
    intro x
    have e := (le_abs_self ((g x - f x) * y x)).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (close x) (abs_nonneg _)))
    have sq := mul_nonneg he.le (sq_nonneg (|y x| - 1))
    rw [sub_sq,sq_abs] at sq
    linarith only [e,sq]
  rw [integral_const_mul,integral_sub ig iF,integral_const_mul,
    integral_add (integrable_const _) iy,integral_const,probReal_univ,one_smul,eq] at err
  linarith only [err,bound y hy,mul_le_mul_of_nonneg_left poin he.le]

end Kahler.ComplexCover.Potential
