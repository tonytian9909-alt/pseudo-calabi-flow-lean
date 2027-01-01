module

public import Kahler.Sobolev.Sobolev
public import Kahler.RealDifferential
public import Kahler.CoverRatio

/-! # Comparing the real and complex W¹ᵠ conventions

The volume measure stays fixed. Only the length of the first derivative
changes, so an upper bound increases by at most √2.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

theorem sobolev_scale_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q k : ℝ} (hq : q ≠ 0) (hk : 1 ≤ k) (f : X → ℝ) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    sobolev μ q f (fun x => k * g x) ≤ k * sobolev μ q f g := by
  have kn := zero_le_one.trans hk
  have scale : moment μ q (fun x => k * g x) = k ^ q * moment μ q g := by
    simp only [moment, Real.mul_rpow kn (hg _), integral_const_mul]
  rw [sobolev, sobolev, scale, Real.mul_rpow (Real.rpow_nonneg kn _) (moment_nonneg μ q hg),
    Real.rpow_rpow_inv kn hq, mul_add]
  exact add_le_add (le_mul_of_one_le_left
    (Real.rpow_nonneg (moment_nonneg μ q (fun x => abs_nonneg (f x))) _) hk) le_rfl

namespace ComplexCover.Potential
variable {I κ X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X] [MeasurableSpace X]
  {a : ComplexCover I κ X} (b : a.Potential)

theorem sobolev_real_le (μ : Measure X) {q : ℝ} (hq : q ≠ 0) {f : X → ℝ} (hf : a.Twice f) :
    sobolev μ q f (b.differentialNorm f) ≤ Real.sqrt 2 * sobolev μ q f (b.length f) := by
  rw [show b.differentialNorm f = _ from funext (b.differentialNorm_eq hf)]
  exact sobolev_scale_le μ hq (Real.one_le_sqrt.mpr one_le_two) f (b.length_nonneg f)

end ComplexCover.Potential
end Kahler
