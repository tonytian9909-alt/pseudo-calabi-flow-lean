module

public import Kahler.ComplexHessianForm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The Levi form as a distribution on a coordinate domain

For a constant direction v, test four times the Levi form by moving both
derivatives to a nonnegative scalar test function. The trace is taken along
v and i v. This formulation does not use a metric on the domain.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real plane Laplacian along an affine complex line. -/
def lineTrace (v : E) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x v v +
    fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v)

/-- Positivity of the distributional Levi form for a continuous potential.
Only the values of u inside U are tested. -/
structure ContinuousWeakPSHOn [MeasurableSpace E] (ν : Measure E)
    (U : Set E) (u : E → ℝ) : Prop where
  cont : ContinuousOn u U
  nonneg : ∀ (v : E) (g : E → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ U → (∀ x, 0 ≤ g x) → 0 ≤ ∫ x, u x * lineTrace v g x ∂ν

end Kahler
