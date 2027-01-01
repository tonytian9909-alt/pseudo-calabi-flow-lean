module

public import Kahler.ComplexCover
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Weak Cauchy–Riemann equations in coordinates

The distribution pairing is bilinear. Thus the test derivative is
∂̄, with no conjugation. All tests are supported inside the open set.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Metric ComplexCoordinates ComplexHessian
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def WeakHolomorphic (ν : Measure (ι → ℂ)) (U : Set (ι → ℂ)) (u : (ι → ℂ) → ℂ) : Prop :=
  LocallyIntegrableOn u U ν ∧
  ∀ j : ι, ∀ ψ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ y in U, u y * dbar (X j) (Y j) ψ y ∂ν) = 0

end Kahler
