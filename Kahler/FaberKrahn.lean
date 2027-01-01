module

public import Kahler.CoverResolvent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Relative Faber–Krahn inequality on the classical test domain -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  [Fintype κ] [MeasurableSpace X] [BorelSpace X] {a : ComplexCover ι κ X}

/-- The support and the L² norm use the reference probability μ.
The energy uses the metric volume. -/
def FaberKrahn (u : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    (μ : Measure X) (B : Set X) (r ε M θ : ℝ) : Prop :=
  ∀ A ⊆ B, MeasurableSet A → μ.real A / μ.real B ≤ ε →
    ∀ z, a.Twice z → Function.support z ⊆ A →
      (∫ x, z x ^ 2 ∂μ) ≤ M * (μ.real A / μ.real B) ^ θ *
        (r * ∫ x, (u.length z x) ^ 2 ∂u.probability ν)

end Kahler.ComplexCover.Potential
