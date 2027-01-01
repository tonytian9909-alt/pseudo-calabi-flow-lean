module

public import Kahler.CoverResolvent

/-! # A scalar Poisson problem at one fixed background

Only centered classical data enter. In particular this property makes
no reference to automorphisms, a Kähler class, or an evolution equation.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}

def ClassicalPoisson (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] : Prop :=
  ∀ f, a.Twice f → (∫ x, f x ∂b.probability ν) = 0 →
    ∃ v, a.Twice v ∧ ∀ x, b.laplacian v x = f x

end Kahler.ComplexCover.Potential
