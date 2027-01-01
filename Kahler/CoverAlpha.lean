module

public import Kahler.UpperClassical
public import Kahler.UpperComparison
public import Kahler.Energy.CoverAubinCocycleSegment

/-! # Restrict the background alpha invariant to classical potentials -/
@[expose] public section
namespace Kahler
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b u : a.Potential} {φ : M → ℝ}

theorem ComplexCover.Potential.Represents.upperTest (h : b.Represents u φ) :
    a.UpperTest b.metric φ := by
  apply h.twice.upperTest
  intro i y hy
  rw [ComplexCover.testForm, h.gram hy, add_sub_cancel]
  exact (u.positive i y hy).posSemidef

theorem AlphaInvariant.admissible {μ : (M → ℝ) → ℝ}
    (h : AlphaInvariant μ (a.UpperTest b.metric)) : AlphaInvariant μ b.admissible := by
  obtain ⟨ε,C,hε,hC,est⟩ := h
  refine ⟨ε,C,hε,hC,?_⟩
  rintro f ⟨v,k⟩
  exact est f k.upperTest

end Kahler
