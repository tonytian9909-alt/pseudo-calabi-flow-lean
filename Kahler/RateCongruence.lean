module

public import Kahler.ChartConvergence

/-! # Exponential estimates only see the specified time interval -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} {b : a.Potential} {U V : ℝ → X → ℝ}
  {ψ : X → ℝ} {δ s : ℝ}

/-- Neither the curve nor its local representatives need to agree before s. -/
theorem ExponentialFrom.congr (rate : b.ExponentialFrom U ψ δ s)
    (e : EqOn U V (Ici s)) : b.ExponentialFrom V ψ δ s := by
  obtain ⟨⟨A,hA,cap⟩,jet⟩ := rate
  refine ⟨⟨A,hA,fun t ht => ?_⟩,?_⟩
  · rw [← e ht]
    exact cap t ht
  intro k i K hk sub
  obtain ⟨C,hC,bound⟩ := jet k i K hk sub
  refine ⟨C,hC,fun t ht => ?_⟩
  rw [← e ht]
  exact bound t ht

end Kahler.ComplexCover.Potential
