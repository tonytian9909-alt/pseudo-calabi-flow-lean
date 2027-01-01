module

public import Kahler.LocalFormEnergy

/-! # Two normalizations at the reference metric -/
@[expose] public section
namespace Kahler.ComplexCover.Form

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [MeasurableSpace M] {a : ComplexCover ι κ M} {G : a.Form}

theorem LocallyKahler.zero_mem_energySlice [CompactSpace M] (h : G.LocallyKahler) :
    (0 : M → ℝ) ∈ G.energySlice := by
  refine ⟨h.smoothPotential_zero,?_⟩
  simp [Form.aubinEnergy,Form.meanAt]

theorem kEnergy_zero (G : a.Form) : G.kEnergy 0 = 0 := by
  simp [kEnergy,segmentEnergy]

end Kahler.ComplexCover.Form
