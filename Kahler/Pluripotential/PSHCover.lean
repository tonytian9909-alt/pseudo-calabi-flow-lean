module

public import Kahler.Pluripotential.PSHComparison
public import Kahler.LeviCover

/-! # Local tests for continuous potentials on complex covers

Only the coordinate sources need to be open. There is no compactness
condition on the space being covered and no global approximation input.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {u : M → ℝ}

theorem ContinuousPSH.weak (p : b.ContinuousPSH u) : b.WeakPSH u :=
  fun i => (p i).weak MeasureTheory.volume (a.e i).open_source

theorem weakPSH_iff : b.WeakPSH u ↔ b.ContinuousPSH u :=
  ⟨WeakPSH.psh, ContinuousPSH.weak⟩

theorem positiveCurrent_iff : b.PositiveCurrent u ↔ b.ContinuousPSH u :=
  ⟨PositiveCurrent.psh, fun p => p.weak.positiveCurrent⟩

theorem weakPSH_iff_upperTest : b.WeakPSH u ↔ Continuous u ∧ a.UpperTest b.metric u :=
  weakPSH_iff.trans continuousPSH_iff

end Kahler.ComplexCover.Potential
