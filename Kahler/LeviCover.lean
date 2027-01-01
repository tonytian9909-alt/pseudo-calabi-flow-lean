module

public import Kahler.LeviMeasure
public import Kahler.WeakCover

/-! # Directional Levi measures of a continuous Kähler potential -/
@[expose] public section
namespace Kahler.ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {u : M → ℝ}

/-- The local primitives of the background are added before testing.
All directions use the standard real coordinate volume. -/
def PositiveCurrent (b : a.Potential) (u : M → ℝ) : Prop :=
  ∀ i, HasLeviMeasures MeasureTheory.volume (a.e i).source (b.v i + u ∘ a.e i)

theorem PositiveCurrent.weak (h : b.PositiveCurrent u) : b.WeakPSH u :=
  fun i => (h i).weak

theorem WeakPSH.positiveCurrent (h : b.WeakPSH u) : b.PositiveCurrent u :=
  fun i => (h i).measures (a.e i).open_source

theorem PositiveCurrent.psh (h : b.PositiveCurrent u) : b.ContinuousPSH u :=
  h.weak.psh

end Kahler.ComplexCover.Potential

namespace Kahler.ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {u : M → ℝ}

theorem AffineMA.positiveCurrent_iff (solve : b.AffineMA) :
    b.PositiveCurrent u ↔ b.ContinuousPSH u :=
  ⟨PositiveCurrent.psh, fun h => (solve.weakPSH h).positiveCurrent⟩

end Kahler.ComplexCover.Potential
