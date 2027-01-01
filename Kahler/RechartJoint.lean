module

public import Kahler.CompatibleRegularity

/-! # Joint regularity in two systems of charts

The parameter set is arbitrary. Only the spatial variable is changed
locally, so one-sided derivatives at parameter endpoints are preserved.
-/
@[expose] public section
namespace Kahler.ComplexCover.Rechart
open Set Filter
open scoped Topology ContDiff

variable {ι κ M J : Type*} [Fintype ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J)
  {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem joint_iff {k : WithTop ℕ∞} (hk : k ≤ ∞) (D : Set P) (u : P → M → F) :
    (∀ j, ContDiffOn ℝ k (fun z : P × (ι → ℂ) => u z.1 (r.atlas.e j z.2))
      (D ×ˢ (r.atlas.e j).source)) ↔
    (∀ i, ContDiffOn ℝ k (fun z : P × (ι → ℂ) => u z.1 (a.e i z.2))
      (D ×ˢ (a.e i).source)) :=
  r.compatible.joint_iff hk D u

end Kahler.ComplexCover.Rechart
