module

public import Kahler.ManifoldKahler
public import Kahler.JointAtlas

/-! # Joint regularity on the given manifold, with its original charted space -/
@[expose] public section
namespace Kahler.ComplexCover
open Set
open scoped ContDiff Manifold

variable {ι M T F : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
  [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] [CompactSpace M]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem manifold_joint_iff {k : ℕ∞ω} (hk : k ≤ ∞) (I : Set T) (u : T → M → F) :
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,T) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ,F) k
      (fun p => u p.1 p.2) (I ×ˢ univ) ↔
    ∀ i, ContDiffOn ℝ k (fun p : T × (ι → ℂ) => u p.1 ((of_manifold ι M).e i p.2))
      (I ×ˢ ((of_manifold ι M).e i).source) := by
  let := realManifold ι M
  exact (of_manifold ι M).joint_of_charts_iff (of_manifold_smooth ι M)
    (fun i => contMDiffOn_chart (x := i.val)) hk I (fun p => u p.1 p.2)

end Kahler.ComplexCover
