module

public import Kahler.HolderSpaces.JetCover

/-! # The inherited max norms on chart jets and their finite product

Name the submodule instances explicitly to avoid repeated instance
search through nested products of operator spaces.
-/
@[expose] public section
noncomputable section
namespace Kahler

@[instance_reducible]
def realSubspace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Submodule ℝ E) : NormedSpace ℝ s := s.normedSpace

namespace Little
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (β : ℝ) (K : Set W) [CompactSpace ↥K] (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]

instance : NormedAddCommGroup (Jet β K B) := (jetGraph β K B).normedAddCommGroup
instance : NormedSpace ℝ (Jet β K B) := (jetGraph β K B).normedSpace

end Little

namespace ComplexCover.Partition
variable {I κ X : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover I κ X} (w : a.Partition) (β : ℝ)

instance : NormedAddCommGroup (w.Strong β) := (w.strongGraph β).normedAddCommGroup
instance : NormedSpace ℝ (w.Strong β) := realSubspace (w.strongGraph β)

end ComplexCover.Partition
end Kahler
