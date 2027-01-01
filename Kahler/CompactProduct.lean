module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Assembling compact operators into finite products

No linearity assumptions are needed. Finiteness supplies a single
neighborhood of zero on which all components have relatively compact image.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

variable {E : Type*} [TopologicalSpace E] [Zero E]

theorem compactOperator_pair {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
    {f : E → F} {g : E → G} (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (fun u => (f u, g u)) := by
  obtain ⟨K, hk, hf⟩ := hf
  obtain ⟨L, hl, hg⟩ := hg
  exact ⟨K ×ˢ L, hk.prod hl, inter_mem hf hg⟩

theorem compactOperator_pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, TopologicalSpace (F i)] {f : ∀ i, E → F i} (h : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator (fun u i => f i u) := by
  choose K hk hn using h
  refine ⟨_, isCompact_pi_infinite hk, ?_⟩
  exact eventually_all.mpr fun i => (hn i : ∀ᶠ u in 𝓝 (0 : E), f i u ∈ K i)

end Kahler
