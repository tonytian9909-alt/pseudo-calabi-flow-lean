module

public import Kahler.AutClass
import Mathlib.Topology.ContinuousMap.Compact

/-! # Small displacements in the compact-open topology

A single uniform displacement suffices. This uses the topology on point
maps fixed by the automorphism group and the standard sup metric on
continuous maps with compact source.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Metric
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [MetricSpace M] [CompactSpace M]
  (a : ComplexCover ι κ M)

theorem aut₀_eventually_iff {P : a.Aut₀ → Prop} :
    (∀ᶠ g : a.Aut₀ in 𝓝 1, P g) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : a.Aut₀, (∀ x : M, dist (g • x) x < ε) → P g := by
  rw [a.aut₀_embedding.toIsInducing.nhds_eq_comap, eventually_comap, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨ε,he,h⟩
    exact ⟨ε,he,fun g hg => h ((ContinuousMap.dist_lt_iff he).mpr hg) g rfl⟩
  · rintro ⟨ε,he,h⟩
    refine ⟨ε,he,?_⟩
    rintro f hf g rfl
    exact h g ((ContinuousMap.dist_lt_iff he).mp hf)

variable {a} [DecidableEq ι] {b : a.Potential}

/-- The radius may depend on the class and the auxiliary distance, but
is chosen before the point and the automorphism. -/
theorem Potential.aut₀_preserves_of_small {ε : ℝ} (he : 0 < ε)
    (small : ∀ g : a.Aut₀, (∀ x : M, dist (g • x) x < ε) → b.PreservesClass (fun x => g • x)) :
    ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) :=
  aut₀_preserves_of_nhds (a.aut₀_eventually_iff.mpr ⟨ε,he,small⟩)

end Kahler.ComplexCover
