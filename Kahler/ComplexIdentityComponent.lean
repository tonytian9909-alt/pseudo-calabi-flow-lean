module

public import Kahler.CoverAutomorphism
public import Kahler.HolomorphicAtlas

/-! # Biholomorphic maps in the compact-open space

The charted space underlying the real atlas retains its complex
coordinate transitions. Compute the identity component using complex
manifold differentiability in both directions and the topology on
continuous point maps.
-/
@[expose] public section
namespace Kahler.ComplexCover
open IsManifold
open scoped Manifold

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

local notation "I" => 𝓘(ℂ, ι → ℂ)

theorem complexAtlas_manifold :
    letI := a.realAtlas
    IsManifold I 1 M := by
  let := a.realAtlas
  let := a.complexAtlas_smooth
  infer_instance

/-- Membership is stated in terms of ordinary complex manifold maps,
without a chosen representative of a Kähler class. -/
def biholomorphicMaps : Set C(M,M) :=
  letI := a.realAtlas
  {σ | ∃ e : M ≃ₜ M, MDifferentiable I I e ∧ MDifferentiable I I e.symm ∧
    e.toContinuousMap = σ}

theorem automorphisms_range_biholomorphic :
    Set.range (fun g : a.automorphisms => g.val.toContinuousMap) = a.biholomorphicMaps := by
  let := a.realAtlas
  let := a.complexAtlas_manifold
  have charts : ∀ i, (a.e i).symm ∈ maximalAtlas I 1 M :=
    fun i => subset_maximalAtlas (a.coord_mem_atlas i)
  ext σ
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨d,e⟩ := (a.mem_automorphisms_iff charts g.val).mp g.property
    exact ⟨g.val,d,e,rfl⟩
  · rintro ⟨g,d,e,rfl⟩
    exact ⟨⟨g,(a.mem_automorphisms_iff charts g).mpr ⟨d,e⟩⟩,rfl⟩

theorem aut₀_biholomorphic [CompactSpace M] [T2Space M] :
    Set.range (fun g : a.Aut₀ => g.val.val.toContinuousMap) =
      connectedComponentIn a.biholomorphicMaps (ContinuousMap.id M) := by
  rw [a.aut₀_range, a.automorphisms_range_biholomorphic]

end Kahler.ComplexCover
