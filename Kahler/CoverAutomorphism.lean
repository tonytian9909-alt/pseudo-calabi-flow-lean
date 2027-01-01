module

public import Kahler.ClassAction
public import Kahler.HomeomorphTopology
public import Kahler.ManifoldBiholomorphism

/-! # The identity component of the biholomorphism group

The compact-open topology is taken on the point maps. The component
is computed inside the subgroup of biholomorphisms. No choice of a
potential for the transformed background is needed to define this group.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open IsManifold Topology
open scoped HomeomorphTopology Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

/-- Biholomorphisms in the given cover. -/
def automorphisms : Subgroup (M ≃ₜ M) where
  carrier := {f | a.ComplexDifferentiable f ∧ a.ComplexDifferentiable f.symm}
  one_mem' := by
    classical
    exact ⟨a.mapsHolomorphically_id.complexDifferentiable,
      a.mapsHolomorphically_id.complexDifferentiable⟩
  inv_mem' := fun h => ⟨h.2,h.1⟩
  mul_mem' := by
    classical
    intro f g hf hg
    have hol (u : M ≃ₜ M) (p : a.ComplexDifferentiable u) (q : a.ComplexDifferentiable u.symm) :
        a.MapsHolomorphically u := p.mapsHolomorphically (e := u.toEquiv) q
    exact ⟨((hol f hf.1 hf.2).comp (hol g hg.1 hg.2)).complexDifferentiable,
      ((hol g.symm hg.2 hg.1).comp (hol f.symm hf.2 hf.1)).complexDifferentiable⟩

theorem mem_automorphisms (f : M ≃ₜ M) :
    f ∈ a.automorphisms ↔ a.ComplexDifferentiable f ∧ a.ComplexDifferentiable f.symm :=
  Iff.rfl

/-- Use the subspace topology even outside the scope of the homeomorphism instances. -/
instance automorphismsTopology : TopologicalSpace a.automorphisms := inferInstance

instance automorphismsT2 [T2Space M] : T2Space a.automorphisms := inferInstance

/-- The inclusion in the compact-open space of continuous maps is an embedding. -/
theorem automorphisms_embedding :
    IsEmbedding (fun g : a.automorphisms => g.val.toContinuousMap) :=
  HomeomorphTopology.embedding.comp IsEmbedding.subtypeVal

section Manifold
variable [ChartedSpace (ι → ℂ) M]
local notation "I" => 𝓘(ℂ, ι → ℂ)

theorem mem_automorphisms_iff (chart : ∀ i, (a.e i).symm ∈ maximalAtlas I 1 M)
    (f : M ≃ₜ M) :
    f ∈ a.automorphisms ↔ MDifferentiable I I f ∧ MDifferentiable I I f.symm :=
  (complexDifferentiable_iff chart).and (complexDifferentiable_iff chart)

/-- The subgroup of biholomorphisms is independent of the compatible cover. -/
theorem automorphisms_eq {κ' : Type*} (c : ComplexCover ι κ' M)
    (ha : ∀ i, (a.e i).symm ∈ maximalAtlas I 1 M)
    (hc : ∀ j, (c.e j).symm ∈ maximalAtlas I 1 M) : a.automorphisms = c.automorphisms := by
  ext f
  rw [a.mem_automorphisms_iff ha, c.mem_automorphisms_iff hc]

theorem of_manifold_mem_automorphisms (ι M : Type*) [Fintype ι] [TopologicalSpace M]
    [ChartedSpace (ι → ℂ) M] [CompactSpace M] [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M]
    (f : M ≃ₜ M) :
    f ∈ (of_manifold ι M).automorphisms ↔
      MDifferentiable 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ι → ℂ) f ∧
      MDifferentiable 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ι → ℂ) f.symm :=
  (of_manifold_complexDifferentiable ι M).and (of_manifold_complexDifferentiable ι M)

end Manifold

variable [CompactSpace M] [T2Space M]

instance automorphismsTopologicalGroup : IsTopologicalGroup a.automorphisms := inferInstance

instance automorphismsContinuousSMul : ContinuousSMul a.automorphisms M := inferInstance

/-- The connected component containing the identity in the full biholomorphism group. -/
abbrev Aut₀ := ↥(Subgroup.connectedComponentOfOne ↥a.automorphisms)

theorem aut₀_embedding :
    IsEmbedding (fun g : a.Aut₀ => g.val.val.toContinuousMap) :=
  a.automorphisms_embedding.comp IsEmbedding.subtypeVal

instance aut₀_connected : ConnectedSpace a.Aut₀ :=
  isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1 : a.automorphisms)))

/-- The connected component computed inside the compact-open space of point maps
is exactly the image of the group used for the action. -/
theorem aut₀_range :
    Set.range (fun g : a.Aut₀ => g.val.val.toContinuousMap) =
      connectedComponentIn (Set.range (fun g : a.automorphisms => g.val.toContinuousMap))
        (ContinuousMap.id M) := by
  let E := fun g : a.automorphisms => g.val.toContinuousMap
  let D := connectedComponentIn (Set.range E) (E 1)
  change Set.range (fun g : a.Aut₀ => E g.val) = D
  have emb : IsEmbedding E := a.automorphisms_embedding
  have sub : D ⊆ Set.range E := connectedComponentIn_subset _ _
  have lift : IsPreconnected (E ⁻¹' D) := by
    apply emb.toIsInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq_of_subset sub]
    exact isPreconnected_connectedComponentIn
  have one : (1 : a.automorphisms) ∈ E ⁻¹' D := mem_connectedComponentIn (Set.mem_range_self _)
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩
    exact (isPreconnected_connectedComponent.image E emb.continuous.continuousOn)
      |>.subset_connectedComponentIn (Set.mem_image_of_mem E mem_connectedComponent)
        (Set.image_subset_range _ _) (Set.mem_image_of_mem E g.property)
  · intro y hy
    obtain ⟨g, rfl⟩ := sub hy
    exact ⟨⟨g, lift.subset_connectedComponent one hy⟩, rfl⟩

theorem aut₀_continuous : Continuous (fun p : a.Aut₀ × M => p.1 • p.2) :=
  continuous_smul

theorem aut₀_complex (g : a.Aut₀) : a.ComplexDifferentiable (fun x => g • x) :=
  g.val.property.1

variable [DecidableEq ι] {a}

theorem Potential.aut₀Action (b : a.Potential)
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x)) : b.ClassAction a.Aut₀ :=
  ⟨a.aut₀_complex,preserves⟩

end Kahler.ComplexCover
