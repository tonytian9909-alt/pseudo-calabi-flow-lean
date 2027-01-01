module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Algebra.Group.Subgroup.Actions

/-! # Compact-open topology on the homeomorphism group

For a compact Hausdorff space the topology induced by the forward map
alone makes the homeomorphisms a topological group. Inversion interchanges
the compact and open sets of a subbasic neighbourhood by taking complements.
These instances are scoped to avoid prescribing a topology on all spaces of
homeomorphisms.
-/
@[expose] public section
noncomputable section
namespace Kahler.HomeomorphTopology
open Set Topology

variable {X : Type*} [TopologicalSpace X]

scoped instance compactOpen : TopologicalSpace (X ≃ₜ X) :=
  .induced (fun f : X ≃ₜ X => f.toContinuousMap) inferInstance

theorem embedding : IsEmbedding (fun f : X ≃ₜ X => f.toContinuousMap) :=
  IsEmbedding.induced fun _ _ eq => Homeomorph.ext fun x => DFunLike.congr_fun eq x

scoped instance [T2Space X] : T2Space (X ≃ₜ X) :=
  (embedding (X := X)).t2Space

variable [CompactSpace X] [T2Space X]

scoped instance group : IsTopologicalGroup (X ≃ₜ X) where
  continuous_mul := by
    have c := (embedding (X := X)).continuous
    exact continuous_induced_rng.mpr ((c.comp continuous_fst).compCM (c.comp continuous_snd))
  continuous_inv := by
    refine continuous_induced_rng.mpr (ContinuousMap.continuous_compactOpen.mpr ?_)
    intro K hk U hu
    have eq : {f : X ≃ₜ X | MapsTo f.symm K U} = {f : X ≃ₜ X | MapsTo f Uᶜ Kᶜ} := by
      ext f
      constructor
      · intro h x hx he
        exact hx ((f.symm_apply_apply x) ▸ h he)
      · intro h x hx
        by_contra h'
        exact h h' ((f.apply_symm_apply x).symm ▸ hx)
    change IsOpen {f : X ≃ₜ X | MapsTo f.symm K U}
    rw [eq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hu.isClosed_compl.isCompact
      hk.isClosed.isOpen_compl).preimage (embedding (X := X)).continuous

scoped instance action : ContinuousSMul (X ≃ₜ X) X where
  continuous_smul := (show Continuous (fun z : C(X,X) × X => z.1 z.2) from continuous_eval).comp
    (((embedding (X := X)).continuous.comp continuous_fst).prodMk continuous_snd)

end Kahler.HomeomorphTopology
