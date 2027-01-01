module

public import Kahler.CoverAutomorphism
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen

/-! # Locality of class preservation on a connected holomorphic action

The pullback formula for a represented perturbation gives a subgroup
of the acting group. Once this subgroup contains a neighbourhood of
the identity, it is clopen. No path connectedness is required.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Filter
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {σ τ : M → M}

theorem preservesClass_id (b : a.Potential) : b.PreservesClass id :=
  ⟨b,0,fun _ => contDiffOn_const,b.represents_self,b.metricPull_id⟩

/-- The perturbation for the composite is the sum of the inner perturbation
and the pullback of the outer one. No normalization of these functions enters. -/
theorem PreservesClass.comp (p : b.PreservesClass σ) (q : b.PreservesClass τ)
    (hs : a.MapsHolomorphically σ) (ht : a.MapsHolomorphically τ) :
    b.PreservesClass (σ ∘ τ) := by
  obtain ⟨u,φ,s,r,h⟩ := p
  obtain ⟨v,ψ,t,l,k⟩ := q
  obtain ⟨w,m,n⟩ := k.exists_representative ht r
  exact ⟨w,ψ + φ ∘ τ,fun i => (t i).add (ht.regular le_rfl s i),l.add m,h.comp hs ht n⟩

theorem PreservesClass.symm {e : M ≃ M} (p : b.PreservesClass e)
    (d : a.ComplexDifferentiable e) (k : a.ComplexDifferentiable e.symm) :
    b.PreservesClass e.symm := by
  obtain ⟨u,φ,s,r,h⟩ := p
  have hol := k.mapsHolomorphically (e := e.symm) d
  obtain ⟨v,q,t⟩ := (h.symm d k).exists_representative hol r.symm
  have neg : a.SmoothScalar (-φ) := fun i => (s i).neg
  exact ⟨v,(-φ) ∘ e.symm,hol.regular le_rfl neg,q,t⟩

section Group
variable {G : Type*} [Group G] [MulAction G M] (b : a.Potential)

/-- The stabilizer of the class in a holomorphic action. -/
def classStabilizer (d : ∀ g : G, a.ComplexDifferentiable (fun x => g • x)) : Subgroup G where
  carrier := {g | b.PreservesClass (fun x => g • x)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq,one_smul]
    exact b.preservesClass_id
  inv_mem' {g} p := PreservesClass.symm (e := MulAction.toPerm g) p (d g) (d g⁻¹)
  mul_mem' {g k} p q := by
    have hol (u : G) : a.MapsHolomorphically (fun x => u • x) :=
      (d u).mapsHolomorphically (e := MulAction.toPerm u) (d u⁻¹)
    simp only [Set.mem_ofPred_eq,mul_smul]
    exact PreservesClass.comp p q (hol g) (hol k)

variable [TopologicalSpace G] [SeparatelyContinuousMul G]
  (d : ∀ g : G, a.ComplexDifferentiable (fun x => g • x))

include d
theorem preservesClass_of_mem_component
    (near : ∀ᶠ g : G in 𝓝 1, b.PreservesClass (fun x => g • x))
    {g : G} (hg : g ∈ connectedComponent (1 : G)) :
    b.PreservesClass (fun x => g • x) := by
  let H := b.classStabilizer d
  have op := H.isOpen_of_mem_nhds (g := 1) near
  have cl : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen op,op⟩
  exact cl.connectedComponent_subset H.one_mem hg

theorem ClassAction.of_nhds [PreconnectedSpace G]
    (near : ∀ᶠ g : G in 𝓝 1, b.PreservesClass (fun x => g • x)) :
    b.ClassAction G :=
  ⟨d,fun g => b.preservesClass_of_mem_component d near (by simp)⟩

end Group

variable [CompactSpace M] [T2Space M]

theorem aut₀_preserves_of_nhds
    (near : ∀ᶠ g : a.Aut₀ in 𝓝 1, b.PreservesClass (fun x => g • x)) :
    ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) :=
  (ClassAction.of_nhds b a.aut₀_complex near).preserves

end Kahler.ComplexCover.Potential
