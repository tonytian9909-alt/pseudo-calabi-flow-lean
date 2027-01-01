module

public import Kahler.CoverBiholomorphicEquiv
public import Kahler.CoverPotentialPull
public import Kahler.SmoothPotential
import Mathlib.Algebra.Group.Action.End

/-! # Holomorphic group actions preserving a Kähler class

Class preservation is expressed by the existence of a smooth global
potential for each transformed reference form. No representative, gauge,
or action on the space of potentials is part of these data.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) (G : Type*) [Group G] [MulAction G M]

def PreservesClass (σ : M → M) : Prop :=
  ∃ (u : a.Potential) (φ : M → ℝ), a.SmoothScalar φ ∧ b.Represents u φ ∧ b.MetricPull u σ

structure ClassAction : Prop where
  complex : ∀ g : G, a.ComplexDifferentiable (fun x => g • x)
  preserves : ∀ g : G, b.PreservesClass (fun x => g • x)

namespace ClassAction
variable {G b} (d : b.ClassAction G)
include d

theorem hol (g : G) : a.MapsHolomorphically (fun x => g • x) :=
  (d.complex g).mapsHolomorphically (e := MulAction.toPerm g) (d.complex g⁻¹)

theorem lift (g : G) {u : a.Potential} {φ : M → ℝ} (rep : b.Represents u φ)
    (reg : a.SmoothScalar φ) :
    ∃ (v : a.Potential) (ψ : M → ℝ), a.SmoothScalar ψ ∧ b.Represents v ψ ∧
      u.MetricPull v (fun x => g • x) := by
  obtain ⟨b',η,s,r,p⟩ := d.preserves g
  obtain ⟨v,q,h⟩ := p.exists_representative (d.hol g) rep
  exact ⟨v,η + φ ∘ (fun x => g • x),fun i => (s i).add ((d.hol g).regular le_rfl reg i), r.add q,h⟩

end ClassAction
end Kahler.ComplexCover.Potential
