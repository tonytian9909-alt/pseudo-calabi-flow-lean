module

public import Kahler.RechartAut
public import Kahler.RechartPull

/-! # Class preservation is intrinsic to the action on the base -/
@[expose] public section
namespace Kahler.ComplexCover.Rechart
variable {ι κ J M : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {a : ComplexCover ι κ M} (r : a.Rechart J) (b : a.Potential)

theorem aut₀_preserves_iff :
    (∀ g : r.atlas.Aut₀, (r.pull b).PreservesClass (fun x => g • x)) ↔
      ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) := by
  rw [r.aut₀Equiv.surjective.forall]
  apply forall_congr'
  intro g
  simp only [r.aut₀Equiv_smul]
  exact r.preservesClass_iff ((a.aut₀_complex g).mapsHolomorphically
    (e := MulAction.toPerm g) (a.aut₀_complex g⁻¹))

end Kahler.ComplexCover.Rechart
