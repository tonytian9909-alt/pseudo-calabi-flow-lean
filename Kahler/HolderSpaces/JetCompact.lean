module

public import Kahler.HolderSpaces.JetCover
public import Kahler.HolderSpaces.LittleHolderCompact
import Kahler.CompactProduct

/-! # Compact loss of Hölder exponent for jets and global scalar fields

Lowering the exponent preserves the underlying continuous maps. Thus the
two differentiability identities and the chart compatibility identities
hold unchanged. Their closed graphs also preserve compactness.
-/
@[expose] public section
noncomputable section
namespace Kahler

namespace Little.Jet
variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {K : Set W} [CompactSpace ↥K]
  {α β : ℝ} (hb : 0 < β) (gap : β < α)

/-- Lower the three exponents before restricting to the derivative graph. -/
def weakenFields : Jet α K B →ₗ[ℝ] JetFields β K B :=
  ((Little.weaken hb gap).comp value.toLinearMap).prod
    (((Little.weaken hb gap).comp first.toLinearMap).prod
      ((Little.weaken hb gap).comp second.toLinearMap))

omit [CompactSpace ↥K] in
theorem mem_of_fields {p : JetFields β K B} (u : Jet α K B)
    (h : forget p.1 = forget (value u))
    (h₁ : forget p.2.1 = forget (first u))
    (h₂ : forget p.2.2 = forget (second u)) : p ∈ jetGraph β K B := by
  change HasInteriorDeriv K (forget p.1) (forget p.2.1) ∧
    HasInteriorDeriv K (forget p.2.1) (forget p.2.2)
  rw [h, h₁, h₂]
  exact ⟨u.deriv_value, u.deriv_first⟩

theorem weakenFields_mem (u : Jet α K B) :
    weakenFields hb gap u ∈ jetGraph β K B :=
  mem_of_fields u (Little.forget_weaken hb gap (value u))
    (Little.forget_weaken hb gap (first u)) (Little.forget_weaken hb gap (second u))

def weaken : Jet α K B →ₗ[ℝ] Jet β K B :=
  (weakenFields hb gap).codRestrict _ (weakenFields_mem hb gap)

@[simp] theorem ev_weaken (u : Jet α K B) (x : K) :
    ev x (weaken hb gap u) = ev x u := rfl

theorem compact_weaken [FiniteDimensional ℝ W] [FiniteDimensional ℝ B] :
    IsCompactOperator (weaken (K := K) (B := B) hb gap) := by
  let := FiniteDimensional.proper ℝ B
  let := FiniteDimensional.proper ℝ (W →L[ℝ] B)
  let := FiniteDimensional.proper ℝ (W →L[ℝ] W →L[ℝ] B)
  have h : IsCompactOperator (fun u : Jet α K B => (weaken hb gap u).val) :=
    compactOperator_pair ((Little.compact_weaken hb gap).comp_clm value)
      (compactOperator_pair ((Little.compact_weaken hb gap).comp_clm first)
        ((Little.compact_weaken hb gap).comp_clm second))
  exact h.codRestrict (fun u => (weaken hb gap u).property) (closed β K B)

end Little.Jet

namespace ComplexCover.Partition
open Little
variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover ι κ X} (w : a.Partition) {α β : ℝ} (hb : 0 < β) (gap : β < α)

def weaken : w.Strong α →ₗ[ℝ] w.Strong β :=
  LinearMap.codRestrict (w.strongGraph β)
    (((Little.weaken hb gap).comp (w.inclusion α).toLinearMap).prod
      (LinearMap.pi fun i => (Jet.weaken hb gap).comp (w.pieceJet α i).toLinearMap))
    (fun u => u.property)

@[simp] theorem ev_weaken (u : w.Strong α) (x : X) :
    ev x (w.inclusion β (w.weaken hb gap u)) = ev x (w.inclusion α u) := rfl

theorem compact_weaken : IsCompactOperator (w.weaken hb gap) := by
  have jets (i : κ) : IsCompactOperator (fun u : w.Strong α =>
      Jet.weaken hb gap (w.pieceJet α i u)) :=
    (Jet.compact_weaken hb gap).comp_clm (w.pieceJet α i)
  have h : IsCompactOperator (fun u : w.Strong α => (w.weaken hb gap u).val) :=
    compactOperator_pair ((Little.compact_weaken hb gap).comp_clm (w.inclusion α))
      (compactOperator_pi jets)
  exact h.codRestrict (fun u => (w.weaken hb gap u).property) (w.strongGraph_closed β)

end ComplexCover.Partition
end Kahler
