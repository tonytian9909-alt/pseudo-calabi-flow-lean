module

public import Kahler.EnergyCompletion
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Testing membership in the energy space

Boundedness of the pairing gives a Riesz representative in the energy
completion. Density of the operator range in the ambient Hilbert space
identifies the image of that representative with the prescribed vector.
-/
@[expose] public section
namespace Kahler.EnergyCore
open InnerProductSpace
open scoped RealInnerProductSpace

variable {Z H : Type*} [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (c : EnergyCore Z H)

theorem pairing_inclusion_le (v : c.Space) (ξ : Z) :
    |⟪c.D ξ, c.inclusion v⟫| ≤ ‖v‖ * ‖c.ofTest ξ‖ := by
  rw [← c.pairing_ofTest,real_inner_comm v]
  exact abs_real_inner_le_norm _ _

/-- A test bound with constant C gives an energy representative with
norm at most C. No loss occurs in either direction. -/
theorem exists_inclusion_norm_le_iff (dense : DenseRange c.D) (u : H)
    {C : ℝ} (hc : 0 ≤ C) :
    (∃ v : c.Space, c.inclusion v = u ∧ ‖v‖ ≤ C) ↔
      ∀ ξ : Z, |⟪c.D ξ, u⟫| ≤ C * ‖c.ofTest ξ‖ := by
  constructor
  · rintro ⟨v,rfl,hv⟩ ξ
    exact (c.pairing_inclusion_le v ξ).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  · intro bound
    let f := (innerSL ℝ u).toLinearMap.comp c.D
    have cap (ξ : Z) : ‖f ξ‖ ≤ C * ‖c.ofTest ξ‖ := by
      change ‖⟪u, c.D ξ⟫‖ ≤ _
      rw [Real.norm_eq_abs,real_inner_comm (c.D ξ)]
      exact bound ξ
    let F := f.extendOfNorm c.ofTest
    let v := (toDual ℝ c.Space).symm F
    refine ⟨v,dense.eq_of_inner_right ℝ ?_,?_⟩
    · intro ξ
      have repr : ⟪v, c.ofTest ξ⟫ = F (c.ofTest ξ) := toDual_symm_apply
      rw [← c.pairing_ofTest,real_inner_comm v,repr,real_inner_comm u]
      exact LinearMap.extendOfNorm_eq c.denseRange_ofTest ⟨C,cap⟩ ξ
    · exact ((toDual ℝ c.Space).symm.norm_map F).trans_le
        (LinearMap.opNorm_extendOfNorm_le c.denseRange_ofTest hc cap)

theorem mem_range_iff (dense : DenseRange c.D) (u : H) :
    u ∈ Set.range c.inclusion ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Z, |⟪c.D ξ, u⟫| ≤ C * ‖c.ofTest ξ‖ := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨‖v‖,norm_nonneg _,c.pairing_inclusion_le v⟩
  · rintro ⟨C,hc,cap⟩
    obtain ⟨v,eq,_⟩ := (c.exists_inclusion_norm_le_iff dense u hc).mpr cap
    exact ⟨v,eq⟩

end Kahler.EnergyCore
