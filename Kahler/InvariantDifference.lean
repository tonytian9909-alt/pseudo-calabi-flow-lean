module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Invariance from a lower bound and invariant differences -/
@[expose] public section
namespace Kahler

/-- A group element translates all values of the energy by the same
constant. Comparing with the infimum forces that constant to vanish,
even when no minimizer exists. -/
theorem invariant_of_difference {G H : Type*} [Group G] [MulAction G H] {M : H → ℝ}
    (lower : ∃ b, ∀ x, b ≤ M x)
    (diff : ∀ g : G, ∀ x y : H, M (g • x) - M (g • y) = M x - M y)
    (g : G) (x : H) : M (g • x) = M x := by
  obtain ⟨b, hb⟩ := lower
  have bounded : BddBelow (Set.range M) := ⟨b, by rintro _ ⟨y, rfl⟩; exact hb y⟩
  have le (h : G) (z : H) : M z ≤ M (h • z) := by
    have bound : sInf (Set.range M) + (M z - M (h • z)) ≤ sInf (Set.range M) := by
      apply le_csInf ⟨M z, Set.mem_range_self z⟩
      rintro _ ⟨y, rfl⟩
      linarith only [diff h z y, csInf_le bounded (Set.mem_range_self (h • y))]
    linarith only [bound]
  exact le_antisymm (by simpa only [inv_smul_smul] using le g⁻¹ (g • x)) (le g x)

end Kahler
