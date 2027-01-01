module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! # An approximate maximum without a regularity hypothesis -/
@[expose] public section
namespace Kahler

/-- Useful for products involving volumes of open balls even when
the spheres are not known to have measure zero. -/
theorem exists_half_sup {X : Type*} (f : X → ℝ) (bdd : BddAbove (Set.range f))
    {z : X} (hz : 0 < f z) :
    ∃ x, 0 < f x ∧ ∀ y, f y ≤ 2 * f x := by
  have up (y) := le_csSup bdd (Set.mem_range_self (f := f) y)
  have pos := hz.trans_le (up z)
  obtain ⟨_,⟨x,rfl⟩,large⟩ := exists_lt_of_lt_csSup
    (show (Set.range f).Nonempty from ⟨_,z,rfl⟩) (half_lt_self pos)
  exact ⟨x,(half_pos pos).trans large,fun y => by linarith only [large,up y]⟩

end Kahler
