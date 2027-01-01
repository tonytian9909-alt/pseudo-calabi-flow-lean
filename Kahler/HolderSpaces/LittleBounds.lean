module

public import Kahler.HolderSpaces.LittleHolder

/-! # Recovering the little Hölder norm from pointwise bounds

Membership is imposed separately. The quotient vanishes on the
diagonal even for a one-point space.
-/
@[expose] public section
namespace Kahler.Little

variable {X B : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {β C : ℝ}

theorem norm_le_iff_bounds (u : Space β X B) (hc : 0 ≤ C) :
    ‖u‖ ≤ C ↔ (∀ x, ‖ev x u‖ ≤ C) ∧ ∀ x y, ‖ev x u - ev y u‖ ≤ C * dist x y ^ β := by
  constructor
  · intro h
    refine ⟨fun x => (norm_ev_le u x).trans h,fun x y => ?_⟩
    rw [mul_comm]
    exact (norm_sub_le u x y).trans (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg dist_nonneg _))
  · rintro ⟨size,diff⟩
    rw [norm_def,max_le_iff,ContinuousMap.norm_le _ hc,ContinuousMap.norm_le _ hc]
    refine ⟨size,?_⟩
    rintro ⟨x,y⟩
    rw [increments_apply]
    by_cases e : x = y
    · subst y
      rwa [quotient_diag,norm_zero]
    rw [norm_quotient,div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr e) _)]
    exact diff x y

end Kahler.Little
