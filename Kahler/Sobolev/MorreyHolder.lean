module

public import Kahler.HolderSpaces.LittleHolder

/-! # Local Morrey control of a little Hölder norm

The near-field estimate need only hold up to a fixed radius. For larger
distances the uniform bound suffices, with cost twice the sup norm.
-/
@[expose] public section
namespace Kahler.Morrey
open Little

variable {X B : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {α γ δ S H : ℝ}

theorem norm_le_of_near (ha : 0 < α) (gap : α ≤ γ) (pos : 0 < δ) (small : δ ≤ 1)
    (hs : 0 ≤ S) (hh : 0 ≤ H) (u : Space α X B) (sup : ∀ x, ‖ev x u‖ ≤ S)
    (near : ∀ x y, dist x y ≤ δ → ‖ev x u - ev y u‖ ≤ H * dist x y ^ γ) :
    ‖u‖ ≤ max S (max H (2 * S / δ ^ α)) := by
  rw [norm_def]
  refine max_le_max ((ContinuousMap.norm_le _ hs).mpr sup)
    ((ContinuousMap.norm_le _ (hh.trans (le_max_left _ _))).mpr ?_)
  rintro ⟨x,y⟩
  rw [increments_apply]
  by_cases eq : x = y
  · subst y
    rw [quotient_diag, norm_zero]
    exact hh.trans (le_max_left _ _)
  rw [norm_quotient]
  change ‖ev x u - ev y u‖ / dist x y ^ α ≤ _
  rcases le_total (dist x y) δ with h | h
  · have hd := dist_pos.mpr eq
    refine le_max_of_le_left ((div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mpr ?_)
    exact (near x y h).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd (h.trans small) gap) hh)
  · refine le_max_of_le_right (div_le_div₀ (mul_nonneg zero_le_two hs) ?_
      (Real.rpow_pos_of_pos pos _) (Real.rpow_le_rpow pos.le h ha.le))
    rw [two_mul]
    exact (_root_.norm_sub_le _ _).trans (add_le_add (sup x) (sup y))

end Kahler.Morrey
