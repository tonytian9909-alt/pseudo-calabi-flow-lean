module

public import PCF.W1pEstimate.Modulus
public import Kahler.Mollification
import Mathlib.Tactic.Linarith

/-!
# Smooth approximation from a common modulus

Cheng–Tian, Corollary 4.5.

The geometric smoothing statement (4.27)–(4.30) is the input. The
continuous function v in Definition 4.3 can vary with the slice. Its
uniform norm is controlled by that of the original function plus δ.
This gives a single constant in (4.31), valid for all radii and slices.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static

variable {X : Type*} [PseudoMetricSpace X]

export Kahler (GeodesicMollifier)

namespace GeodesicMollifier
export Kahler.GeodesicMollifier (mk smooth d₁ d₂ radius radius_pos C nonneg mollify
  cost cost_pos from_approximant approximate)

variable (m : GeodesicMollifier X) {P : X → ℝ} {w : ℝ → ℝ} {δ : ℝ}

/-- On one compact slice no separate sup bound on P is needed. -/
theorem smooth_of_near [CompactSpace X] (hw : Modulus w) (hd : 0 < δ) (near : Near w δ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < m.radius →
      ∃ a : X → ℝ, m.smooth a ∧ Continuous a ∧ (∀ x, |P x - a x| < δ + w r) ∧
        (∀ x, m.d₁ a x < C / r) ∧ (∀ x, m.d₂ a x < C / r^2) := by
  obtain ⟨v, cv, hv, he⟩ := near
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn cv.continuousOn
  have hb : 0 ≤ max 0 D + δ := add_nonneg (le_max_left _ _) hd.le
  have hp (x : X) : |P x| ≤ max 0 D + δ := by
    have h := abs_sub_le (P x) (v x) 0
    rw [sub_zero, sub_zero] at h
    have hdx := hD x (Set.mem_univ _)
    rw [Real.norm_eq_abs] at hdx
    linarith only [h, hdx, he x, le_max_right (0 : ℝ) D]
  exact ⟨_, m.cost_pos hb hd, fun _ hr hr' =>
    m.approximate hw hd hb hp ⟨v, cv, hv, he⟩ hr hr'⟩

end GeodesicMollifier
end PCF.ContinuationEstimates.Static

-- Keep dot notation for the PCF corollary after moving the structure.
namespace Kahler.GeodesicMollifier
export PCF.ContinuationEstimates.Static.GeodesicMollifier (smooth_of_near)
end Kahler.GeodesicMollifier
