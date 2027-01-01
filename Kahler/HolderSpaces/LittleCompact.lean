module

public import Kahler.HolderSpaces.LittleRealization
public import Kahler.HolderSpaces.LittleHolderCompact
import Kahler.CompactLipschitz

/-! # Compactness into a lower Hölder space

Uniform boundedness supplies a common Lipschitz constant on the unit
ball. A positive exponent gap upgrades uniform compactness.
-/
@[expose] public section
namespace Kahler.Little
open Metric Set
open scoped NNReal

variable {X B E F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [ProperSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {β : ℝ}

theorem compact_of_lipschitz (hb : 0 < β) (lt : β < 1) (T : E →L[ℝ] Space β X B)
    (reg : ∀ v, ∃ K, LipschitzWith K (forget (T v))) : IsCompactOperator T := by
  obtain ⟨K,h⟩ := uniform_lipschitz (forget.comp T) reg
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    ⟨closedBall 0 1, closedBall_mem_nhds _ zero_lt_one, _,
      compact_holder hb lt (max (K : ℝ) ‖T‖), ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have small := mem_closedBall_zero_iff.mp hv
  constructor
  · intro x y
    rw [← dist_eq_norm, Real.rpow_one]
    exact ((h v small).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro x
    exact (norm_ev_le (T v) x).trans ((T.le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) small).trans (le_max_right _ _)))

theorem Realization.compact [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : Realization X F) (ι : E →L[ℝ] F)
    (reg : ∀ v, ∃ K, LipschitzWith K (fun x => r.ev x (ι v))) : IsCompactOperator ι := by
  have h := compact_of_lipschitz r.pos r.lt (r.equiv.toContinuousLinearMap.comp ι) reg
  have hc := h.clm_comp r.equiv.symm.toContinuousLinearMap
  change IsCompactOperator (fun v => r.equiv.symm (r.equiv (ι v))) at hc
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc

end Kahler.Little
