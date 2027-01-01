module

public import Kahler.HolderSpaces.LittleHolderCompact

/-! # Local Hölder quotients and the uniform remainder

Restrict normalized increments to a closed neighborhood of the diagonal.
On its complement division by the distance costs a fixed factor, so the
only extra term in the norm estimate is the compact uniform restriction.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little

def closePairs (X : Type*) [MetricSpace X] (δ : ℝ) : Set (X × X) :=
  {z | dist z.1 z.2 ≤ δ}

variable {X B : Type*} [MetricSpace X] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {β δ : ℝ}

instance [CompactSpace X] : CompactSpace ↥(closePairs X δ) :=
  isCompact_iff_compactSpace.mp
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).isCompact

def localIncrements (δ : ℝ) : Space β X B →L[ℝ] C(↥(closePairs X δ), B) :=
  (ContinuousMap.compCLM ℝ B ⟨Subtype.val,continuous_subtypeVal⟩).comp increments

theorem localIncrements_apply (u : Space β X B) (p : closePairs X δ) :
    localIncrements δ u p = quotient β (forget u) p.val := increments_apply _ _

variable [CompactSpace X]

theorem norm_localIncrements_le (u : Space β X B) {A : ℝ} (ha : 0 ≤ A)
    (bound : ∀ x y : X, dist x y ≤ δ → ‖ev x u - ev y u‖ ≤ dist x y ^ β * A) :
    ‖localIncrements δ u‖ ≤ A := by
  refine (ContinuousMap.norm_le _ ha).mpr ?_
  rintro ⟨⟨x,y⟩,h⟩
  rw [localIncrements_apply]
  by_cases e : x = y
  · subst y
    rwa [quotient_diag, norm_zero]
  rw [norm_quotient, div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr e) _), mul_comm]
  exact bound x y h

theorem norm_le_of_localIncrements (hb : 0 < β) (hd : 0 < δ)
    (u : Space β X B) {A : ℝ} (val : ‖forget u‖ ≤ A) (near : ‖localIncrements δ u‖ ≤ A) :
    ‖u‖ ≤ max 1 (2 / δ ^ β) * A := by
  have ha := (norm_nonneg _).trans val
  have le : A ≤ max 1 (2 / δ ^ β) * A := le_mul_of_one_le_left ha (le_max_left _ _)
  rw [norm_def]
  refine max_le (val.trans le) ((ContinuousMap.norm_le _ (ha.trans le)).mpr ?_)
  rintro ⟨x,y⟩
  by_cases h : dist x y ≤ δ
  · exact ((localIncrements δ u).norm_coe_le_norm ⟨(x,y),h⟩).trans (near.trans le)
  have d := le_of_not_ge h
  rw [increments_apply, norm_quotient]
  calc
    _ ≤ (2 * A) / δ ^ β := by
      refine div_le_div₀ (mul_nonneg (by norm_num) ha) ?_
        (Real.rpow_pos_of_pos hd _) (Real.rpow_le_rpow hd.le d hb.le)
      rw [two_mul]
      exact (_root_.norm_sub_le _ _).trans (add_le_add
        (((forget u).norm_coe_le_norm x).trans val) (((forget u).norm_coe_le_norm y).trans val))
    _ ≤ _ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha

theorem compact_forget [ProperSpace B] (hb : 0 < β) :
    IsCompactOperator (forget : Space β X B →L[ℝ] C(X,B)) :=
  (compact_weaken (X := X) (B := B) (half_pos hb) (half_lt_self hb)).clm_comp forget

end Kahler.Little
