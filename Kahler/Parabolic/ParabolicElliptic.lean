module

public import Kahler.Parabolic.ParabolicData
public import Kahler.SurjectionPath
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Elliptic bounds from a zero-initial parabolic estimate

Testing on a linear path preserves the parabolic constant. Compactness
then removes the lower-order term on the kernel of a normalization map.
Neither argument requires surjectivity of the evolution operator.
-/
@[expose] public section
namespace Kahler.Parabolic.Apriori
open Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι D : E →L[ℝ] F}

/-- Apply the estimate to the path from zero to an arbitrary spatial vector. -/
theorem elliptic (h : Apriori ι D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖v‖ ≤ C * (‖D v‖ + ‖ι v‖) := by
  obtain ⟨C,hC,est⟩ := h
  refine ⟨C,hC,fun v => ?_⟩
  have path : Solves ι D 1 0 (fun t => ι v - t • D v) (fun t => t • v) := by
    refine ⟨continuousOn_id.smul continuousOn_const,zero_smul ℝ v,
      continuousOn_const.sub (continuousOn_id.smul continuousOn_const),fun t _ => ?_⟩
    simp only [map_smul,add_sub_cancel]
    exact (show HasDerivAt (fun r : ℝ => r • ι v) (ι v) t by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (ι v)).hasDerivWithinAt
  have bound (t : ℝ) (ht : t ∈ Icc 0 1) : ‖ι v - t • D v‖ ≤ ‖D v‖ + ‖ι v‖ := by
    rw [norm_sub_rev]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) _
  simpa only [one_smul] using est _ _ path _ bound 1 (right_mem_Icc.mpr zero_le_one)

/-- A continuous normalization separating the kernel suffices. No
finite-dimensionality of its range or complement of its kernel is needed. -/
theorem elliptic_of_compact [CompleteSpace E] (h : Apriori ι D)
    (compact : IsCompactOperator ι) (p : E →L[ℝ] G)
    (ker : ∀ v, D v = 0 → p v = 0 → v = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ v, p v = 0 → ‖v‖ ≤ A * ‖D v‖ := by
  obtain ⟨C,hC,est⟩ := h.elliptic
  have inj : Function.Injective (D.prod p) := by
    intro v w eq
    apply sub_eq_zero.mp
    apply ker
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst eq)
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd eq)
  have bound (v : E) : ‖v‖ ≤ C * (‖D.prod p v‖ + ‖ι v‖) :=
    (est v).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (norm_fst_le (D.prod p v)) _) hC)
  obtain ⟨c,hc,lower⟩ := lower_bound_of_compact_estimate compact inj hC bound
  refine ⟨c⁻¹,inv_pos.mpr hc,fun v hv => (le_inv_mul_iff₀ hc).mpr ?_⟩
  have le : c * ‖v‖ ≤ max ‖D v‖ ‖p v‖ := lower v
  rwa [hv,norm_zero,max_eq_left (norm_nonneg _)] at le

end Kahler.Parabolic.Apriori
