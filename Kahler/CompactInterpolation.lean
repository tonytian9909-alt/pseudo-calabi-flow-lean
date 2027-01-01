module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt

/-! # Compactness at the interpolation exponent one half

A bound on the product of the outer norms gives precompactness in
the intermediate space. Homogeneity yields a norm inequality, while
compactness identifies limits of approximations in the weaker norm.
-/
@[expose] public section
namespace Kahler
open Function Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def CompactInterpolation (ι : E →L[ℝ] F) (S : F →L[ℝ] G) : Prop :=
  ∀ B : ℝ, ∃ K : Set F, IsCompact K ∧ ∀ v, ‖S (ι v)‖ * ‖v‖ ≤ B → ι v ∈ K

variable {ι : E →L[ℝ] F} {S : F →L[ℝ] G}

theorem CompactInterpolation.sq_bound (compact : CompactInterpolation ι S) (inj : Injective S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖ι v‖ ^ 2 ≤ K * (‖S (ι v)‖ * ‖v‖) := by
  obtain ⟨K,hK,mem⟩ := compact 1
  obtain ⟨M,cap⟩ := hK.isBounded.exists_norm_le
  refine ⟨M ^ 2, sq_nonneg M, fun v => ?_⟩
  by_cases h : ι v = 0
  · simp [h]
  have hp : 0 < ‖S (ι v)‖ * ‖v‖ := mul_pos
    (norm_pos_iff.mpr fun e => h (inj (e.trans (map_zero S).symm)))
    (norm_pos_iff.mpr fun e => h (by rw [e, map_zero]))
  let r := Real.sqrt (‖S (ι v)‖ * ‖v‖)
  have hr : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hs : r ^ 2 = ‖S (ι v)‖ * ‖v‖ := Real.sq_sqrt hp.le
  have hm : ι (r⁻¹ • v) ∈ K := by
    apply mem
    rw [map_smul, map_smul, norm_smul, norm_smul, hr, mul_mul_mul_comm,
      ← sq, inv_pow, hs, inv_mul_cancel₀ hp.ne']
  have e := pow_le_pow_left₀ (norm_nonneg _) (cap _ hm) 2
  rw [map_smul, norm_smul, hr, mul_pow, inv_pow, hs, inv_mul_le_iff₀ hp, mul_comm] at e
  exact e

theorem CompactInterpolation.mem_closure (compact : CompactInterpolation ι S) (inj : Injective S)
    {A : Set F} {b : F} {B : ℝ}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ v, ι v + b ∈ A ∧ ‖S (ι v)‖ < ε ∧ ‖S (ι v)‖ * ‖v‖ ≤ B) :
    b ∈ closure A := by
  obtain ⟨K,hK,mem⟩ := compact B
  let U := K ∩ (fun z => z + b) ⁻¹' closure A
  have hu : IsCompact U :=
    hK.inter_right (isClosed_closure.preimage (continuous_id.add continuous_const))
  have hz : (0 : G) ∈ closure (S '' U) := by
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨v,ha,hs,hp⟩ := approx ε he
    exact ⟨S (ι v), ⟨ι v, ⟨mem v hp, subset_closure ha⟩, rfl⟩, by rwa [dist_zero_left]⟩
  rw [(hu.image S.continuous).isClosed.closure_eq] at hz
  obtain ⟨z,⟨_,hz⟩,eq⟩ := hz
  have : z = 0 := inj (eq.trans (map_zero S).symm)
  simpa only [mem_preimage, this, zero_add] using hz

end Kahler
