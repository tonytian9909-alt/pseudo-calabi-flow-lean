module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Real.Sqrt

/-! # Coercivity and boundedness of a positive real bilinear form -/
@[expose] public section
namespace Kahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (pos : ∀ v : E, v ≠ 0 → 0 < B v v)

include pos

/-- Positivity on the unit sphere gives a uniform lower bound. Symmetry of
the form is unnecessary, and the sphere may be empty in dimension zero. -/
theorem isCoercive_of_positive_form : IsCoercive B := by
  have cont : Continuous (fun v => B v v) := B.continuous.clm_apply continuous_id
  have hp : ∀ v ∈ Metric.sphere (0 : E) 1, 0 < B v v := fun v hv =>
    pos v (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero))
  obtain ⟨c, hc, lower⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' cont.continuousOn hp
  refine ⟨c, hc, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have h := norm_pos_iff.mpr hv
  have bound := lower (‖v‖⁻¹ • v)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv))
  rw [map_smul B] at bound
  change c ≤ ‖v‖⁻¹ * B v (‖v‖⁻¹ • v) at bound
  rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ h, le_inv_mul_iff₀ h] at bound
  rwa [mul_comm ‖v‖ c, mul_comm ‖v‖] at bound

/-- The open unit sublevel of a positive form is von Neumann bounded. -/
theorem isVonNBounded_of_positive_form : Bornology.IsVonNBounded ℝ {v : E | B v v < 1} := by
  obtain ⟨c, hc, lower⟩ := isCoercive_of_positive_form B pos
  refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨Real.sqrt (c⁻¹), fun v hv => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [← mul_one c⁻¹, le_inv_mul_iff₀ hc, sq, ← mul_assoc]
  exact (lower v).trans (le_of_lt hv)

end Kahler
