module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Comparing tensor components in a frame with the operator norm

The square sum in an orthonormal frame is the Hilbert–Schmidt norm.
For its upper bound it suffices to assume that each vector has unit
length. Compactness makes the comparison uniform over all such choices,
without requiring a continuous choice of frame.
-/

@[expose] public section
noncomputable section
namespace Kahler.Covariant
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d m : ℕ}

/-- Euclidean norm of the component array, with one entry in degree zero. -/
def frameNorm (T : E [×m]→L[ℝ] ℝ) (e : Fin d → E) : ℝ :=
  Real.sqrt (∑ p : Fin m → Fin d, (T (e ∘ p)) ^ 2)

theorem frameNorm_le (T : E [×m]→L[ℝ] ℝ) {e : Fin d → E} {L : ℝ}
    (hL : 0 ≤ L) (he : ∀ i, ‖e i‖ ≤ L) :
    frameNorm T e ≤ Real.sqrt (Fintype.card (Fin m → Fin d)) * L ^ m * ‖T‖ := by
  have pos := mul_nonneg (norm_nonneg T) (pow_nonneg hL m)
  calc
    frameNorm T e ≤ Real.sqrt (∑ _p : Fin m → Fin d, (‖T‖ * L ^ m) ^ 2) := by
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun p _ => ?_
      have h : ‖e ∘ p‖ ≤ L := (pi_norm_le_iff_of_nonneg hL).mpr fun i => he (p i)
      rw [sq_le_sq, abs_of_nonneg pos, ← Real.norm_eq_abs]
      exact T.le_opNorm_mul_pow_of_le h
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq pos, mul_comm ‖T‖, mul_assoc]

variable [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
  {K : Set X} {B : X → E →L[ℝ] E →L[ℝ] ℝ}

/-- A compact family of positive forms controls the coordinate norm of
every unit vector. Neither the compact set nor the sphere need be nonempty. -/
theorem uniform_unit_bound (hK : IsCompact K) (reg : ContinuousOn B K)
    (pos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ v : E, B x v v = 1 → ‖v‖ ≤ L := by
  let D := K ×ˢ sphere (0 : E) 1
  have cont : ContinuousOn (fun p : X × E => B p.1 p.2 p.2) D :=
    ((reg.comp continuousOn_fst (show MapsTo Prod.fst D K from fun _ h => h.1)).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  have positive : ∀ p ∈ D, 0 < B p.1 p.2 p.2 := fun p h =>
    pos p.1 h.1 p.2 (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp h.2).trans_ne one_ne_zero))
  obtain ⟨c,hc,lower⟩ := (hK.prod (isCompact_sphere _ _)).exists_forall_le' cont positive
  refine ⟨Real.sqrt (c⁻¹), Real.sqrt_pos.mpr (inv_pos.mpr hc), fun x hx v hv => ?_⟩
  by_cases h : v = 0
  · simpa only [h, norm_zero] using Real.sqrt_nonneg c⁻¹
  have hn := norm_pos_iff.mpr h
  have le : c ≤ B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
    lower (x, ‖v‖⁻¹ • v)
      ⟨hx, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) h)⟩
  rw [map_smul (B x)] at le
  change c ≤ ‖v‖⁻¹ * B x v (‖v‖⁻¹ • v) at le
  rw [map_smul, smul_eq_mul, hv, mul_one, ← mul_inv, ← sq] at le
  exact Real.le_sqrt_of_sq_le ((le_inv_comm₀ hc (sq_pos_of_pos hn)).mp le)

/-- The constant is fixed before choosing a point, frame or tensor.
Taking the maximum with one also covers an empty component array. -/
theorem uniform_frameNorm_bound (d m : ℕ) (hK : IsCompact K) (reg : ContinuousOn B K)
    (pos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ e : Fin d → E, (∀ i, B x (e i) (e i) = 1) →
      ∀ T : E [×m]→L[ℝ] ℝ, frameNorm T e ≤ C * ‖T‖ := by
  obtain ⟨L,hL,le⟩ := uniform_unit_bound hK reg pos
  refine ⟨max 1 (Real.sqrt (Fintype.card (Fin m → Fin d)) * L ^ m),
    zero_lt_one.trans_le (le_max_left _ _), fun x hx e he T => ?_⟩
  exact (frameNorm_le T hL.le (fun i => le x hx (e i) (he i))).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Kahler.Covariant
