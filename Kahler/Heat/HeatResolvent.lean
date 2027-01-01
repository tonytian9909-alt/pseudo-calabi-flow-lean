module

public import Kahler.Heat.HeatLaplace
public import Kahler.Heat.HeatEndpoint
public import Kahler.ShiftedFredholm

/-! # A resolvent and the Fredholm alternative from a finite heat interval

The interval has length one. An exponentially growing homogeneous solution
would violate the estimate at the terminal time. For surjectivity the same
strict gap gives a contracting boundary condition. Neither step requires a
semigroup on an infinite interval.
-/
@[expose] public section
noncomputable section
namespace Kahler.Parabolic.Heat
open Function Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι D : E →L[ℝ] F} {C k : ℝ} (h : Heat ι D 1 C)
include h

theorem injective_shift (hk : C < weight k 1) :
    Injective (k • ι - D : E →L[ℝ] F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have eq : k • ι v = D v := sub_eq_zero.mp hv
  have sol : Solves ι D 1 v 0 (fun t => weight k t • v) := by
    refine ⟨((weight_cont k).smul continuous_const).continuousOn, by simp [weight],
      continuousOn_const, ?_⟩
    intro t _
    have d := hasDerivAt_weight k t
    simp only [map_smul, Pi.zero_apply, add_zero, ← eq, smul_smul]
    exact (d.smul_const (ι v)).hasDerivWithinAt
  have est := h.schauder 1 one_pos le_rfl v _ _ sol 1 (right_mem_Icc.mpr zero_le_one)
    0 (fun _ _ => le_of_eq (norm_zero : ‖(0 : F)‖ = 0))
  rw [norm_smul, Real.norm_of_nonneg (weight_pos k 1).le, add_zero] at est
  by_contra ne
  exact (mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr ne)).not_ge est


variable [CompleteSpace E] [CompleteSpace F]

theorem bijective_shift (hk : C < weight k 1) :
    Bijective (k • ι - D : E →L[ℝ] F) := by
  refine ⟨h.injective_shift hk, fun f => ?_⟩
  obtain ⟨a,u,sol,endpt⟩ := h.endpoint hk f
  exact ⟨_, sol.laplace endpt⟩

/-- For compact domain inclusion any injective compact perturbation
of the spatial generator is onto. No bounds on the perturbation enter. -/
theorem bijective_of_compact {R : E →L[ℝ] F} (compact : IsCompactOperator ι)
    (lower : IsCompactOperator R) (inj : Injective (D + R : E →L[ℝ] F)) :
    Bijective (D + R : E →L[ℝ] F) := by
  have gap : C < weight C 1 := by
    rw [weight, mul_one]
    exact (lt_add_one C).trans_le (Real.add_one_le_exp C)
  have e : (C • ι + R) - (C • ι - D) = D + R := by abel
  rw [← e]
  apply Shifted.compact_difference (h.bijective_shift gap) ((compact.smul C).add lower)
  intro v hv
  apply inj
  rw [map_zero, ← e]
  exact sub_eq_zero.mpr hv.symm

end Kahler.Parabolic.Heat

