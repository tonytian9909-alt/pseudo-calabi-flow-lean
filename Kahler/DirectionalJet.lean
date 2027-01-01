module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Finite directions controlling every derivative order

A half-net in the closed unit ball suffices for testing an operator norm
with loss two. Use it on the last slot of a derivative. Neither the net
nor the loss depends on the order, the function, or the point.
-/
@[expose] public section
namespace Kahler
open Metric Set

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One finite set controls the norm of each continuous linear map.
Using the ball instead of the sphere also covers the zero space. -/
theorem exists_operator_directions :
    ∃ s : Finset E, (∀ v ∈ s, ‖v‖ ≤ 1) ∧
      ∀ L : E →L[ℝ] F, ∃ v ∈ s, ‖L‖ ≤ 2 * ‖L v‖ := by
  obtain ⟨t,sub,finite,cover⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls
    (half_pos zero_lt_one)
  let s := finite.toFinset
  have near (x : E) (hx : ‖x‖ ≤ 1) : ∃ v ∈ s, ‖x - v‖ ≤ 1 / 2 := by
    obtain ⟨v,hv,dist⟩ := mem_iUnion₂.mp (cover (mem_closedBall_zero_iff.mpr hx))
    exact ⟨v,finite.mem_toFinset.mpr hv,by rw [← dist_eq_norm]; exact (mem_ball.mp dist).le⟩
  obtain ⟨z,hz,_⟩ := near 0 (by simp)
  refine ⟨s,fun v hv => mem_closedBall_zero_iff.mp (sub (finite.mem_toFinset.mp hv)),fun L => ?_⟩
  obtain ⟨v,hv,largest⟩ := s.exists_max_image (fun w => ‖L w‖) ⟨z,hz⟩
  have bound : ‖L‖ ≤ ‖L‖ * (1 / 2) + ‖L v‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm
      (add_nonneg (mul_nonneg (norm_nonneg _) (half_pos zero_lt_one).le) (norm_nonneg _)) ?_
    intro x hx
    obtain ⟨w,hw,small⟩ := near x hx.le
    calc
      ‖L x‖ = ‖L (x - w) + L w‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖L (x - w)‖ + ‖L w‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left small (norm_nonneg _))) (largest w hw)
  exact ⟨v,hv,by linarith only [bound]⟩

/-- The same directions and the same factor two work for every order.
The maximizing direction can depend on the function, point and order. -/
theorem exists_directional_bounds :
    ∃ s : Finset E, (∀ v ∈ s, ‖v‖ ≤ 1) ∧ ∀ (j : ℕ) (f : E → F) (y : E),
      ContDiffAt ℝ (j + 1) f y → ∃ v ∈ s,
        ‖iteratedFDeriv ℝ (j + 1) f y‖ ≤
          2 * ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ f z v) y‖ := by
  obtain ⟨s,unit,norming⟩ := exists_operator_directions E F
  obtain ⟨z,hz,_⟩ := norming 0
  refine ⟨s,unit,fun j f y reg => ?_⟩
  let D (v : E) := iteratedFDeriv ℝ j (fun z => fderiv ℝ f z v) y
  obtain ⟨v,hv,largest⟩ := s.exists_max_image (fun w => ‖D w‖) ⟨z,hz⟩
  refine ⟨v,hv,?_⟩
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg zero_le_two (norm_nonneg _))
    fun m => ?_
  obtain ⟨w,hw,bound⟩ := norming (iteratedFDeriv ℝ j (fderiv ℝ f) y m)
  refine bound.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F w
  have eq : D w = L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ f) y) :=
    L.iteratedFDeriv_comp_left reg.fderiv_right_succ le_rfl
  have cap := ContinuousMultilinearMap.le_of_opNorm_le (largest w hw) m
  rw [eq] at cap
  exact cap

end Kahler
