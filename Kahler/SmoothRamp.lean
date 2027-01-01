module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! # A smooth cutoff profile with room for approximation on both sides -/
@[expose] public section
namespace Kahler
open Real Filter Set
open scoped Topology

private theorem transition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |deriv smoothTransition x| ≤ M := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨C,cap⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_deriv le_rfl).continuousOn
  have pos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max C 1,pos,fun x => ?_⟩
  rcases lt_or_ge x 0 with hx|hx
  · have eq : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds hx).mono fun _ hy => smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [eq.deriv_eq,deriv_const,abs_zero]
    exact pos.le
  rcases lt_or_ge 1 x with hy|hy
  · have eq : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds hy).mono fun _ hz => smoothTransition.one_of_one_le (le_of_lt hz)
    rw [eq.deriv_eq,deriv_const,abs_zero]
    exact pos.le
  simpa only [Real.norm_eq_abs] using (cap x ⟨hx,hy⟩).trans (le_max_left C 1)

/-- The transition occupies only the middle half of the interval. The same
constant works for all positions and widths of the interval. -/
theorem smooth_ramp :
    ∃ D : ℝ, 0 < D ∧ ∀ d e : ℝ, d < e → ∃ H : ℝ → ℝ, ContDiff ℝ 2 H ∧
      (∀ x, x ≤ d + (e-d)/4 → H x = 1) ∧ (∀ x, e - (e-d)/4 ≤ x → H x = 0) ∧
      (∀ x, H x ∈ Icc (0:ℝ) 1) ∧ ∀ x y, |fderiv ℝ H x y| ≤ D / (e-d) * |y| := by
  obtain ⟨M,hM,bound⟩ := transition_deriv_bound
  refine ⟨M*2,mul_pos hM zero_lt_two,fun d e h => ?_⟩
  have gap := sub_pos.mpr h
  let a (x : ℝ) := 2 * (e - (e-d)/4 - x) / (e-d)
  have hs : ContDiff ℝ 2 smoothTransition := smoothTransition.contDiff
  have ha : ContDiff ℝ 2 a :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _
  refine ⟨smoothTransition ∘ a,hs.comp ha,fun x hx => ?_,fun x hx => ?_,
    fun x => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,fun x y => ?_⟩
  · exact smoothTransition.one_of_one_le ((one_le_div gap).2 (by linarith only [hx]))
  · exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr hx)) gap.le)
  · have da : HasDerivAt a (2 * (-1) / (e-d)) x :=
      (((hasDerivAt_id' x).const_sub (e - (e-d)/4)).const_mul 2).div_const _
    have deriv := ((hs.differentiable (by norm_num) (a x)).hasDerivAt.comp x da).deriv
    rw [fderiv_eq_smul_deriv,smul_eq_mul,deriv,abs_mul,mul_comm |y|,abs_mul,
      abs_div,abs_of_pos gap,abs_mul,abs_neg,abs_one,mul_one,abs_of_pos (zero_lt_two : (0:ℝ) < 2),
      ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound _) zero_le_two) gap.le)
      (abs_nonneg _)

end Kahler
