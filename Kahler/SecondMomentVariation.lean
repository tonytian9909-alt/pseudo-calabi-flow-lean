module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Necessary conditions for an integral minimum

Only the difference quotients, not the derivatives away from the
origin, need to be dominated. This permits powers below one even
when a perturbation vanishes for arbitrarily small nonzero t.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter
open scoped Topology

private theorem second_minimum {F : ℝ → ℝ} {L Q : ℝ} (min : ∀ t, F 0 ≤ F t)
    (lim : Tendsto (fun t => (F t - F 0 - t*L) / t^2) (𝓝[≠] 0) (𝓝 Q)) :
    L = 0 ∧ 0 ≤ Q := by
  have d : HasDerivAt F L 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have at0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (at0.mul lim).add_const L
    rw [zero_mul,zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add,smul_eq_mul]
    field_simp
    ring
  have e := (show IsLocalMin F 0 from Eventually.of_forall min).hasDerivAt_eq_zero d
  refine ⟨e,ge_of_tendsto lim (Eventually.of_forall fun t => ?_)⟩
  simp only [e,mul_zero,sub_zero]
  exact div_nonneg (sub_nonneg.mpr (min t)) (sq_nonneg t)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An integral form of the second-order necessary condition. -/
theorem integral_second_minimum {F : ℝ → X → ℝ} {l q B : X → ℝ}
    (int : ∀ t, Integrable (F t) μ) (il : Integrable l μ) (ib : Integrable B μ)
    (small : ∀ t, (∫ x, F 0 x ∂μ) ≤ ∫ x, F t x ∂μ)
    (bound : ∀ t x, |F t x - F 0 x - t * l x| ≤ t^2 * B x)
    (lim : ∀ x, Tendsto (fun t => (F t x - F 0 x - t * l x) / t^2)
      (𝓝[≠] 0) (𝓝 (q x))) :
    (∫ x, l x ∂μ) = 0 ∧ 0 ≤ ∫ x, q x ∂μ := by
  let g t x := (F t x - F 0 x - t * l x) / t^2
  have ig (t : ℝ) : Integrable (g t) μ := (((int t).sub (int 0)).sub (il.const_mul t)).div_const _
  have h : Tendsto (fun t => ∫ x, g t x ∂μ) (𝓝[≠] 0) (𝓝 (∫ x, q x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun t => (ig t).1) ?_ ib (ae_of_all _ lim)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    refine ae_of_all _ fun x => ?_
    unfold g
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg t)]
    exact (div_le_iff₀' (sq_pos_of_ne_zero ht)).mpr (bound t x)
  refine second_minimum (F := fun t => ∫ x, F t x ∂μ) small (h.congr' (Eventually.of_forall fun t => ?_))
  unfold g
  have i : Integrable (fun x => F t x - F 0 x) μ := (int t).sub (int 0)
  rw [integral_div,integral_sub i (il.const_mul t),
    integral_sub (int t) (int 0),integral_const_mul]

end Kahler
