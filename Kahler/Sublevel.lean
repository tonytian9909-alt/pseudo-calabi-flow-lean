module

public import Kahler.Centering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An L² bound from a sublevel set of positive mass

For a nonnegative function u let m be its mean. If the variance is at most
K m and u ≤ R on a set of mass α, then either m ≤ 2R or the variance
is at least α m² / 4. Only a probability measure is used.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K R α : ℝ} {u : X → ℝ}

def meanBound (K R α : ℝ) := max (2*R) (4*K/α)
def secondBound (K R α : ℝ) := K * meanBound K R α + meanBound K R α ^ 2

theorem mean_le_of_sublevel (cu : Continuous u) (hu : ∀ x, 0 ≤ u x) (ha : 0 < α)
    (mass : α ≤ μ.real {x | u x ≤ R})
    (h : (∫ x, (u x - ∫ y, u y ∂μ)^2 ∂μ) ≤ K * ∫ y, u y ∂μ) :
    (∫ x, u x ∂μ) ≤ meanBound K R α := by
  let m := ∫ x, u x ∂μ
  let s := {x | u x ≤ R}
  have hn : 0 ≤ m := integral_nonneg hu
  rcases le_or_gt m (2*R) with low | high
  · exact low.trans (le_max_left _ _)
  rcases hn.eq_or_lt with h0 | hm
  · have h₀ : 0 ≤ R := by
      by_contra! hr
      have he : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hr.not_ge ((hu x).trans hx)
      change α ≤ μ.real s at mass
      rw [he, measureReal_empty] at mass
      exact ha.not_ge mass
    linarith
  have hi : Integrable (fun x => (u x - m)^2) μ :=
    ((cu.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl := setIntegral_mono_on (integrable_const (μ := μ) ((m/2)^2)).integrableOn
    hi.integrableOn (show MeasurableSet s from measurableSet_le cu.measurable measurable_const)
    (fun x hx => by
      have hr : u x ≤ R := hx
      rw [← neg_sq (u x - m)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
  rw [setIntegral_const, smul_eq_mul] at hl
  have hh : α*(m/2)^2 ≤ K*m :=
    (mul_le_mul_of_nonneg_right mass (sq_nonneg _)).trans (hl.trans
      ((setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans h))
  refine le_trans ?_ (le_max_right _ _)
  change m ≤ 4*K/α
  rw [le_div_iff₀ ha]
  exact le_of_mul_le_mul_right (by linarith only [hh]) hm

theorem second_le_of_sublevel (cu : Continuous u) (hu : ∀ x, 0 ≤ u x)
    (ha : 0 < α) (hk : 0 ≤ K) (mass : α ≤ μ.real {x | u x ≤ R})
    (h : (∫ x, (u x - ∫ y, u y ∂μ)^2 ∂μ) ≤ K * ∫ y, u y ∂μ) :
    moment μ 2 u ≤ secondBound K R α := by
  have hm := mean_le_of_sublevel cu hu ha mass h
  rw [shifted_square cu] at h
  simp only [moment, Real.rpow_two, secondBound]
  linarith only [h, mul_le_mul_of_nonneg_left hm hk, pow_le_pow_left₀ (integral_nonneg hu) hm 2]

/-- The pointwise distance to a probability mean never exceeds the oscillation. -/
theorem deviation_le_oscillation (cu : Continuous u)
    (osc : ∀ x y, |u x - u y| ≤ R) (x : X) :
    |u x - ∫ y, u y ∂μ| ≤ R := by
  have hi := cu.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  exact deviation_le_oscillation_of_integrable hi osc x

end Kahler
