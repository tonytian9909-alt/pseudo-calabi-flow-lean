module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Comparison and signs on compact probability backgrounds -/

@[expose] public section
noncomputable section
namespace PCF.Estimates
open MeasureTheory Set
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The total integral is zero on nonintegrable functions by mathlib convention. -/
theorem integral_center (u : X → ℝ) :
    (∫ x, u x - (∫ y, u y ∂μ) ∂μ) = 0 := by
  by_cases hu : Integrable u μ
  · rw [integral_sub hu (integrable_const _)]
    simp
  · simp [integral_undef hu]

theorem compact_comparison (f g k : X → ℝ) (a b c : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    (h : ∀ x, a * f x + b * g x ≤ c * k x) :
    a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) ≤ c * (∫ x, k x ∂μ) := by
  have hi {v : X → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ := (hi hf).const_mul a
  have h₂ := (hi hg).const_mul b
  have cmp := integral_mono (h₁.add h₂) ((hi hk).const_mul c) h
  simp only [Pi.add_apply] at cmp
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul] at cmp
  exact cmp

variable [Nonempty X]

/-- No full support assumption is needed for strictly positive continuous functions. -/
theorem compact_integral_pos {v : X → ℝ} (hc : Continuous v) (hp : ∀ x, 0 < v x) :
    0 < ∫ x, v x ∂μ := by
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hi : Integrable v μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (v p)) hi (fun x => hmin (mem_univ x))
  exact (hp p).trans_le (by simpa using h)

/-- A moving mean of zero supplies both signs used to undo the background shift. -/
theorem signs_of_weighted_mean_zero {F P : X → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hz : (∫ x, Real.exp (F x) * P x ∂μ) = 0) :
    (∃ x, P x ≤ 0) ∧ (∃ x, 0 ≤ P x) := by
  have hc := hf.rexp.mul hp
  constructor
  · by_contra! h
    exact (ne_of_gt (compact_integral_pos μ hc (fun x => mul_pos (Real.exp_pos _) (h x)))) hz
  · by_contra! h
    have hi := compact_integral_pos μ hc.neg (fun x =>
      neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) (h x)))
    simp only [Pi.neg_apply, Pi.mul_apply] at hi
    rw [integral_neg, hz, neg_zero] at hi
    exact lt_irrefl _ hi

end PCF.Estimates
