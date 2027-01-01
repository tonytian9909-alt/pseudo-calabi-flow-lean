module

public import PCF.C0Estimate.MomentDerivative
public import PCF.Continuation.LongTime
public import PCF.C0Estimate.VolumeComparison

/-! # Compact probability backgrounds for the flow estimates -/

@[expose] public section
noncomputable section
namespace PCF.Flow
open MeasureTheory Set

variable {H X : Type*} [MetricSpace X] [CompactSpace X] {m : Model H X} {b : ℝ}

/-- The initial bound in the continuation criterion is a compactness argument. -/
theorem Model.initial_bound {φ : ℝ → H} {T : ℝ}
    (hc : ContinuousOn (fun p : ℝ × X => m.F (φ p.1) p.2) (Icc 0 (T/2) ×ˢ univ)) :
    m.FBound (φ '' Icc 0 (T/2)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ x
  simpa only [Real.norm_eq_abs] using (hC (t, x) ⟨ht, mem_univ _⟩).trans (le_max_right 0 C)

export PCF.Estimates (integral_center compact_comparison compact_integral_pos)

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable [Nonempty X]

theorem pressure_signs {F P : X → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hz : (∫ x, Real.exp (F x) * P x ∂μ) = 0) :
    (∃ x, P x ≤ 0) ∧ (∃ x, 0 ≤ P x) :=
  PCF.Estimates.signs_of_weighted_mean_zero μ hf hp hz

/-- Instantiate order, linearity and positivity directly from the background integral. -/
def MomentGeometry.of_volume {p : ℝ} (a : MomentGeometry m b p)
    (mean : ∀ f : X → ℝ, m.mean f = ∫ x, f x ∂μ) : MomentData m b p where
  toMomentGeometry := a
  meanComparison := by
    intro f g k r s t hf hg hk h
    rw [mean, mean, mean]
    exact compact_comparison μ f g k r s t hf hg hk h
  weightPos := by
    intro h
    change 0 < m.mean (m.weightDensity p h)
    rw [mean]
    exact compact_integral_pos μ (a.weight_continuous h) (fun x => Real.exp_pos _)

end PCF.Flow
