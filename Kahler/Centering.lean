module

public import Kahler.Sobolev.MovingPoincare

/-! # Removing additive constants in oscillation bounds -/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {f : X → ℝ} {A : ℝ}

/-- The probability measure can vary with the function. In particular
a fixed value of zero and a vanishing volume mean are both allowed. -/
def Centered (f : X → ℝ) : Prop :=
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = 0

theorem Centered.of_point [MeasurableSingletonClass X] {o : X} (h : f o = 0) :
    Centered f :=
  ⟨Measure.dirac o, inferInstance, integrable_dirac (by finiteness), by rwa [integral_dirac]⟩

/-- The deviation from any probability mean is bounded by the oscillation. -/
theorem deviation_le_oscillation_of_integrable {μ : Measure X} [IsProbabilityMeasure μ]
    (hi : Integrable f μ) (osc : ∀ x y, |f x - f y| ≤ A) (x : X) :
    |f x - ∫ y, f y ∂μ| ≤ A := by
  have h := integral_mono ((integrable_const (f x)).sub hi).abs (integrable_const A) (osc x)
  have ha := abs_integral_le_integral_abs (μ := μ) (f := fun y => f x - f y)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) hi, integral_const] at ha
  simpa using ha.trans h

theorem Centered.bound (h : Centered f) (osc : ∀ x y, |f x - f y| ≤ A) (x : X) :
    |f x| ≤ A := by
  obtain ⟨μ, _, hi, hz⟩ := h
  simpa only [hz, sub_zero] using deviation_le_oscillation_of_integrable hi osc x

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

theorem Centered.of_mean {μ : Measure X} [IsProbabilityMeasure μ] (cf : Continuous f)
    (hz : (∫ x, f x ∂μ) = 0) : Centered f :=
  ⟨μ, inferInstance, cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), hz⟩

end Kahler
