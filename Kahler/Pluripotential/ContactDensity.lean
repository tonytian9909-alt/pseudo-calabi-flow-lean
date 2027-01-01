module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Density estimates for contact sets and reference volumes

On a contact set only a pointwise upper bound is used. A positive
lower bound on a reference density gives the opposite comparison of
integrals, without requiring the reference volume to have unit mass.
-/
@[expose] public section
namespace Kahler.Contact
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {D : Set X} {f : X → ℝ} {C L : ℝ}

theorem withDensity_restrict_le (μ : Measure X) (hD : MeasurableSet D)
    (upper : ∀ x ∈ D, f x ≤ C) :
    (μ.restrict D).withDensity (fun x => ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal C • μ.restrict D := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hD] with x hx using ENNReal.ofReal_le_ofReal (upper x hx)

theorem le_withDensity (μ : Measure X) (lower : ∀ x, L ≤ f x) :
    ENNReal.ofReal L • μ ≤ μ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (lower x))

variable {μ σ : Measure X}

/-- Integrability for the larger measure alone suffices. -/
theorem integral_le_inv_mul (h : ENNReal.ofReal L • μ ≤ σ) (hL : 0 < L)
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f σ) :
    (∫ x, f x ∂μ) ≤ L⁻¹ * ∫ x, f x ∂σ := by
  rw [le_inv_mul_iff₀ hL]
  have bound := integral_mono_measure h (Filter.Eventually.of_forall hf) hi
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hL.le, smul_eq_mul] at bound

theorem mass_ge [IsProbabilityMeasure μ] [IsFiniteMeasure σ]
    (h : ENNReal.ofReal L • μ ≤ σ) (hL : 0 < L) : L ≤ σ.real univ := by
  have bound := integral_le_inv_mul h hL (f := fun _ => 1) (fun _ => zero_le_one)
    (integrable_const _)
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_le_inv_mul₀ hL] using bound

end Kahler.Contact
