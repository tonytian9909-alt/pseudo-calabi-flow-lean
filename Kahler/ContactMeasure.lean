module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Consequences of domination on a contact set

The contact set is retained when estimating its mass. For a nonnegative
test one can then drop the restriction. Scaling both the measure and its
potential accounts for the extra power in the energy.
-/
@[expose] public section
namespace Kahler.Contact
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ σ : Measure X} {D : Set X}
  {C : ℝ} {f : X → ℝ}

theorem integral_restrict_le (hC : 0 ≤ C) (dom : σ ≤ ENNReal.ofReal C • μ.restrict D)
    (hf : ∀ x, 0 ≤ f x) (hi : IntegrableOn f D μ) :
    ∫ x, f x ∂σ ≤ C * ∫ x in D, f x ∂μ := by
  have h := integral_mono_measure dom (Filter.Eventually.of_forall hf)
    (Integrable.smul_measure hi ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] at h

theorem mass_le [IsFiniteMeasure μ] (hC : 0 ≤ C)
    (dom : σ ≤ ENNReal.ofReal C • μ.restrict D) :
    σ.real univ ≤ C * μ.real D := by
  have h := integral_restrict_le hC dom (f := fun _ => 1) (fun _ => zero_le_one)
    (integrable_const _)
  simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] using h

theorem integral_le (hC : 0 ≤ C) (dom : σ ≤ ENNReal.ofReal C • μ.restrict D)
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ) :
    ∫ x, f x ∂σ ≤ C * ∫ x, f x ∂μ :=
  (integral_restrict_le hC dom hf hi.integrableOn).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (Filter.Eventually.of_forall hf)) hC)

theorem scale [IsFiniteMeasure σ] {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (mass : c ^ n * σ.real univ = 1) (hi : Integrable f σ) :
    ∫ x, -(c * f x - 1) ∂(ENNReal.ofReal (c ^ n) • σ) =
      1 + c ^ (n + 1) * ∫ x, -f x ∂σ := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hc n), smul_eq_mul,
    integral_neg, integral_sub (hi.const_mul c) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, mul_one, neg_sub, mul_sub, mass, integral_neg,
    pow_succ, mul_neg, ← sub_eq_add_neg, mul_assoc]

end Kahler.Contact
