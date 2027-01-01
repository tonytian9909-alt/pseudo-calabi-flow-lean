module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Integrating on the intersection of two contact sets

All estimates use one probability measure. The lower bound for the
integral on the intersection uses only the upper obstacle off that set.
-/
@[expose] public section
namespace Kahler.Contact
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {D D' : Set X} {f : X → ℝ} {A S J : ℝ}

/-- The two possible losses of mass add. -/
theorem inter_mass_lower (hD : MeasurableSet D) (hD' : MeasurableSet D') :
    μ.real D + μ.real D' - 1 ≤ μ.real (D ∩ D') := by
  have h := measureReal_union_le (μ := μ) Dᶜ D'ᶜ
  rw [← compl_inter, probReal_compl_eq_one_sub (hD.inter hD'),
    probReal_compl_eq_one_sub hD, probReal_compl_eq_one_sub hD'] at h
  linarith only [h]

/-- The contact mass needed to average the two obstacles in (6.23). -/
theorem inter_mass (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (mass : 3/4 ≤ μ.real D) (mass' : 3/4 ≤ μ.real D') :
    1/2 ≤ μ.real (D ∩ D') := by
  exact le_trans (by linarith only [mass, mass']) (inter_mass_lower μ hD hD')

/-- Integrate the sum of the two contact inequalities on D. The
complement can contribute at most J to the full integral. -/
theorem contact_integral (hD : MeasurableSet D) (hf : Integrable f μ)
    (hJ : 0 ≤ J) (upper : ∀ x, f x ≤ J) (contact : ∀ x ∈ D, 2*A*f x ≤ S) :
    2*A*(∫ x in D, f x ∂μ) ≤ μ.real D * S ∧
      -(∫ x in D, f x ∂μ) ≤ J + -(∫ x, f x ∂μ) := by
  constructor
  · have h := setIntegral_mono_on (hf.const_mul (2*A)).integrableOn
      (integrable_const S).integrableOn hD contact
    rwa [integral_const_mul, setIntegral_const, smul_eq_mul] at h
  · have h := setIntegral_mono_on hf.integrableOn (integrable_const J).integrableOn
      hD.compl (fun x _ => upper x)
    rw [setIntegral_const, smul_eq_mul] at h
    have bound := h.trans (mul_le_of_le_one_left hJ measureReal_le_one)
    linarith only [integral_add_compl hD hf, bound]

end Kahler.Contact
