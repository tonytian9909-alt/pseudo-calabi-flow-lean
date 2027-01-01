module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Support and level masses in the truncation argument

The energy test bounds the second moment by C times the first.
Young's inequality on the support then gives a bound that remains
valid when the support has zero measure.
-/
@[expose] public section
namespace Kahler
open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {D A B : Set X} {z : X → ℝ} {k l C : ℝ}

/-- The support bound does not require the test function to have a fixed sign. -/
theorem integral_sq_le_mass (ha : MeasurableSet A) (hc : 0 ≤ C) (hi : Integrable z μ)
    (hsq : Integrable (fun x => z x ^ 2) μ) (supp : Function.support z ⊆ A)
    (test : (∫ x, z x ^ 2 ∂μ) ≤ C * ∫ x, z x ∂μ) :
    (∫ x, z x ^ 2 ∂μ) ≤ C ^ 2 * μ.real A := by
  have off : ∀ x ∉ A, z x = 0 := fun x hx => by
    by_contra h
    exact hx (supp (Function.mem_support.mpr h))
  have sum : Integrable (fun x => C ^ 2 + z x ^ 2) μ := (integrable_const _).add hsq
  have cmp := setIntegral_mono_on (hi.const_mul (2 * C)).integrableOn
    sum.integrableOn ha (fun x _ => by
      rw [mul_assoc]
      exact two_mul_le_add_of_sq_le_mul (pow_nonneg hc 2) (sq_nonneg (z x))
        (mul_pow C (z x) 2).le)
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero off,
    integral_add (integrable_const _) hsq.integrableOn, setIntegral_const, smul_eq_mul] at cmp
  have sub := setIntegral_le_integral hsq (s := A) (ae_of_all _ fun _ => sq_nonneg _)
  linarith only [cmp, sub, test]

/-- The normalized estimate in (4.8) with a half-gap lower bound.
The sets D and A need not have positive measure. -/
theorem level_mass (hb : 0 < μ.real B) (ha : MeasurableSet A) (hd : MeasurableSet D)
    (hl : k < l) (hc : 0 ≤ C) (hi : Integrable z μ)
    (hsq : Integrable (fun x => z x ^ 2) μ) (supp : Function.support z ⊆ A)
    (low : ∀ x ∈ D, (l-k)/2 ≤ z x)
    (test : (∫ x, z x ^ 2 ∂μ) ≤ C * ∫ x, z x ∂μ) :
    (l-k)^2 * (μ.real D / μ.real B) ≤ (2*C)^2 * (μ.real A / μ.real B) := by
  have mass := setIntegral_mono_on (integrable_const (μ := μ) (((l-k)/2)^2)).integrableOn
    hsq.integrableOn hd (fun x hx => pow_le_pow_left₀ (half_pos (sub_pos.mpr hl)).le (low x hx) 2)
  rw [setIntegral_const, smul_eq_mul] at mass
  have bound := mass.trans ((setIntegral_le_integral hsq (ae_of_all _ fun _ => sq_nonneg _)).trans
    (integral_sq_le_mass ha hc hi hsq supp test))
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hb.le
  linarith only [bound]

end Kahler
