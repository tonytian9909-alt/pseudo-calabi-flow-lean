module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From an exponential moment to pointwise decay

The first estimate applies to any region on which the exponent has a
lower bound. The second combines a local mean-value bound with a pole
estimate and compares the two volume factors, as in (3.47)–(3.49).
-/
@[expose] public section
namespace Kahler
open MeasureTheory

/-- Measurability of the comparison of the two integrands suffices,
even when the region itself is not known to be measurable. -/
theorem mass_le_of_exp_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} {s : Set X} {a M : ℝ} (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (het : Integrable (fun x => Real.exp (f x) * w x) μ)
    (cap : (∫ x, Real.exp (f x) * w x ∂μ) ≤ Real.exp M) (low : ∀ x ∈ s, a ≤ f x) :
    (∫ x in s, w x ∂μ) ≤ Real.exp (M - a) := by
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos a), ← integral_const_mul]
  have left := (hi.const_mul (Real.exp a)).integrableOn (s := s)
  have right := het.integrableOn (s := s)
  have pos := ae_of_all μ fun x => mul_nonneg (Real.exp_pos (f x)).le (hw x)
  refine (integral_mono_ae left right ?_).trans ((setIntegral_le_integral het pos).trans cap)
  apply (ae_restrict_iff₀ (left.1.nullMeasurableSet_le right.1)).mpr
  exact ae_of_all μ fun x hx => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (low x hx)) (hw x)

/-- V is the volume at the evaluation point and W the volume at the
pole. The mean-value constant M cancels against the pole normalization. -/
theorem peak_decay_of_mass {V W u v M C A D E d : ℝ} (hV : 0 < V) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hM : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ d) (hg : 1 ≤ D - A)
    (vol : W ≤ C * Real.exp (A * d) * V)
    (pole : Real.exp (D + 3/2 + Real.log M - E) ≤ W * v)
    (mvi : V * u ≤ M * Real.exp (D + E - 1/2 - D * d)) :
    u ≤ C * Real.exp (2 * (E - 1)) * Real.exp (-d) * v := by
  let P := D + 3/2 + Real.log M - E
  have relative : Real.exp P / V ≤ C * v * Real.exp (A * d) := by
    apply (div_le_iff₀ hV).mpr
    exact (pole.trans (mul_le_mul_of_nonneg_right vol hv)).trans_eq (by ring)
  have rate : A * d + (Real.log M + (D + E - 1/2 - D * d)) ≤
      2 * (E - 1) + -d + P := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_right hg hd]
  apply le_of_mul_le_mul_right _ (Real.exp_pos P)
  calc
    u * Real.exp P = Real.exp P / V * (V * u) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hV.ne', mul_comm]
    _ ≤ C * v * Real.exp (A * d) * (M * Real.exp (D + E - 1/2 - D * d)) :=
      mul_le_mul relative mvi (mul_nonneg hV.le hu)
        (mul_nonneg (mul_nonneg hc hv) (Real.exp_pos _).le)
    _ = C * v * Real.exp (A * d + (Real.log M + (D + E - 1/2 - D * d))) := by
      rw [Real.exp_add, Real.exp_add (Real.log M), Real.exp_log hM, mul_assoc (C * v)]
    _ ≤ C * v * Real.exp (2 * (E - 1) + -d + P) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr rate) (mul_nonneg hc hv)
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end Kahler
