module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Kahler.QuadraticAbsorption
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! # Integration preserves a two-by-two real Gram inequality -/

@[expose] public section
namespace Kahler
open MeasureTheory

/-- Integrated Cauchy–Schwarz for signed pointwise contractions.
The discriminant argument also covers zero mass and zero Dirichlet energy. -/
theorem integral_gram {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {a b z : M → ℝ} (ia : Integrable a μ) (ib : Integrable b μ) (iz : Integrable z μ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hz : ∀ x, z x ^ 2 ≤ a x * b x) :
    (∫ x, z x ∂μ) ^ 2 ≤ (∫ x, a x ∂μ) * (∫ x, b x ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ x, a x ∂μ) * (t*t) + (2 * ∫ x, z x ∂μ) * t +
      (∫ x, b x ∂μ) := by
    have i := ia.const_mul (t*t)
    have j := iz.const_mul (2*t)
    have hi : 0 ≤ ∫ x, (t*t)*a x + (2*t)*z x + b x ∂μ := by
      apply integral_nonneg
      intro x
      have hy := gram_young (-(2*t)) zero_lt_one (hb x) (ha x)
        (z := z x) (by rw [mul_comm]; exact hz x)
      dsimp only [Pi.zero_apply]
      linarith only [hy]
    have ij : Integrable (fun x => (t*t)*a x + (2*t)*z x) μ := i.add j
    rw [integral_add ij ib, integral_add i j, integral_const_mul, integral_const_mul] at hi
    linarith only [hi]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

end Kahler
