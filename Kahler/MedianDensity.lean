module

public import Kahler.Median
public import Kahler.IntegralGram
import Mathlib.Tactic.Linarith

/-! # A moving median under a one-sided density moment bound

Choose the median in the moving volume. Its lower level set has
positive reference mass by Cauchy–Schwarz, even when the density has
no uniform pointwise lower or upper bound.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ ν : Measure X} [IsFiniteMeasure ν] {F : X → ℝ}

/-- The square of the moving mass of any measurable set is bounded by
its reference mass times the second moment of the density. -/
theorem measureReal_sq_le_exp_moment (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    {s : Set X} (hs : MeasurableSet s) :
    μ.real s ^ 2 ≤ ν.real s * ∫ x, Real.exp (2 * F x) ∂ν := by
  have i := hF.rexp.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have j : Integrable (fun x => Real.exp (2 * F x)) ν :=
    (continuous_const.mul hF).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have q := integral_gram (integrable_const (μ := ν.restrict s) (1 : ℝ))
    j.integrableOn i.integrableOn (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
    (fun x => by simp only [one_mul, two_mul, Real.exp_add, sq, le_refl])
  rw [setIntegral_const, smul_eq_mul, mul_one] at q
  rw [measureReal_exp_density hF hμ hs]
  exact q.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral j (ae_of_all _ fun _ => (Real.exp_pos _).le)) measureReal_nonneg)

theorem median_of_density_moment [IsProbabilityMeasure μ] (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    {B : ℝ} (hB : 0 < B) (moment : (∫ x, Real.exp (2 * F x) ∂ν) ≤ B)
    {f : X → ℝ} (hf : Continuous f) :
    ∃ m : ℝ, 1 / (4 * B) ≤ ν.real {x | f x ≤ m} ∧ 1 / 2 ≤ μ.real {x | m ≤ f x} := by
  obtain ⟨m, lo, hi⟩ := exists_median μ hf
  refine ⟨m, ?_, hi⟩
  have q := (pow_le_pow_left₀ (by norm_num) lo 2).trans
    ((measureReal_sq_le_exp_moment hF hμ (measurableSet_le hf.measurable measurable_const)).trans
      (mul_le_mul_of_nonneg_left moment measureReal_nonneg))
  rw [div_le_iff₀ (by positivity)]
  linarith only [q]

end Kahler
