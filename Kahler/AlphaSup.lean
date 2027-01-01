module

public import Kahler.ExponentialIntegrability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! # A common upper bound from exponential integrability

Only closure under constant shifts is needed. The exponent and integral
bound are chosen before the function and its normalizing constant.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
  {P : (M → ℝ) → Prop}

theorem AlphaInvariant.sup_of_sub_const
    (alpha : AlphaInvariant (fun f => ∫ x, f x ∂μ) P)
    (shift : ∀ φ, P φ → ∀ s : ℝ, P (fun y => φ y - s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, P φ → Continuous φ →
      ∀ x, φ x ≤ (∫ y, φ y ∂μ) + C := by
  obtain ⟨ε, L, hε, hL, bound⟩ := alpha
  refine ⟨L/ε, div_pos hL hε, ?_⟩
  intro φ h c x
  obtain ⟨s, hz⟩ := sup_normalization c
  let z := fun y => φ y - s
  have cz : Continuous z := c.sub continuous_const
  have he := bound z (shift φ h s) cz hz
  have ct : Continuous (fun y => -ε * z y) := continuous_const.mul cz
  have cmp := integral_mono (μ := μ)
    (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ct.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hb := cmp.trans he
  rw [integral_const_mul] at hb
  unfold z at hb
  rw [integral_sub (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _), integral_const, probReal_univ, one_smul] at hb
  have mx : φ x ≤ s := sub_nonpos.mp (hz.2 (Set.mem_range_self x))
  refine mx.trans (sub_le_iff_le_add'.mp ((le_div_iff₀ hε).mpr ?_))
  linarith only [hb]

end Kahler
