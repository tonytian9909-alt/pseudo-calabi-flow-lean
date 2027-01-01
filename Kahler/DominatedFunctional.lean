module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Representing a functional that dominates a given measure

Apply Riesz–Markov–Kakutani to the positive difference, then add the
original measure back. This preserves domination on all measurable
sets even if the given Borel measure is not regular.
-/

@[expose] public section
namespace Kahler

open MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported

/-- Domination on nonnegative continuous tests yields a representing
finite measure that dominates the original measure. -/
theorem exists_measure_above {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (L : C(X, ℝ) →ₗ[ℝ] ℝ)
    (bound : ∀ f : C(X, ℝ), 0 ≤ f → (∫ x, f x ∂μ) ≤ L f) :
    ∃ σ : Measure X, IsFiniteMeasure σ ∧ μ ≤ σ ∧ ∀ f : C(X, ℝ), (∫ x, f x ∂σ) = L f := by
  let forget : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let Λ := PositiveLinearMap.mk₀ (L.comp forget - (integralPositiveLinearMap μ).toLinearMap)
    (fun f hf => sub_nonneg.mpr (bound f.toContinuousMap hf))
  refine ⟨μ + RealRMK.rieszMeasure Λ, inferInstance, fun _ => self_le_add_right _ _, fun f => ?_⟩
  let g : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  change (∫ x, g x ∂(μ + RealRMK.rieszMeasure Λ)) = L g.toContinuousMap
  rw [integral_add_measure g.integrable g.integrable, RealRMK.integral_rieszMeasure]
  exact add_sub_cancel _ _

end Kahler
