module

public import Kahler.CoverProbability
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Probability volume is independent of the coordinate Haar unit -/

@[expose] public section
namespace Kahler
open MeasureTheory Measure Set
open scoped ENNReal

/-- Normalizing a measure cancels any finite, strictly positive change of units. -/
theorem normalize_smul {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {c : ℝ≥0∞} (h₀ : c ≠ 0) (htop : c ≠ ∞) :
    ((c • μ) univ)⁻¹ • (c • μ) = (μ univ)⁻¹ • μ := by
  rw [smul_apply, smul_eq_mul, ENNReal.mul_inv (.inl h₀) (.inl htop), smul_smul,
    mul_comm c⁻¹, ENNReal.inv_mul_cancel_right h₀ htop]

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  (k : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

theorem probability_smul {c : ℝ≥0∞} [(c • ν).IsAddHaarMeasure] (h₀ : c ≠ 0) (htop : c ≠ ∞) :
    k.probability (c • ν) = k.probability ν := by
  rw [probability, k.volume_smul ν c, normalize_smul _ h₀ htop]
  rfl

/-- All choices of a common Haar measure on the coordinate charts give the same
normalized volume. The identity itself does not require compactness. -/
theorem probability_changeHaar (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure] :
    k.probability ν = k.probability μ := by
  have h := (addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ).ne'
  obtain ⟨c, hc, htop, rfl⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ν = c • μ :=
    ⟨_, ENNReal.coe_ne_zero.mpr h, ENNReal.coe_ne_top, isAddLeftInvariant_eq_smul ν μ⟩
  exact k.probability_smul μ hc htop

/-- This applies also when an independently constructed measure has been
identified with a fixed multiple of the coordinate determinant volume. -/
theorem probability_eq_normalized_smul_volume (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure]
    {c : ℝ≥0∞} (h₀ : c ≠ 0) (htop : c ≠ ∞) :
    k.probability ν = ((c • k.volume μ) univ)⁻¹ • (c • k.volume μ) := by
  rw [normalize_smul _ h₀ htop]
  exact k.probability_changeHaar ν μ

/-- In the convention with real volume density 2ⁿ det(g), normalization
is conditioning on the entire space. -/
theorem probability_eq_cond_two_pow :
    k.probability ν = ProbabilityTheory.cond
      ((2 : ℝ≥0∞) ^ Fintype.card ι • k.volume MeasureTheory.volume) univ := by
  rw [ProbabilityTheory.cond, restrict_univ]
  exact k.probability_eq_normalized_smul_volume ν MeasureTheory.volume
    (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

end ComplexCover.Potential
end Kahler
