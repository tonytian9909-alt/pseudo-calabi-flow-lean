module

public import Kahler.Sobolev.Sobolev
public import Kahler.RiemannianVolume
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Volume units in a scalar W¹ᵠ estimate

The same positive scale works for every potential on the cover. Its
q-th root rescales both parts of the unnormalized Sobolev quantity.
-/
@[expose] public section
namespace Kahler
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem moment_smul_measure (μ : Measure X) (c : ℝ≥0∞) (q : ℝ) (f : X → ℝ) :
    moment (c • μ) q f = c.toReal * moment μ q f := by
  rw [moment, moment, integral_smul_measure, smul_eq_mul]

/-- The numerical identity holds for every exponent in the real-power
convention. In geometric applications the gradient length is nonnegative. -/
theorem sobolev_smul_measure (μ : Measure X) (c : ℝ≥0∞) (q : ℝ) (f : X → ℝ)
    {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) :
    sobolev (c • μ) q f g = c.toReal ^ q⁻¹ * sobolev μ q f g := by
  rw [sobolev, sobolev, moment_smul_measure, moment_smul_measure,
    Real.mul_rpow ENNReal.toReal_nonneg (moment_nonneg μ q (fun x => abs_nonneg (f x))),
    Real.mul_rpow ENNReal.toReal_nonneg (moment_nonneg μ q hg), mul_add]

namespace ComplexCover.Potential
variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Countable κ]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}

/-- Choose the coordinate conversion once, independent of the metric. -/
theorem exists_common_riemannian_scale (a : ComplexCover ι κ M)
    (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ b : a.Potential, b.riemannianVolume = c • b.volume ν := by
  have change (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure] :
      ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ ∀ b : a.Potential, b.volume μ = d • b.volume ν := by
    have pos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
    obtain ⟨d, hd, ht, rfl⟩ : ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ μ = d • ν :=
      ⟨_, ENNReal.coe_pos.mpr pos, ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul μ ν⟩
    exact ⟨d, hd, ht, fun b => b.volume_smul ν d⟩
  obtain ⟨d, hd, ht, eq⟩ := change MeasureTheory.volume
  refine ⟨(2 : ℝ≥0∞) ^ Fintype.card ι * d,
    pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd.ne'),
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ht, fun b => ?_⟩
  rw [b.riemannianVolume_eq, eq b, smul_smul]

theorem exists_riemannian_scale (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ b.riemannianVolume = c • b.volume ν := by
  obtain ⟨c, hc, ht, eq⟩ := exists_common_riemannian_scale a ν
  exact ⟨c, hc, ht, eq b⟩

end ComplexCover.Potential
end Kahler
