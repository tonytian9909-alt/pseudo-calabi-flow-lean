module

public import Kahler.WeightedProbability
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # A finite measure dominating a power of a density

Only the total mass is needed. This applies also to dominating
measures singular with respect to the reference measure.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ENNReal

theorem memLp_of_power_domination {X : Type*} [MeasurableSpace X]
    {μ m : Measure X} [IsFiniteMeasure m] {r : X → ℝ}
    {n : ℕ} (hn : 0 < n) (hr : AEMeasurable r μ) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (cap : weightMeasure μ (fun x => |r x| ^ n) ≤ C • m) :
    MemLp r (n : ℝ≥0∞) μ := by
  have h : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← integrable_norm_rpow_iff hr.aestronglyMeasurable h (by simp)]
  simp only [ENNReal.toReal_natCast, Real.norm_eq_abs, Real.rpow_natCast]
  have me : Measurable (fun y : ℝ => |y| ^ n) := (continuous_abs.pow n).measurable
  apply (lintegral_ofReal_ne_top_iff_integrable
    (me.comp_aemeasurable hr).aestronglyMeasurable
    (ae_of_all μ fun x => pow_nonneg (abs_nonneg (r x)) n)).mp
  have le := cap univ
  rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, smul_eq_mul] at le
  exact (lt_of_le_of_lt le (ENNReal.mul_lt_top hc.lt_top (measure_lt_top m univ))).ne

end Kahler
