module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Scale-dependent truncation of an Lᵖ source

For a positive threshold the tail has finite-measure support. Consequently
the estimate in Tian–Zheng §5.3.7, Step 1 holds even on an infinite measure
space, for all positive scales and all real exponents 0 < q < p.
-/
@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory

variable {X : Type*} {g : X → ℝ} {a p q t : ℝ}

variable [MeasurableSpace X] {μ : Measure X} in
theorem lpNorm_rpow_eq_integral_abs (hp : 0 < p) (hg : MemLp g (ENNReal.ofReal p) μ) :
    lpNorm g (ENNReal.ofReal p) μ ^ p = ∫ x, |g x| ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  exact Real.rpow_inv_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) hp.ne'

namespace LpTruncation

/-- Keep the whole value strictly above the threshold, including its sign. -/
def tail (g : X → ℝ) (a : ℝ) : X → ℝ := {x | a < |g x|}.indicator g

theorem tail_of_gt {x : X} (h : a < |g x|) : tail g a x = g x :=
  Set.indicator_of_mem h g

theorem tail_of_le {x : X} (h : |g x| ≤ a) : tail g a x = 0 :=
  Set.indicator_of_notMem (not_lt.mpr h) g

theorem abs_le (g : X → ℝ) (ha : 0 ≤ a) (x : X) : |g x| ≤ a + |tail g a x| := by
  rcases le_or_gt |g x| a with h|h
  · exact h.trans (le_add_of_nonneg_right (abs_nonneg _))
  rw [tail_of_gt h]
  exact le_add_of_nonneg_left ha

variable [MeasurableSpace X] {μ : Measure X}

theorem memLp_of_pos (ha : 0 < a) (hp : 0 < p) (hqp : q ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) μ) : MemLp (tail g a) (ENNReal.ofReal q) μ := by
  have mem : MemLp (tail g a) (ENNReal.ofReal p) μ := by
    unfold tail
    apply hg.indicator
    simpa only [Real.norm_eq_abs] using
      nullMeasurableSet_lt (aemeasurable_const (b := a)) hg.aestronglyMeasurable.norm.aemeasurable
  have finite := hg.meas_ge_lt_top (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (ε := ⟨a,ha.le⟩) (fun h => ha.ne' (congrArg (fun z : NNReal => (z : ℝ)) h))
  refine mem.mono_exponent_of_measure_support_ne_top (fun x hx => ?_) finite.ne
    (ENNReal.ofReal_le_ofReal hqp)
  apply tail_of_le
  rw [← Real.norm_eq_abs]
  exact (not_le.mp (show ¬ a ≤ ‖g x‖ from hx)).le

/-- Moment form of the estimate, before any scale is chosen. Keeping
the threshold power on the left avoids negative powers at zero. -/
theorem moment_bound (ha : 0 < a) (hq : 0 < q) (hqp : q ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    a ^ (p - q) * lpNorm (tail g a) (ENNReal.ofReal q) μ ^ q ≤
      lpNorm g (ENNReal.ofReal p) μ ^ p := by
  have hp := hq.trans_le hqp
  have mem := memLp_of_pos ha hp hqp hg
  have int {v : X → ℝ} {r : ℝ} (hr : 0 < r) (hv : MemLp v (ENNReal.ofReal r) μ) :
      Integrable (fun x => |v x| ^ r) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [lpNorm_rpow_eq_integral_abs hq mem, lpNorm_rpow_eq_integral_abs hp hg, ← integral_const_mul]
  refine integral_mono ((int hq mem).const_mul _) (int hp hg) fun x => ?_
  rcases le_or_gt |g x| a with h|h
  · rw [tail_of_le h, abs_zero, Real.zero_rpow hq.ne', mul_zero]
    exact Real.rpow_nonneg (abs_nonneg _) _
  rw [tail_of_gt h]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le h.le (sub_nonneg.mpr hqp))
    (Real.rpow_nonneg (abs_nonneg _) q)).trans_eq (by
      rw [← Real.rpow_add (ha.trans h), sub_add_cancel])

theorem threshold_mul (G p q : ℝ) (ht : 0 < t) :
    G * t ^ (-q / p) * t = G * t ^ (1 - q / p) := by
  rw [mul_assoc, neg_div, Real.rpow_neg ht.le, Real.rpow_sub ht, Real.rpow_one,
    div_eq_mul_inv t, mul_comm _ t]

/-- Choose the threshold from the full Lᵖ norm. The same product a·t
controls both the bounded part multiplied by t and the Lᑫ tail. -/
theorem at_scale (hg : MemLp g (ENNReal.ofReal p) μ) (hq : 0 < q) (hqp : q < p)
    (ht : 0 < t) :
    let G := lpNorm g (ENNReal.ofReal p) μ
    let a := G * t ^ (-q / p)
    0 ≤ a ∧ (∀ x, |g x| ≤ a + |tail g a x|) ∧
      MemLp (tail g a) (ENNReal.ofReal q) μ ∧ lpNorm (tail g a) (ENNReal.ofReal q) μ ≤ a * t ∧
      a * t = G * t ^ (1 - q / p) := by
  intro G a
  have hp := hq.trans hqp
  have ha : 0 ≤ a := mul_nonneg lpNorm_nonneg (Real.rpow_nonneg ht.le _)
  refine ⟨ha,abs_le g ha,?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ G from lpNorm_nonneg) with zero|pos
  · have eq := (lpNorm_eq_zero hg (ENNReal.ofReal_pos.mpr hp).ne').mp zero.symm
    have hz : tail g a =ᵐ[μ] 0 := by
      filter_upwards [eq] with x hx
      exact tail_of_le (by rw [hx,Pi.zero_apply,abs_zero]; exact ha)
    have mem := (memLp_congr_ae (p := ENNReal.ofReal q) hz).mpr MemLp.zero
    refine ⟨mem,?_,threshold_mul G p q ht⟩
    rw [(lpNorm_eq_zero mem (ENNReal.ofReal_pos.mpr hq).ne').mpr hz]
    exact mul_nonneg ha ht.le
  have posA : 0 < a := mul_pos pos (Real.rpow_pos_of_pos ht _)
  refine ⟨memLp_of_pos posA hp hqp.le hg,?_,threshold_mul G p q ht⟩
  apply (Real.rpow_le_rpow_iff lpNorm_nonneg (mul_nonneg ha ht.le) hq).mp
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos posA (p-q))
  refine (moment_bound posA hq hqp.le hg).trans_eq ?_
  have restore : a * t ^ (q / p) = G := by
    rw [show a = G * t ^ (-q / p) from rfl, mul_assoc, ← Real.rpow_add ht, neg_div,
      neg_add_cancel, Real.rpow_zero, mul_one]
  rw [Real.mul_rpow ha ht.le, ← mul_assoc, ← Real.rpow_add posA, sub_add_cancel]
  rw [← div_mul_cancel₀ q hp.ne', Real.rpow_mul ht.le, ← Real.mul_rpow ha
    (Real.rpow_nonneg ht.le _), restore]

end LpTruncation

section BoundedTruncation
open Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {p : ℝ≥0∞}

/-- On a finite measure space the bounded part is in every Lᵖ, even
before the original function is known to have a finite moment. -/
theorem memLp_truncation {g : X → ℝ} (hg : Measurable g) (n : ℕ) :
    MemLp ({x | |g x| ≤ (n : ℝ)}.indicator g) p μ := by
  have ms : MeasurableSet {x | |g x| ≤ (n : ℝ)} :=
    measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
  refine MemLp.of_bound (hg.indicator ms).aestronglyMeasurable
    (n : ℝ) (ae_of_all _ fun x => ?_)
  by_cases h : |g x| ≤ (n : ℝ)
  · rw [indicator_of_mem h, Real.norm_eq_abs]
    exact h
  · rw [indicator_of_notMem h, norm_zero]
    exact Nat.cast_nonneg n

/-- Uniform bounds for the bounded truncations pass to the original
function with the same constant. At every point the truncation is
eventually equal to the full function. -/
theorem memLp_of_truncation [Fact (1 ≤ p)]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ}
    (cap : ∀ n : ℕ, eLpNorm ({x | |g x| ≤ (n : ℝ)}.indicator g) p μ ≤ ENNReal.ofReal C) :
    MemLp g p μ ∧ eLpNorm g p μ ≤ ENNReal.ofReal C := by
  have le : eLpNorm g p μ ≤ ENNReal.ofReal C := by
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
      (f := fun n : ℕ => {x | |g x| ≤ (n : ℝ)}.indicator g) (Eventually.of_forall cap)
      (fun n => (memLp_truncation (p := p) hg n).aestronglyMeasurable)
      hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g x|)] with n hn
    exact (indicator_of_mem hn g).symm
  exact ⟨memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (le.trans_lt ENNReal.ofReal_lt_top), le⟩

end BoundedTruncation
end Kahler
