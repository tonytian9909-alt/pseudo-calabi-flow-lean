module

public import Kahler.LogDensity
import Mathlib.Tactic.Linarith

/-! # Mean and upper tail from a sublevel set and local oscillation

Tian–Zheng (5.24a–b). The center of the absolute deviation may be
arbitrary. A sublevel set of relative mass b bounds the center, and
the passage from the center to the mean costs one more C.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- An upper bound on part of the set controls the full integral.
The bound is unnormalized to avoid division by the volume. -/
theorem integral_le_of_sublevel_deviation {B S : Set X} {f : X → ℝ} {m A b C : ℝ}
    (hB : 0 < μ.real B) (hb : 0 < b) (hc : 0 ≤ C) (hf : Measurable f)
    (hi : IntegrableOn (fun y => |f y - m|) B μ)
    (bound : ∫ y in B, |f y - m| ∂μ ≤ C * μ.real B)
    (hs : MeasurableSet S) (sub : S ⊆ B) (mass : b * μ.real B ≤ μ.real S)
    (level : ∀ y ∈ S, f y ≤ A) :
    IntegrableOn f B μ ∧ ∫ y in B, f y ∂μ ≤ (A + C / b + C) * μ.real B := by
  have center : m - A ≤ C / b := by
    refine lower_on_fraction hB hb hc hi (fun _ => abs_nonneg _) bound hs sub mass ?_
    intro y hy
    rw [abs_sub_comm]
    exact (sub_le_sub_left (level y hy) m).trans (le_abs_self _)
  have diff : Integrable (fun y => f y - m) (μ.restrict B) :=
    (integrable_norm_iff (hf.sub measurable_const).aestronglyMeasurable).mp hi
  have int : Integrable f (μ.restrict B) := by
    simpa only [Pi.add_def,sub_add_cancel] using diff.add (integrable_const m)
  have upper := (integral_mono diff hi (fun _ => le_abs_self _)).trans bound
  rw [integral_sub int (integrable_const m), setIntegral_const, smul_eq_mul] at upper
  refine ⟨int,?_⟩
  linarith only [upper,mul_le_mul_of_nonneg_right center hB.le]

namespace ComplexCover.Potential

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {g : a.Potential}
  {ρ : X → ℝ} {D B I : Set X} {r b C : ℝ}

/-- At a pole with w ≤ 2, the local sublevel set has w ≤ 8. The
logarithm need only be nonnegative on the integration region. -/
theorem LogTests.average_and_tail (test : g.LogTests μ ρ D B I r b C)
    (hb : 0 < b) (hc : 0 ≤ C) (subB : B ⊆ D) {w : X → ℝ} (tw : a.Twice w)
    (one : ∀ y ∈ D, 1 ≤ w y) (op : ∀ y ∈ D, r * (ρ y * g.laplacian w y) ≤ w y)
    {x : X} (hx : x ∈ I) (small : w x ≤ 2) :
    (∫ y in B, Real.log (w y) ∂μ) ≤ (Real.log 8 + C / b + C) * μ.real B ∧
    ∀ t : ℝ, 0 < t → 8 * (Real.log 8 + C / b + C) ≤ t →
      μ.real (B ∩ {y | Real.exp t < w y}) ≤ μ.real B / 8 := by
  have pos (y) (hy : y ∈ D) := zero_lt_one.trans_le (one y hy)
  obtain ⟨hB,meas,tests⟩ := test
  obtain ⟨low,m,hi,bound⟩ := tests w tw pos op
  have mw := (a.continuous_test tw).measurable
  have level (y) (hy : y ∈ B ∩ {y | w y ≤ 4 * w x}) : Real.log (w y) ≤ Real.log 8 :=
    Real.log_le_log (pos y (subB hy.1)) (hy.2.trans (by linarith only [small]))
  obtain ⟨int,avg⟩ := integral_le_of_sublevel_deviation hB hb hc mw.log hi bound
    (meas.inter (measurableSet_le mw measurable_const)) inter_subset_left (low x hx) level
  refine ⟨avg,fun t ht large => ?_⟩
  have markov := mul_meas_ge_le_integral_of_nonneg
    (ae_restrict_of_forall_mem meas (fun y hy => Real.log_nonneg (one y (subB hy)))) int t
  rw [measureReal_restrict_apply (measurableSet_le measurable_const mw.log)] at markov
  have sub : B ∩ {y | Real.exp t < w y} ⊆ {y | t ≤ Real.log (w y)} ∩ B :=
    fun y hy => ⟨((Real.lt_log_iff_exp_lt (pos y (subB hy.1))).mpr hy.2).le,hy.1⟩
  apply le_of_mul_le_mul_left _ ht
  refine (mul_le_mul_of_nonneg_left (measureReal_mono sub) ht.le).trans
    (markov.trans (avg.trans ?_))
  linarith only [mul_le_mul_of_nonneg_right large hB.le]

end ComplexCover.Potential
end Kahler
