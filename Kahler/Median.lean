module

public import Kahler.Density
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith

/-! # Median level sets and exponential changes of volume

The two closed level sets may overlap on an atom. An upper bound on
the log density suffices to transfer their mass to the reference
measure. A lower bound suffices for the opposite direction.
-/
public section
namespace Kahler
open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X]

section Quantile
variable (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [LinearOrder ι] [Nonempty ι]
  {S : ι → Set X} {p : ℝ}

private theorem union_upper [(atTop : Filter ι).IsCountablyGenerated]
    (hs : Monotone S) (h : ∀ i, μ.real (S i) ≤ p) :
    μ.real (⋃ i, S i) ≤ p :=
  le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop hs)) h

private theorem inter_lower [(atBot : Filter ι).IsCountablyGenerated]
    (hs : Monotone S) (hm : ∀ i, MeasurableSet (S i)) (h : ∀ i, p ≤ μ.real (S i)) :
    p ≤ μ.real (⋂ i, S i) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atBot (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top μ _⟩)) h

/-- A measurable real function on a probability space has a quantile
at every level strictly between zero and one. -/
theorem exists_quantile {f : X → ℝ} (hf : Measurable f) (hp : 0 < p) (hp' : p < 1) :
    ∃ m : ℝ, p ≤ μ.real {x | f x ≤ m} ∧ 1-p ≤ μ.real {x | m ≤ f x} := by
  let L (r : ℝ) := {x | f x ≤ r}
  have mono : Monotone L := fun _ _ h _ hx => le_trans hx h
  have meas (r : ℝ) : MeasurableSet (L r) := measurableSet_le hf measurable_const
  let S := {r | p ≤ μ.real (L r)}
  have nonempty : S.Nonempty := by
    by_contra h
    have a := union_upper μ mono (p := p) fun r => le_of_not_ge fun hr => h ⟨r, hr⟩
    rw [show (⋃ r, L r) = univ from
      iUnion_eq_univ_iff.mpr fun x => ⟨f x, le_refl (f x)⟩, probReal_univ] at a
    exact hp'.not_ge a
  have bounded : BddBelow S := by
    have small : ∃ r, μ.real (L r) < p := by
      by_contra! h
      have a := inter_lower μ mono meas h
      have empty : (⋂ r, L r) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        obtain ⟨r, hr⟩ := exists_lt (f x)
        exact hr.not_ge (mem_iInter.mp hx r)
      rw [empty, measureReal_empty] at a
      exact hp.not_ge a
    obtain ⟨r, hr⟩ := small
    exact ⟨r, fun t ht => le_of_not_gt fun h =>
      hr.not_ge (le_trans ht (measureReal_mono (mono h.le)))⟩
  let m := sInf S
  refine ⟨m, ?_, ?_⟩
  · have eq : {x | f x ≤ m} = ⋂ r : Ioi m, L r := by
      ext x
      rw [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hx r => le_trans hx r.property.le, fun hx => le_of_not_gt fun h => ?_⟩
      obtain ⟨r, h₁, h₂⟩ := exists_between h
      exact h₂.not_ge (hx ⟨r, h₁⟩)
    rw [eq]
    refine inter_lower μ (S := fun r : Ioi m => L r) (fun _ _ h => mono h)
      (fun r => meas r) fun r => ?_
    obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt nonempty r.property
    exact le_trans ht (measureReal_mono (mono htr.le))
  · have eq : {x | f x < m} = ⋃ r : Iio m, L r := by
      ext x
      rw [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx => ?_, fun ⟨r, hr⟩ => lt_of_le_of_lt hr r.property⟩
      obtain ⟨r, h₁, h₂⟩ := exists_between hx
      exact ⟨⟨r, h₂⟩, h₁.le⟩
    have h : μ.real {x | f x < m} ≤ p := by
      rw [eq]
      refine union_upper μ (S := fun r : Iio m => L r) (fun _ _ h => mono h) fun r =>
        le_of_not_ge fun hr => ?_
      exact r.property.not_ge (csInf_le bounded hr)
    rw [show {x | m ≤ f x} = {x | f x < m}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (measurableSet_lt hf measurable_const)]
    exact sub_le_sub_left h _

/-- Both closed median level sets have at least half the total mass. -/
theorem exists_median [TopologicalSpace X] [OpensMeasurableSpace X]
    {f : X → ℝ} (hf : Continuous f) :
    ∃ m : ℝ, 1/2 ≤ μ.real {x | f x ≤ m} ∧ 1/2 ≤ μ.real {x | m ≤ f x} := by
  simpa only [show (1:ℝ)-1/2 = 1/2 by norm_num] using
    exists_quantile μ hf.measurable (by norm_num : (0:ℝ) < 1/2) (by norm_num)

end Quantile

variable [TopologicalSpace X] {μ ν : Measure X} {F : X → ℝ} {B : ℝ} {s : Set X}

variable [CompactSpace X] [BorelSpace X]

/-- Transfer a half-mass set from the moving measure to the reference measure. -/
theorem half_of_exp_density_upper [IsFiniteMeasure ν] (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (h : ∀ x, F x ≤ B) (hs : MeasurableSet s) (hm : 1/2 ≤ μ.real s) :
    Real.exp (-B)/2 ≤ ν.real s := by
  rw [Real.exp_neg, inv_eq_one_div, div_right_comm]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (hm.trans (measureReal_exp_density_le hF hμ h hs))

/-- Transfer in the opposite direction using only the lower bound on F. -/
theorem half_of_exp_density_lower [IsFiniteMeasure μ] (hF : Continuous F)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (h : ∀ x, -B ≤ F x) (hs : MeasurableSet s) (hm : 1/2 ≤ ν.real s) :
    Real.exp (-B)/2 ≤ μ.real s :=
  half_of_exp_density_upper hF.neg (exp_density_inv hF hμ)
    (fun x => neg_le.mp (h x)) hs hm

end Kahler
