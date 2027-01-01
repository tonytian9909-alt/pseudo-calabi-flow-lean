module

public import Kahler.Sobolev.MovingPoincare
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum

/-! # Uniform estimates on slices with bounded log density

Both inequalities use the same second moment bound. The constants and
Sobolev exponent are chosen before the slice and its test functions.
-/

public section
namespace Kahler
open MeasureTheory

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}

/-- A strictly positive density preserves positivity on nonempty open sets.
The normalization of the slice already implies measurability almost everywhere. -/
theorem MovingSlice.volume_open_pos (a : MovingSlice ν) [ν.IsOpenPosMeasure] :
    a.volume.IsOpenPosMeasure := by
  have h : ν ≪ a.volume :=
    withDensity_absolutelyContinuous' a.integrable_exp.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  exact h.isOpenPosMeasure

variable [IsProbabilityMeasure ν] {n : ℕ} {a : H → MovingSlice ν}

/-- An upper bound alone suffices. The exponent retains the dimension
restriction from the uniform Sobolev input, including dimension one. -/
theorem UniformMovingSobolev.bounded (h : UniformMovingSobolev n a) (B : ℝ) :
    ∃ χ C : ℝ, 1 < χ ∧ 0 ≤ C ∧
      (if n = 1 then χ = 2 else χ < (n : ℝ) / (n - 1 : ℝ)) ∧
      ∀ i, (∀ x, (a i).F x ≤ B) → (a i).Sobolev χ C := by
  obtain ⟨χ, C, hc, hC, range, bound⟩ := h.2 2 (Real.exp B) (by norm_num) (Real.exp_pos _)
  exact ⟨χ, C, hc, hC, range, fun i hi => bound i ((a i).densityMoment_two_le hi)⟩

/-- Simultaneous Poincaré and Sobolev bounds for all slices with |F| ≤ B. -/
theorem uniform_poincare_sobolev (hp : UniformMovingPoincare a) (hs : UniformMovingSobolev n a)
    (B : ℝ) :
    ∃ P χ C : ℝ, 0 ≤ P ∧ 1 < χ ∧ 0 ≤ C ∧
      ∀ i, (∀ x, |(a i).F x| ≤ B) → (a i).Poincare P ∧ (a i).Sobolev χ C := by
  obtain ⟨P, hP, pi⟩ := hp.bounded B
  obtain ⟨χ, C, hc, hC, _, sob⟩ := hs.bounded B
  refine ⟨P, χ, C, hP, hc, hC, ?_⟩
  intro i hi
  have upper (x : X) : (a i).F x ≤ B := (abs_le.mp (hi x)).2
  exact ⟨pi i upper, sob i upper⟩

end Kahler
