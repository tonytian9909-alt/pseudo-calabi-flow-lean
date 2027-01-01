module

public import Kahler.Pluripotential.ContactBackground
public import Kahler.Pluripotential.ContactRebase
import Kahler.Pluripotential.ContactDensity

/-! # Finiteness of the two background volumes

The same Ricci bound that gives positivity bounds both determinant
ratios from above. The estimate is independent of any obstacle.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential.ContactSize
open MeasureTheory Set
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M} {b : a.Potential} {A R L : ℝ} (h : b.ContactSize A R L)

include h

theorem form_upper (i : Bool) (j : κ) (y : ι → ℂ) (hy : y ∈ (a.e j).source) :
    (((A + L : ℝ) : ℂ) • b.metric j y - b.baseForm A (branch i) j y).PosSemidef := by
  rw [baseForm, Complex.ofReal_add, add_smul, add_sub_add_left_eq_sub]
  cases i
  · simpa [branch, add_comm] using h.lower j y hy
  · simpa [branch] using h.upper j y hy

theorem det_upper (i : Bool) (x : M) :
    b.detRatio (b.baseForm A (branch i)) x ≤ (A + L) ^ Fintype.card ι := by
  have hy := a.point_mem x
  have det := Contact.det_lower_of_sub_posSemidef (d := 1)
    (H := ((A + L : ℝ) : ℂ) • b.metric (a.index x) (a.point x))
    zero_lt_one (h.form_pos i _ _ hy)
    (by simpa only [Complex.ofReal_one, one_smul] using h.form_upper i _ _ hy)
  rw [one_pow, one_mul, Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at det
  exact (div_le_iff₀ (Complex.pos_iff.mp (b.metric_det_pos hy)).1).mpr det

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]

/-- Only the upper bound of one on the normalized mass is needed. -/
theorem finite (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (i : Bool) :
    IsFiniteMeasure (b.formVolume ν (b.baseForm A (branch i)) univ) := by
  have dom := Contact.withDensity_restrict_le (b.probability ν) MeasurableSet.univ
    (f := b.detRatio (b.baseForm A (branch i))) (fun x _ => h.det_upper i x)
  refine ⟨lt_of_le_of_lt (dom univ) ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_univ, probability, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top)

end Kahler.ComplexCover.Potential.ContactSize
