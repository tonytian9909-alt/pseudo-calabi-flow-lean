module

public import Kahler.ProductGeometry.ProductBall
import Mathlib.Tactic.NormNum

/-! # Positive volume and supremum bounds on product balls

The lifted distance need only be continuous and vanish at the chosen point.
The vertical measure is Lebesgue measure on the whole line.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A normalized inner supremum estimate controls each value on that set.
No sign condition or measurability of the inner set is needed. -/
theorem mean_bound_of_sup {U B : Set X} {W : X → ℝ} {C : ℝ} {x : X}
    (mass : 0 < μ.real B) (bd : BddAbove (W '' U)) (hx : x ∈ U)
    (bound : sSup (W '' U) ≤ C * (μ.real B)⁻¹ * ∫ y in B, W y ∂μ) :
    μ.real B * W x ≤ C * ∫ y in B, W y ∂μ := by
  have h := (le_csSup bd (mem_image_of_mem W hx)).trans bound
  refine (mul_le_mul_of_nonneg_left h mass.le).trans_eq ?_
  rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ mass.ne', mul_one]

/-- Positivity is local. The upper estimate uses only the total mass
of the horizontal factor and the vertical interval of length two. -/
theorem productUnitBall_mass [TopologicalSpace X] [BorelSpace X]
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {d : X → ℝ} {y : X}
    (cd : Continuous d) (hy : d y = 0) :
    0 < (μ.prod volume).real (productUnitBall d) ∧
    (μ.prod volume).real (productUnitBall d) ≤ 2 * μ.real univ := by
  have small : {x | |d x| < 1/2} ×ˢ Ioo (-(1/2:ℝ)) (1/2) ⊆ productUnitBall d := by
    rintro ⟨x,t⟩ ⟨(h : |d x| < 1/2), (ht : t ∈ Ioo (-(1/2:ℝ)) (1/2))⟩
    change d x ^ 2 + t ^ 2 < 1
    obtain ⟨lo,hi⟩ := abs_lt.mp h
    nlinarith [ht.1, ht.2]
  have big : productUnitBall d ⊆ univ ×ˢ Ioo (-1:ℝ) 1 :=
    (productUnitBall_subset d).trans (prod_mono (subset_univ _) Subset.rfl)
  have pos : μ {x | |d x| < 1/2} ≠ 0 :=
    (isOpen_lt cd.abs continuous_const).measure_ne_zero μ ⟨y, by simp [hy]⟩
  have finite : μ.prod volume (univ ×ˢ Ioo (-1:ℝ) 1) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_Ioo_lt_top
  constructor
  · apply ENNReal.toReal_pos _ ((measure_mono big).trans_lt finite).ne
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono small))
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos pos (isOpen_Ioo.measure_ne_zero _ (nonempty_Ioo.mpr (by norm_num)))
  · refine (measureReal_mono big finite.ne).trans_eq ?_
    rw [measureReal_prod_prod, Real.volume_real_Ioo, mul_comm]
    norm_num

end Kahler
