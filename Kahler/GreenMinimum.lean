module

public import Kahler.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A comparison principle by testing with a squared negative part -/
@[expose] public section
namespace Kahler.Green
open Set MeasureTheory Filter
open scoped Topology

theorem negative_square (x : ℝ) :
    HasDerivAt (fun y : ℝ => (min y 0)^2) (2 * min x 0) x := by
  have l (z : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*z) z := by
    simpa using! (hasDerivAt_id' z).pow 2
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [min_eq_left h.le]
    exact (l x).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun _ hy => by simp only [min_eq_left hy.le])
  · rw [min_self, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · exact (l 0).hasDerivWithinAt.congr_of_mem (fun y hy => by rw [min_eq_left hy]) le_rfl
    · rw [mul_zero]
      exact (hasDerivWithinAt_const 0 _ ((0:ℝ)^2)).congr_of_mem
        (fun y hy => by rw [min_eq_right hy]) le_rfl
  · rw [min_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x ((0:ℝ)^2)).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ hy => by simp only [min_eq_right hy.le])

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {v L q : X → ℝ}

/-- Only the sign of the equation on the negative set is used. -/
theorem minimum (parts : Green μ v L q) (cv : Continuous v) (cl : Continuous L)
    (pos : ∀ x, 0 ≤ q x) (neg : ∀ x, v x < 0 → L x < 0) (x : X) : 0 ≤ v x := by
  by_contra! hx
  let g := fun y => -((min (v y) 0)^2 * L y)
  have hg : Continuous g := (((cv.min continuous_const).pow 2).mul cl).neg
  have hp : 0 ≤ g := by
    intro y
    by_cases hy : v y < 0
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg y hy).le)
    simp [g, min_eq_right (le_of_not_gt hy)]
  have nz : g x ≠ 0 :=
    ne_of_gt (neg_pos.mpr (mul_neg_of_pos_of_neg
      (sq_pos_of_ne_zero (by rw [min_eq_left hx.le]; exact hx.ne)) (neg x hx)))
  have a := integral_pos_of_integrable_nonneg_ne_zero hg
    (hg.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)) hp nz
  have d := parts (fun z => (min z 0)^2) (fun z => 2*min z 0) (fun y => negative_square (v y))
    (continuous_const.mul (cv.min continuous_const))
  unfold g at a
  rw [integral_neg,d,neg_neg] at a
  exact (integral_nonpos fun y => mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_right _ _)) (pos y)).not_gt a

end Kahler.Green
