module

import PCF.Continuation.RicciContinuation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.NormNum

/-! # Regression tests for the curvature criterion -/
namespace PCF.Flow.RicciContinuationTests
open Kahler Set
open scoped ComplexOrder

-- No derivative is available at the left endpoint. The factor 3 is
-- sharp, and replacing the elapsed time by the terminal time is false.
example :
    let f (t : ℝ) := 4 - 3 * |t + 1|
    |f 1 - f (-1)| ≤ 3 * (1 - (-1)) ∧ 3 * 1 < |f 1 - f (-1)| := by
  intro f
  constructor
  · refine increment_le_of_interior_derivative (g := fun _ => -3) (by norm_num)
      (by unfold f; fun_prop) (fun t ht => ?_) (by intros; norm_num)
    have h := (hasDerivAt_abs_pos (show 0 < t + 1 from neg_lt_iff_pos_add.mp ht.1)).comp t
      ((hasDerivAt_id' t).add_const 1)
    simpa only [Function.comp_def, mul_one, f] using (h.const_mul 3).const_sub 4
  · norm_num [f]

-- In the Einstein case Ric = -g both the sign and the use of complex
-- dimension can be checked before imposing any evolution equation.
example {H X κ : Type*} [MetricSpace X] {m : Model H X}
    {a : ComplexCover (Fin m.n) κ X} (d : m.InCharts a) (h : H)
    (einstein : ∀ i y, y ∈ (a.e i).source →
      (d.u h).chartRicci i y = -(d.u h).metric i y)
    (i : κ) (y : Fin m.n → ℂ) (hy : y ∈ (a.e i).source) :
    |d.scalar h (a.e i y)| ≤ 1 * m.n ∧ d.scalar h (a.e i y) = -(m.n : ℝ) := by
  constructor
  · apply d.scalar_bound_of_ricci
    intro j z hz
    have pos : ((d.u h).metric j z).PosSemidef :=
      ((d.u h).positive j z hz).posSemidef
    rw [einstein j z hz, Complex.ofReal_one, one_smul, neg_add_cancel, sub_neg_eq_add]
    exact ⟨Matrix.PosSemidef.zero, pos.add pos⟩
  · rw [d.scalar_chart h hy, einstein i y hy, Matrix.mul_neg,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((d.u h).metric_det_pos hy).ne')]
    simp

end PCF.Flow.RicciContinuationTests
