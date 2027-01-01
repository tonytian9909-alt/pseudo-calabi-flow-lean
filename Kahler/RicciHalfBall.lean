module

public import Kahler.RicciBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Doubling at the scale of a lower Ricci bound

The ratio of the radii is two. The exponential term depends on the
curvature bound divided by the square of the inverse length scale.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [Fintype κ] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]

/-- In real dimension d the doubling constant is 2^d exp(√((d-1) C)).
It is fixed before the metric, scale and center are chosen. -/
theorem RicciBalls.half (ext : a.RicciBalls) (conn : ConnectedSpace X)
    (hn : 0 < Fintype.card ι) {C : ℝ} (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : a.Potential, k.Smooth →
      ∀ K l : ℝ, 0 < K → k.RicciLower K → 0 < l → K ≤ C*l^2 → ∀ y,
      (k.probability ν).real {x | l * k.chartDistance y x < 1} ≤
        D * (k.probability ν).real {x | l * k.chartDistance y x < 1/2} := by
  obtain ⟨_,_,_,_,est⟩ := ext conn hn
  let m := 2 * (Fintype.card ι : ℝ) - 1
  have hm : 0 ≤ m := by
    unfold m
    linarith only [show (1 : ℝ) ≤ Fintype.card ι from Nat.one_le_cast.mpr hn]
  refine ⟨2 ^ (2 * Fintype.card ι) * Real.exp (Real.sqrt (m*C)), by positivity, ?_⟩
  intro k smooth K l hk lower hl scale y
  have ball (s : ℝ) : {x | l * k.chartDistance y x < s} = k.pathBall y (s/l) := by
    let := conn
    rw [Potential.pathBall,k.pathDistance_eq k.linked]
    exact Set.ext fun _ => (lt_div_iff₀' hl).symm
  have vol := (est k smooth.metricRegular K hk lower.intrinsic y).1 _ _ (div_pos (half_pos zero_lt_one) hl)
    ((div_lt_div_iff_of_pos_right hl).mpr (half_lt_self zero_lt_one))
  rw [← k.probability_eq_riemannian ν] at vol
  have curv : Real.sqrt (m*K) * (1/l) ≤ Real.sqrt (m*C) := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hl, ← Real.sqrt_sq hl.le,
      ← Real.sqrt_mul (mul_nonneg hm hc.le), mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left scale hm)
  rw [div_div_div_cancel_right₀ hl.ne', show (1 : ℝ) / (1/2) = 2 by norm_num] at vol
  rw [ball,ball]
  exact vol.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr curv) (by positivity)) measureReal_nonneg)

end Kahler.ComplexCover
