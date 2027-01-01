module

public import PCF.W1pEstimate.Static.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Young inequalities for the gradient moments

Cheng–Tian, Lemma 4.14. Young's inequalities for the gradient moments.

All exponents are real. The spatial measure can have any finite mass. We write
g and Q for the two *squared* gradient lengths and R for 1 + tr_φ ω₀.
-/

@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Pressure
open MeasureTheory

private theorem young_quadratic {p u v : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ (p-1) * v ^ 2 ≤ u ^ p * v + v ^ (p+1) := by
  rcases le_total u v with h | h
  · apply le_add_of_nonneg_of_le (by positivity)
    calc _ ≤ v ^ (p-1) * v ^ 2 :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu h (by linarith)) (sq_nonneg _)
         _ = v ^ (p+1) := by
           rw [sq, ← mul_assoc, ← Real.rpow_add_one' hv (show p-1+1 ≠ 0 by linarith),
             sub_add_cancel, Real.rpow_add_one' hv (by linarith)]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc _ ≤ u ^ (p-1) * (u * v) := by
           rw [sq]
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hv)
             (Real.rpow_nonneg hu _)
         _ = u ^ p * v := by
           rw [← mul_assoc, ← Real.rpow_add_one' hu (show p-1+1 ≠ 0 by linarith),
             sub_add_cancel]

/-- Cost of the three mixed terms, fixed before the K in Lemma 4.13. -/
def cost (p C c : ℝ) : ℝ := 2 * (C * (C / (c/6)) ^ p) + C

theorem cost_nonneg {p C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) : 0 ≤ cost p C c := by
  unfold cost
  positivity

/-- Pointwise absorption of all three mixed terms in (4.167). -/
theorem young_mixed {p C c u R Q : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hc : 0 < c)
    (hu : 0 ≤ u) (hr : 0 ≤ R) (hq : 0 ≤ Q) :
    C * (u ^ p * R + u ^ (p-1) * R ^ 2 + u ^ p * Q) ≤
      c/2 * u ^ (p+1) + cost p C c * (R ^ (p+1) + Q ^ (p+1)) := by
  let A := C / (c/6)
  have ha : 0 ≤ A := div_nonneg hC (by positivity)
  have he : C ≤ c/6 * A := (mul_div_cancel₀ C (by positivity : c/6 ≠ 0)).symm.le
  have h {v : ℝ} (hv : 0 ≤ v) := young_linear (show 0 ≤ p by linarith) hC (by positivity : 0 ≤ c/6) ha he hu hv
  have hx : 0 ≤ (C * A ^ p + C) * Q ^ (p+1) := by positivity
  change _ ≤ c/2 * u ^ (p+1) + (2 * (C * A ^ p) + C) * (R ^ (p+1) + Q ^ (p+1))
  linarith only [h hr, h hq, hx, mul_le_mul_of_nonneg_left (young_quadratic hp hu hr) hC]

variable {X : Type*} [MeasurableSpace X]
variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ] {u R Q : X → ℝ} {p : ℝ}

/-- The common coefficient C may already include the upper bound on exp(δ F²). -/
def mixed (μ : Measure X) (p : ℝ) (u R Q : X → ℝ) : ℝ :=
  ∫ x, u x ^ p * R x + u x ^ (p-1) * R x ^ 2 + u x ^ p * Q x ∂μ

/-- Integral form of the second line of (4.167). -/
theorem mixed_bound {C c : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hc : 0 < c)
    (hu : Continuous u) (hr : Continuous R) (hq : Continuous Q)
    (hu' : ∀ x, 0 ≤ u x) (hr' : ∀ x, 0 ≤ R x) (hq' : ∀ x, 0 ≤ Q x) :
    C * mixed μ p u R Q ≤ c/2 * moment μ (p+1) u +
      cost p C c * (moment μ (p+1) R + moment μ (p+1) Q) := by
  have hp' : 0 ≤ p+1 := by linarith
  have hm : Integrable (fun x => u x ^ p * R x + u x ^ (p-1) * R x ^ 2 + u x ^ p * Q x) μ := by
    have f : Continuous fun x => u x ^ p :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp hu
    have g : Continuous fun x => u x ^ (p-1) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p-1)).comp hu
    exact (((f.mul hr).add (g.mul (hr.pow 2))).add (f.mul hq)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i₁ := (integrable_pow (μ := μ) hu hp').const_mul (c/2)
  have i₂ := integrable_pow (μ := μ) hr hp'
  have i₃ := integrable_pow (μ := μ) hq hp'
  have i₄ : Integrable (fun x => R x ^ (p+1) + Q x ^ (p+1)) μ := i₂.add i₃
  have hb := integral_mono (hm.const_mul C) (i₁.add (i₄.const_mul (cost p C c)))
    (fun x => young_mixed hp hC hc (hu' x) (hr' x) (hq' x))
  simp only [Pi.add_apply] at hb
  rw [integral_add i₁ (i₄.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add i₂ i₃] at hb
  exact hb

end PCF.ContinuationEstimates.Pressure
