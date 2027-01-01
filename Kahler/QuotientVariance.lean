module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real variance from a complex approximation

The comparison of real and imaginary oscillations in Tian–Zheng (3.25)
only requires the imaginary part of the center to be the actual mean.
The real part can be arbitrary.
-/
@[expose] public section
namespace Kahler
open MeasureTheory ProbabilityTheory

/-- The coefficient 3 follows by matching the quadratic splitting
to the lower bound 1 − b ≥ 1/2. -/
theorem quotient_variance {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {z : X → ℝ} {v : X → ℂ} {p : ℂ} {b : ℝ}
    (hz : MemLp z 2 μ) (hv : MemLp v 2 μ) (hb : b ≤ 1/2)
    (avg : (∫ x, (v x - p).im ∂μ) = 0)
    (cmp : (1-b) * (∫ x, (v x - p).re^2 ∂μ) ≤ ∫ x, (v x - p).im^2 ∂μ) :
    (∫ x, z x ^ 2 ∂μ) - (∫ x, z x ∂μ)^2 ≤ 3 * ∫ x, ‖(z x : ℂ) - v x‖^2 ∂μ := by
  have im : MemLp (fun x => (v x).im) 2 μ := hv.im
  have re : MemLp (fun x => (v x - p).re) 2 μ := (hv.sub (memLp_const p)).re
  have err : MemLp (fun x => z x - (v x).re) 2 μ := hz.sub hv.re
  have ctr : MemLp (fun x => z x - p.re) 2 μ := hz.sub (memLp_const p.re)
  have real_bound : (∫ x, z x ^ 2 ∂μ) - (∫ x, z x ∂μ)^2 ≤ ∫ x, (z x - p.re)^2 ∂μ :=
    (variance_eq_sub hz).symm.trans_le
      ((variance_sub_const hz.aestronglyMeasurable p.re).symm.trans_le
        (variance_le_expectation_sq ctr.aestronglyMeasurable))
  have imag_bound : (∫ x, (v x - p).im^2 ∂μ) ≤ ∫ x, (v x).im^2 ∂μ := by
    have shift : MemLp (fun x => (v x).im - p.im) 2 μ := im.sub (memLp_const p.im)
    exact (variance_of_integral_eq_zero shift.aemeasurable avg).symm.trans_le
      ((variance_sub_const im.aestronglyMeasurable p.im).trans_le
        (variance_le_expectation_sq im.aestronglyMeasurable))
  have split : (∫ x, (z x - p.re)^2 ∂μ) ≤
      3 * (∫ x, (z x - (v x).re)^2 ∂μ) + 3/2 * ∫ x, (v x - p).re^2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (err.integrable_sq.const_mul _) (re.integrable_sq.const_mul _)]
    refine integral_mono ctr.integrable_sq
      ((err.integrable_sq.const_mul _).add (re.integrable_sq.const_mul _)) ?_
    intro x
    dsimp only
    rw [Complex.sub_re]
    linarith only [sq_nonneg (2 * (z x - (v x).re) - ((v x).re - p.re))]
  have norm_eq (x : X) : ‖(z x : ℂ) - v x‖^2 = (z x - (v x).re)^2 + (v x).im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [norm_eq]
  rw [integral_add err.integrable_sq im.integrable_sq]
  have nn : 0 ≤ ∫ x, (v x - p).re^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith only [real_bound, split, cmp, imag_bound, mul_le_mul_of_nonneg_right hb nn]

end Kahler
