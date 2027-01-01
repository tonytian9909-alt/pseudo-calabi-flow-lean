module

public import Kahler.WeightedDecay
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Removing the regularization from a weighted mean estimate

The weight at ε = 1 dominates the exponential factor. Its integrability
therefore controls the error without any boundedness assumption on V.
-/
@[expose] public section
namespace Kahler
open MeasureTheory Filter Set
open scoped Topology

theorem peak_mean_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {y : X} {h : X → ℂ} {V : X → ℝ} {p C M : ℝ}
    (hp : 0 < p) (hi : p ≤ 1) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (int : IntegrableOn (peakWeight h V p 0) s μ)
    (mean : ∀ ε : ℝ, 0 < ε → IntegrableOn (peakWeight h V p ε) s μ ∧
      C * peakWeight h V p ε y ≤ M * ∫ x in s, peakWeight h V p ε x ∂μ) :
    C * peakWeight h V p 0 y ≤ M * ∫ x in s, peakWeight h V p 0 x ∂μ := by
  let w := peakWeight h V p
  have one : Integrable (w 1) (μ.restrict s) := (mean 1 zero_lt_one).1
  have major (x : X) : Real.exp (-V x) ≤ w 1 x :=
    le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_rpow (le_add_of_nonneg_left (sq_nonneg _)) hp.le)
  have lim : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 p (.inr hp.le)).continuousWithinAt
        (s := Ioi 0) |>.tendsto
  have pass := ((lim.mul_const (∫ x in s, w 1 x ∂μ)).const_add
    (∫ x in s, w 0 x ∂μ)).const_mul M
  rw [zero_mul,add_zero] at pass
  refine ge_of_tendsto pass ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  obtain ⟨ie,bound⟩ := mean ε he
  have inc := peakWeight_increment h V hp.le hi he.le
  refine ((mul_le_mul_of_nonneg_left (inc y).1 hc).trans bound).trans
    (mul_le_mul_of_nonneg_left ?_ hm)
  rw [← integral_const_mul, ← integral_add int (one.const_mul _)]
  refine integral_mono ie (int.add (one.const_mul _)) fun x => ?_
  exact (inc x).2.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (major x) (Real.rpow_nonneg he.le p)) _)

end Kahler
