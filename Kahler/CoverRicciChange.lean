module

public import Kahler.Energy.CoverMabuchi
import Mathlib.Tactic.Ring

/-! # Change of reference metric

With the tracing metric z fixed, changing Ric(b) to Ric(u) subtracts
the z-Laplacian of the logarithmic density of u relative to b.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set MeasureTheory ComplexHessian ComplexCoordinates MatrixCalculus
open scoped Matrix.Norms.Operator ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} (b u v : a.Potential)

theorem ratio_add (x : M) : b.ratio v x = b.ratio u x + u.ratio v x := by
  rw [ratio, ratio, ratio, add_comm, ← Complex.add_re, sub_add_sub_cancel]

theorem traceRicci_change (x : M) :
    (u.frame v x).traceRicci = (b.frame v x).traceRicci - v.laplacian (b.ratio u) x := by
  suffices step : ∀ i y, y ∈ (a.e i).source →
      (u.frame v (a.e i y)).traceRicci = (b.frame v (a.e i y)).traceRicci -
        v.laplacian (b.ratio u) (a.e i y) by
    simpa only [point_eq] using step (a.index x) _ (a.point_mem x)
  intro i y hy
  rw [b.traceRicci_chart _ hy, u.traceRicci_chart _ hy,
    v.laplacian_chart (b.smooth_ratio _) hy]
  unfold chartLap chartRicci
  rw [gram_congr X Y (b.ratio_germ u hy),
    gram_sub X Y (u.smooth_logDet hy) (b.smooth_logDet hy),
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_neg, Matrix.mul_neg,
    Matrix.trace_neg, Matrix.trace_neg, Complex.neg_re, Complex.neg_re]
  ring

variable {b u v} {φ ψ : M → ℝ}
  [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

include w

omit [Nonempty M] in
theorem Represents.entropy_moving (h : b.Represents u φ) :
    b.relativeEntropy ν u = ∫ x, b.ratio u x ∂u.probability ν := by
  rw [relativeEntropy, h.probability_ratio w ν, integral_exp_density (b.continuous_ratio u)]

theorem Represents.entropy_change (h : b.Represents u φ) (k : b.Represents v ψ) :
    b.relativeEntropy ν v - b.relativeEntropy ν u = u.relativeEntropy ν v +
      ((∫ x, b.ratio u x ∂v.probability ν) - ∫ x, b.ratio u x ∂u.probability ν) := by
  have i (z : a.Potential) : Integrable (z.ratio v) (v.probability ν) :=
    (z.continuous_ratio v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have j : Integrable (b.ratio u) (v.probability ν) :=
    (b.continuous_ratio u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h.entropy_moving w ν, k.entropy_moving w ν, (h.diff k).entropy_moving w ν,
    show b.ratio v = _ from funext (b.ratio_add u v), integral_add j (i u)]
  ring

end Kahler.ComplexCover.Potential
