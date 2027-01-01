module

public import Kahler.CoverVolume
public import Kahler.WeakVolumeLimit
import Kahler.Density
import Kahler.DominatedFunctional
import Kahler.WeightedAverage

/-! # Upper density bounds at a weak volume limit

Pass the bound to the limit on nonnegative continuous tests. The
reference volume stays fixed, and only the scalar upper bounds need
to converge. The log densities themselves need not converge.
-/

@[expose] public section
namespace Kahler
open Filter MeasureTheory
open scoped Topology

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The order on finite measures is detected by nonnegative continuous tests. -/
theorem measure_le_of_integral_continuous {μ m : Measure M} [IsFiniteMeasure μ]
    [IsFiniteMeasure m]
    (bound : ∀ f : C(M, ℝ), 0 ≤ f → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂m) : μ ≤ m := by
  obtain ⟨σ, _, le, eq⟩ := exists_measure_above (μ := μ) (WeightedAverage.integral m).toLinearMap
    (fun f hf => (bound f hf).trans_eq (WeightedAverage.integral_apply m f).symm)
  exact le.trans_eq (measure_eq_of_integral_continuous fun f =>
    (eq f).trans (WeightedAverage.integral_apply m f))

/-- A convergent scalar majorant for exponential densities controls
the entire weak limit, without any convergence rate or mass constraint. -/
theorem weak_limit_le_of_exp_density {μ m : Measure M} [IsFiniteMeasure μ] [IsFiniteMeasure m]
    {F : ℕ → M → ℝ} {B : ℕ → ℝ} {C : ℝ}
    (cont : ∀ n, Continuous (F n))
    (lim : Tendsto (fun n => Real.exp (B n)) atTop (𝓝 C))
    (cap : ∀ n x, F n x ≤ B n)
    (weak : ∀ f : C(M, ℝ), Tendsto (fun n => ∫ x, f x
      ∂(m.withDensity fun y => ENNReal.ofReal (Real.exp (F n y)))) atTop (𝓝 (∫ x, f x ∂μ))) :
    μ ≤ ENNReal.ofReal C • m := by
  have hC := ge_of_tendsto' lim (fun n => (Real.exp_pos (B n)).le)
  let := m.smul_finite (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  apply measure_le_of_integral_continuous
  intro f hf
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (weak f) (lim.mul_const (∫ x, f x ∂m)) fun n => ?_
  rw [integral_exp_density (cont n), ← integral_const_mul]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (hf x))
    ((f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (cap n x)) (hf x))

namespace ComplexCover.Potential
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {a : ComplexCover ι κ M}

/-- A vanishing additive error in the log volume ratio incurs no loss
in the weak limit. All volumes use the same chart Haar measure. -/
theorem volume_le_of_ratio_limit (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
    {v : a.Potential} {u : ℕ → a.Potential} {μ : Measure M} [IsFiniteMeasure μ]
    {C : ℝ} {r : ℕ → ℝ} (hC : 0 < C) (lim : Tendsto r atTop (𝓝 0))
    (cap : ∀ n x, v.ratio (u n) x ≤ Real.log C + r n)
    (weak : ∀ f : C(M, ℝ), Tendsto (fun n => ∫ x, f x ∂(u n).volume ν) atTop
      (𝓝 (∫ x, f x ∂μ))) :
    μ ≤ ENNReal.ofReal C • v.volume ν := by
  let := v.volume_finite ν
  refine weak_limit_le_of_exp_density (fun n => v.continuous_ratio (u n)) ?_ cap ?_
  · simpa only [add_zero, Real.exp_log hC] using (lim.const_add (Real.log C)).rexp
  · intro f
    simpa only [← v.volume_ratio ν] using weak f

end ComplexCover.Potential
end Kahler
