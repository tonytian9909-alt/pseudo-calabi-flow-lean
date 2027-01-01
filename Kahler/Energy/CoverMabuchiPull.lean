module

public import Kahler.Energy.CoverMabuchi
public import Kahler.CoverRicciContinuity

/-! # Pullback of the relative Mabuchi energy

The map only needs to transport the reference probability on continuous
tests. Along the segment, the density ratio then transports the moving
probability as well. The Ricci trace at zero and the log ratio at one
recover both endpoint data.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace M]
  {a : ComplexCover ι κ M} {b u b' u' : a.Potential} {f f' : M → ℝ}

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (h : b.Represents u f) (k : b'.Represents u' f') (σ : M → M)
  (hf : f' = f ∘ σ)
  (volume : ∀ test : M → ℝ, Continuous test →
    (∫ x, test (σ x) ∂b'.probability ν) = ∫ x, test x ∂b.probability ν)
  (ratio : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x,
    b'.ratio (b'.segment u' r) x = b.ratio (b.segment u r) (σ x))
  (ricci : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x,
    (b'.frame (b'.segment u' r) x).traceRicci = (b.frame (b.segment u r) (σ x)).traceRicci)

include w h k volume in
/-- A change of background measure transports any metric with the
corresponding log volume ratio. -/
theorem Represents.integral_pull (density : ∀ x, b'.ratio u' x = b.ratio u (σ x))
    (test : M → ℝ) (ct : Continuous test) :
    (∫ x, test (σ x) ∂u'.probability ν) = ∫ x, test x ∂u.probability ν := by
  rw [k.probability_ratio w ν, h.probability_ratio w ν,
    integral_exp_density (b'.continuous_ratio _), integral_exp_density (b.continuous_ratio _)]
  simp_rw [density]
  exact volume _ ((b.continuous_ratio u).rexp.mul ct)

include w h k hf volume ratio

theorem Represents.aubinMabuchi_pull :
    b'.aubinMabuchi ν u' f' = b.aubinMabuchi ν u f := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  rw [segmentMean, segmentMean, hf]
  exact (h.segment hr).integral_pull w ν (k.segment hr) σ volume (ratio r hr) f
    (a.continuous_test (fun i => (h.smooth i).of_le (by norm_num)))

include ricci

theorem Represents.ricciPrimitive_pull :
    b'.ricciPrimitive ν b' u' f' = b.ricciPrimitive ν b u f := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  simp_rw [hf, Function.comp_apply, ricci r hr]
  have cf := a.continuous_test (fun i => (h.smooth i).of_le (by norm_num))
  exact (h.segment hr).integral_pull w ν (k.segment hr) σ volume (ratio r hr)
    (fun x => f x * (b.frame (b.segment u r) x).traceRicci)
    (cf.mul (b.continuous_traceRicci _))

/-- Two-point covariance without a separate hypothesis on either
endpoint, the scalar average, or the normalization of the potentials. -/
theorem Represents.mabuchi_pull : b'.mabuchi ν u' f' = b.mabuchi ν u f := by
  have scalar : b'.meanScalar ν = b.meanScalar ν := by
    have e := ricci 0 (left_mem_Icc.mpr zero_le_one)
    simp only [segment_zero] at e
    simp_rw [meanScalar, e]
    exact volume _ (b.continuous_traceRicci b)
  have entropy : b'.relativeEntropy ν u' = b.relativeEntropy ν u := by
    have e := ratio 1 (right_mem_Icc.mpr zero_le_one)
    simp only [segment_one] at e
    simp_rw [relativeEntropy, e]
    have c := b.continuous_ratio u
    exact volume _ (c.rexp.mul c)
  rw [mabuchi, mabuchi, scalar, entropy,
    h.aubinMabuchi_pull w ν k σ hf volume ratio, h.ricciPrimitive_pull w ν k σ hf volume ratio ricci]

end Kahler.ComplexCover.Potential
