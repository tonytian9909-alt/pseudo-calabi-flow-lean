module

public import Kahler.GradientDbar
public import Kahler.MetricBallNorm
import Kahler.ChartArea
import Kahler.Pluripotential.ContactMeasure
import Kahler.VolumeUnits

/-! # From geometric energies to coordinate integrals

The chart measure uses the same Haar normalization as the geometric
volume. Passing from a probability integral to a coordinate integral
costs one factor of total volume and one reciprocal density bound.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Metric Set
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {C D : ℝ}

/-- Transfer an upper bound on a measurable chart region. The lower
density bound is required only on that region. -/
theorem chart_integral_le {i : κ} {Ω : Set (ι → ℂ)} (hΩ : MeasurableSet Ω)
    (sub : Ω ⊆ (a.e i).source) (hC : 0 ≤ C) (hD : 0 < D)
    (lower : ∀ z ∈ Ω, D ≤ b.density i z)
    {g : M → ℝ} (cg : Continuous g) (ng : ∀ x, 0 ≤ g x)
    {F : (ι → ℂ) → ℝ} (nF : ∀ z ∈ Ω, 0 ≤ F z)
    (bound : ∀ z ∈ Ω, F z ≤ C * g (a.e i z)) :
    (∫ z in Ω, F z ∂ν) ≤ C / D * (b.volume ν).real univ * ∫ x, g x ∂b.probability ν := by
  let : Nonempty M := ⟨a.e i 0⟩
  let := b.volume_finite ν
  have ig : Integrable g (b.volume ν) :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have inv := (inv_pos.mpr hD).le
  have dom : (ν.restrict Ω).map (a.e i) ≤
      ENNReal.ofReal D⁻¹ • (b.volume ν).restrict (a.e i).target := by
    rw [b.volume_chart]
    exact Measure.le_iff.mpr fun _ hs => chartMeasure_dominates ν _ hΩ sub inv
      (fun z hz => (inv_mul_cancel₀ hD.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (lower z hz) inv)) hs
  have meas := ((a.e i).continuousOn.mono sub).aemeasurable (μ := ν) hΩ
  have imap := (ig.integrableOn.smul_measure ENNReal.ofReal_ne_top).mono_measure dom
  have cmp := Contact.integral_le inv dom ng ig
  rw [integral_map meas imap.aestronglyMeasurable,
    ← b.inVolumeUnits_probability ν, b.integral_inVolumeUnits] at cmp
  refine (integral_mono_of_nonneg ((ae_restrict_mem hΩ).mono nF)
    ((imap.comp_aemeasurable meas).const_mul C) ((ae_restrict_mem hΩ).mono bound)).trans ?_
  rw [integral_const_mul, div_eq_mul_inv, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left cmp hC

variable (w : a.UnitAtlas) (i : κ) (j : ι)
include w

theorem integral_chartMetricGradient_component_sq {f : M → ℝ} (hf : a.Twice f)
    (hC : 0 < C) (hD : 0 < D)
    (lower : ∀ z ∈ ball 0 1, D ≤ (b.metric i z).det.re)
    (inv : ∀ z ∈ ball 0 1, ((b.metric i z)⁻¹ j j).re ≤ C) :
    (∫ z in ball 0 1, ‖b.chartMetricGradient f i z j‖ ^ 2 ∂ν) ≤
      C / D * (b.volume ν).real univ * b.dirichlet ν f := by
  have sub := ball_subset_closedBall.trans (w.inside i)
  apply b.chart_integral_le ν measurableSet_ball sub hC.le hD lower
    (b.continuous_gradEnergy hf) (b.gradEnergy_nonneg f) (fun _ _ => sq_nonneg _)
  intro z hz
  exact (b.chartMetricGradient_component_sq hf (sub hz) j).trans
    (mul_le_mul_of_nonneg_right (inv z hz) (b.gradEnergy_nonneg f _))

theorem integral_dbarMass_chartMetricGradient (v : a.Test4)
    (hC : 0 < C) (hD : 0 < D)
    (lower : ∀ z ∈ ball 0 1, D ≤ (b.metric i z).det.re)
    (inv : ∀ z ∈ ball 0 1, ((b.metric i z)⁻¹ j j).re ≤ C)
    (tr : ∀ z ∈ ball 0 1, (b.metric i z).trace.re ≤ C) :
    (∫ z in ball 0 1, dbarMass (fun y => b.chartMetricGradient v.val i y j) z ∂ν) ≤
      C ^ 2 / D * (b.volume ν).real univ * b.lichnerowiczEnergy ν v.val := by
  have sub := ball_subset_closedBall.trans (w.inside i)
  apply b.chart_integral_le ν measurableSet_ball sub (sq_nonneg C) hD lower
    (b.continuous_pureHessian v) (b.pureHessian_nonneg v.val) (fun _ _ => dbarMass_nonneg _ _)
  intro z hz
  refine (b.dbarMass_chartMetricGradient (Test4.twice v) (sub hz) j).trans
    (mul_le_mul_of_nonneg_right ?_ (b.pureHessian_nonneg v.val _))
  rw [sq]
  have pos := (Complex.nonneg_iff.mp (b.positive i z (sub hz)).posSemidef.trace_nonneg).1
  exact (mul_le_mul_of_nonneg_left (inv z hz) pos).trans
    (mul_le_mul_of_nonneg_right (tr z hz) hC.le)

end Kahler.ComplexCover.Potential
