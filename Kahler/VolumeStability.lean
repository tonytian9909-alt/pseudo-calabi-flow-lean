module

public import Kahler.LinearizedTest
public import Kahler.Energy.CoverAubinCocycleSegment
import Kahler.TraceKernel
import Kahler.TraceOrder
import Kahler.CoverLengthTrace
import Kahler.VolumeUnits
import Kahler.LichnerowiczEnergy

/-! # Weak stability of the Kähler volume in the uniform norm

A fixed continuous form is dominated in both signs by the background
metric. After taking a moving trace the majorant has constant integral
along the whole class. Applying this to the Hessian of a fixed test gives
a Lipschitz estimate with no ellipticity or derivative bounds on either
endpoint potential.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open MeasureTheory Set Matrix
open scoped ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [CompactSpace M] {a : ComplexCover ι κ M} (b : a.Potential)

/-- The constant depends only on the reference metric and test form.
The metric used for contraction can be arbitrary. -/
theorem abs_formTrace_le_trace (T : a.Form) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : a.Potential) (x : M),
      |k.formTrace T x| ≤ B * Wedge.trace (b.frame k x).w := by
  obtain ⟨B,hB,h⟩ := b.form_bounds T
  refine ⟨B,hB,fun k x => abs_le.mpr ?_⟩
  obtain ⟨lo,hi⟩ := h _ _ (a.point_mem x)
  have l := k.trace_metric_nonneg x lo
  have u := k.trace_metric_nonneg x hi
  rw [mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul, ← b.frame_T_center k, b.frame_T_re] at l
  rw [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, ← b.frame_T_center k, b.frame_T_re] at u
  exact ⟨neg_le_iff_add_nonneg.mpr l,sub_nonneg.mp u⟩

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  {u v : a.Potential} {φ ψ g : M → ℝ} {δ B : ℝ}

include w

/-- Taking the derivative at a mean-value point and using Green symmetry
moves both differentiations onto the fixed test. -/
theorem probability_change_of_trace (hg : a.Twice g) (hB : 0 ≤ B)
    (bound : ∀ (k : a.Potential) (x : M), |k.laplacian g x| ≤ B * Wedge.trace (b.frame k x).w)
    (hu : b.Represents u φ) (hv : b.Represents v ψ) (hδ : 0 ≤ δ)
    (close : ∀ x, |φ x - ψ x| ≤ δ) :
    |(∫ x, g x ∂u.probability ν) - (∫ x, g x ∂v.probability ν)| ≤
      (B * Fintype.card ι) * δ := by
  have cg := a.continuous_test hg
  have dv := hv.diff hu
  rcases isEmpty_or_nonempty M with empty | inhabited
  · simp only [integral_of_isEmpty, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hB (Nat.cast_nonneg _)) hδ
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (v.segmentMean ν u g)
    (fun t => -(v.segment u t).pairing ν g (φ - ψ)) zero_lt_one
    (dv.segmentMean_continuous w ν cg) (fun _ ht => dv.segmentMean_deriv w ν cg ht)
  simp only [sub_zero, div_one, segmentMean, segment_one, segment_zero] at eq
  rw [← eq, (v.segment u t).pairing_comm w ν hg dv.twice, pairing, neg_neg, ← Real.norm_eq_abs]
  let k := v.segment u t
  have p := hv.between hu (Ioo_subset_Icc_self ht)
  have mean : (∫ x, Wedge.trace (b.frame k x).w ∂k.probability ν) = Fintype.card ι :=
    (p.diff b.represents_self).mean_trace w ν
  have integ := (b.continuous_trace_frame k).integrable_of_hasCompactSupport
    (μ := k.probability ν) (HasCompactSupport.of_compactSpace _)
  refine (norm_integral_le_of_norm_le ((integ.const_mul B).const_mul δ)
    (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (close x) (bound k x) (abs_nonneg _) hδ
  · rw [integral_const_mul, integral_const_mul, mean, mul_comm δ]

theorem probability_stability_twice (hg : a.Twice g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v : a.Potential} {φ ψ : M → ℝ},
      b.Represents u φ → b.Represents v ψ → ∀ {δ : ℝ}, 0 ≤ δ → (∀ x, |φ x - ψ x| ≤ δ) →
      |(∫ x, g x ∂u.probability ν) - (∫ x, g x ∂v.probability ν)| ≤ C * δ := by
  obtain ⟨B,hB,bound⟩ := b.abs_formTrace_le_trace (Form.hess g hg)
  exact ⟨B * Fintype.card ι, mul_nonneg hB (Nat.cast_nonneg _),
    fun {_ _ _ _} hu hv {_} hδ h => b.probability_change_of_trace w ν hg hB bound hu hv hδ h⟩

theorem probability_stability (g : a.Test4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v : a.Potential} {φ ψ : M → ℝ},
      b.Represents u φ → b.Represents v ψ → ∀ {δ : ℝ}, 0 ≤ δ → (∀ x, |φ x - ψ x| ≤ δ) →
      |(∫ x, g.val x ∂u.probability ν) - (∫ x, g.val x ∂v.probability ν)| ≤ C * δ :=
  b.probability_stability_twice w ν (Test4.twice g)

/-- For unnormalized volumes the extra factor is the mass of the
reference class in the chosen Haar unit. -/
theorem volume_stability_twice (hg : a.Twice g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v : a.Potential} {φ ψ : M → ℝ},
      b.Represents u φ → b.Represents v ψ → ∀ {δ : ℝ}, 0 ≤ δ → (∀ x, |φ x - ψ x| ≤ δ) →
      |(∫ x, g x ∂u.volume ν) - (∫ x, g x ∂v.volume ν)| ≤ C * δ := by
  obtain ⟨C,hC,bound⟩ := b.probability_stability_twice w ν hg
  have mass : 0 ≤ b.referenceMass ν := measureReal_nonneg
  refine ⟨b.referenceMass ν * C,mul_nonneg mass hC,?_⟩
  intro u v φ ψ hu hv δ hδ close
  rcases isEmpty_or_nonempty M with empty | inhabited
  · simp only [integral_of_isEmpty, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg mass hC) hδ
  have mu : b.referenceMass ν = u.referenceMass ν := hu.mass_real w ν
  have mv : b.referenceMass ν = v.referenceMass ν := hv.mass_real w ν
  rw [← u.inVolumeUnits_probability ν, ← v.inVolumeUnits_probability ν,
    u.integral_inVolumeUnits, v.integral_inVolumeUnits, ← mu, ← mv, ← mul_sub,
    abs_mul, abs_of_nonneg mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound hu hv hδ close) mass

theorem volume_stability (g : a.Test4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v : a.Potential} {φ ψ : M → ℝ},
      b.Represents u φ → b.Represents v ψ → ∀ {δ : ℝ}, 0 ≤ δ → (∀ x, |φ x - ψ x| ≤ δ) →
      |(∫ x, g.val x ∂u.volume ν) - (∫ x, g.val x ∂v.volume ν)| ≤ C * δ :=
  b.volume_stability_twice w ν (Test4.twice g)

end Kahler.ComplexCover.Potential
