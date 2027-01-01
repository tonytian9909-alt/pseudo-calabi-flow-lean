module

public import Kahler.ShiftedL2
public import Kahler.TestForm
public import Kahler.LinearizedPotential
import Kahler.DetPencil

/-! # Linearization of the volume ratio and formal symmetry

Both the background and the metric being varied are arbitrary. We use
the ratio of their unnormalized volume forms. Only the background
volume is normalized in the integral identities, so no equality of
Kähler classes or total masses is needed.
-/

@[expose] public section
namespace LCMA
open Kahler Kahler.ComplexCover MatrixCalculus MeasureTheory Filter
open scoped Topology ComplexOrder

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
    {a : ComplexCover ι κ M} (b g : a.Potential)

/-- Jacobi's formula for the ratio, in any chart containing the point.
This is the derivative of the density itself, before taking a logarithm. -/
theorem lcmaTest_chart_deriv (ξ : a.Test) {i : κ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) :
    HasDerivAt (fun t : ℝ =>
      (g.metric i y + t • a.hessian ξ.val i y).det.re / (b.metric i y).det.re)
      (b.lcmaTest g ξ (a.e i y)) 0 := by
  rw [b.lcmaTest_apply, b.exp_ratio g hy, g.laplacian_chart ξ.property hy,
    div_mul_eq_mul_div]
  exact (det_pencil_deriv _ _ (g.metric_det_pos hy)).div_const _

private theorem testForm_scale (ξ : a.Test) (t : ℝ) {i : κ} {y : ι → ℂ}
    (hy : y ∈ (a.e i).source) :
    a.testForm g.metric (t • ξ.val) i y = g.metric i y + t • a.hessian ξ.val i y := by
  have d := (PotentialChart.smooth_complexify (ξ.property i)).contDiffAt
    ((a.e i).open_source.mem_nhds hy)
  refine congrArg (g.metric i y + ·) ?_
  simpa only [zero_mul, add_zero, zero_smul] using!
    ComplexHessian.gram_real_linear ComplexCoordinates.X ComplexCoordinates.Y t 0 d d

/-- For each fixed direction there is a two-sided interval of admissible
variations, simultaneous over every chart and every point. -/
theorem lcmaTest_eventually_positive [CompactSpace M] (ξ : a.Test) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i y, y ∈ (a.e i).source →
      (a.testForm g.metric (t • ξ.val) i y).PosDef := by
  obtain ⟨C,_,cap⟩ := g.form_bounds (Form.hess ξ.val ξ.property)
  have small : ∀ᶠ t : ℝ in 𝓝 0, |t| * C < 1 :=
    (isOpen_lt (continuous_id.abs.mul continuous_const) continuous_const).mem_nhds (by simp)
  filter_upwards [small] with t ht i y hy
  rw [testForm_scale g ξ t hy]
  exact affine_positive (g.positive i y hy) (cap i y hy) ht

/-- Pointwise directional derivative of the global volume ratio on
the entire C² test space. -/
theorem lcmaTest_volume_deriv (ξ : a.Test) (x : M) :
    HasDerivAt (fun t : ℝ => b.detRatio (a.testForm g.metric (t • ξ.val)) x)
      (b.lcmaTest g ξ x) 0 := by
  have d := lcmaTest_chart_deriv b g ξ (a.point_mem x)
  rw [a.point_eq] at d
  apply d.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  simp only [Potential.detRatio, testForm_scale g ξ t (a.point_mem x)]

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]
    (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

/-- Change of measure for the test pairing before normalization. -/
theorem lcmaTest_transfer (ξ : a.Test) (v : M → ℝ) :
    (∫ x, v x * b.lcmaTest g ξ x ∂b.volume ν) =
      ∫ x, v x * g.laplacian ξ.val x ∂g.volume ν := by
  rw [b.volume_ratio ν g, integral_exp_density (b.continuous_ratio g)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

variable [CompactSpace M]
include w

/-- Formal symmetry in the fixed probability measure. -/
theorem lcmaTest_symm (ξ η : a.Test) :
    (∫ x, η.val x * b.lcmaTest g ξ x ∂b.probability ν) =
      ∫ x, ξ.val x * b.lcmaTest g η x ∂b.probability ν := by
  simp only [Potential.probability, integral_smul_measure, lcmaTest_transfer,
    g.integral_laplacian_symm ξ.property η.property w ν]

theorem lcmaTest_mean (ξ : a.Test) :
    (∫ x, b.lcmaTest g ξ x ∂b.probability ν) = 0 := by
  have h := lcmaTest_transfer b g ν ξ (fun _ => 1)
  simp only [one_mul, g.integral_laplacian w ν ξ.property] at h
  rw [Potential.probability, integral_smul_measure, h, smul_zero]

/-- The Dirichlet integral is measured with the moving volume and
divided by the mass of the background. -/
theorem lcmaTest_energy (ξ : a.Test) :
    (∫ x, ξ.val x * b.lcmaTest g ξ x ∂b.probability ν) =
      -((b.volume ν Set.univ)⁻¹.toReal * ∫ x, g.gradEnergy ξ.val x ∂g.volume ν) := by
  rw [Potential.probability, integral_smul_measure, lcmaTest_transfer,
    g.integral_gradEnergy ξ.property w ν, smul_neg, smul_eq_mul]

end LCMA
