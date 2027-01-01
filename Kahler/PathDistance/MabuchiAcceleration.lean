module

public import Kahler.MetricGradient
public import Kahler.SmoothKahlerPath
import Kahler.JointHessian

/-! # Complex and real conventions for the Mabuchi geodesic equation

The real metric is twice the real part of the Hermitian pairing.
Its squared gradient norm therefore contributes a factor of two.
Both equations use the perturbed coefficients in the original charts.
-/
@[expose] public section
namespace Kahler
open ComplexCoordinates
open scoped ComplexOrder
open PotentialChart (complexify)
open ScalarHessian (grad)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MatrixCalculus

/-- Raise the real differential using the same Hermitian matrix that
contracts the rank-one tensor of the complex differential. -/
theorem trace_eq_half_metricGradient_sq {G : Matrix ι ι ℂ}
    {F : (ι → ℂ) → ℝ} {y : ι → ℂ} (hg : G.PosDef) (hf : DifferentiableAt ℝ F y) :
    (MixedGradient.tensor (grad X Y (complexify F) y) * G⁻¹).trace.re =
      let B := realMetricForm G
      let v := metricGradient B (fderiv ℝ F y)
      B v v / 2 := by
  obtain ⟨w,hw,pair⟩ := velocity_dual hg (grad X Y (complexify F) y)
  have eq : metricGradient (realMetricForm G) (fderiv ℝ F y) = w := by
    refine metricGradient_eq (realMetricForm_pos hg) fun v => ?_
    rw [realMetricForm_apply,hw,fderiv_real_apply hf]
  dsimp only
  rw [eq,realMetricForm_apply,hw,pair,mul_div_cancel_left₀ _ two_ne_zero]

end MatrixCalculus

namespace ComplexCover.Form
open Set TimeIntegral MatrixCalculus

variable {κ M : Type*} [TopologicalSpace M] {a : ComplexCover ι κ M}

/-- Complex convention with the squared norm of ∂φ̇. -/
def MabuchiEquation (G : a.Form) (φ : ℝ → M → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i y, y ∈ (a.e i).source →
    speed (speed φ) t (a.e i y) =
      (MixedGradient.tensor (grad X Y (complexify (speed φ t ∘ a.e i)) y) *
        (a.testForm G.coeff (φ t) i y)⁻¹).trace.re

/-- Chen's real convention with half the squared norm of ∇φ̇. -/
def ChenEquation (G : a.Form) (φ : ℝ → M → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ i y, y ∈ (a.e i).source →
    speed (speed φ) t (a.e i y) =
      let B := realMetricForm (a.testForm G.coeff (φ t) i y)
      let v := metricGradient B (fderiv ℝ (speed φ t ∘ a.e i) y)
      B v v / 2

namespace SmoothPath
variable {G : a.Form} {φ : ℝ → M → ℝ} (p : G.SmoothPath φ)
include p

theorem smooth_speed (t : ℝ) : a.SmoothScalar (speed φ t) := by
  unfold speed
  simpa only [derivWithin_univ] using
    time_velocity_smooth (a := a) (U := φ) uniqueDiffOn_univ p.charts t (mem_univ t)

/-- Joint smoothness on the whole line gives the spatial differential
of the velocity also at the two endpoints. -/
theorem mabuchiEquation_iff_chenEquation : G.MabuchiEquation φ ↔ G.ChenEquation φ := by
  unfold MabuchiEquation ChenEquation
  refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun i =>
    forall_congr' fun y => forall_congr' fun hy => ?_
  have df : DifferentiableAt ℝ (speed φ t ∘ a.e i) y :=
    ((p.smooth_speed t i).contDiffAt ((a.e i).open_source.mem_nhds hy)).differentiableAt
      (by simp)
  rw [trace_eq_half_metricGradient_sq (p.positive t i y hy) df]

end SmoothPath
end ComplexCover.Form
end Kahler
