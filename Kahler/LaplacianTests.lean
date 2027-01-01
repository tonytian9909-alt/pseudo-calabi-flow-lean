module

public import Kahler.ChartMollify
public import Kahler.SmoothPotential
public import Kahler.CoverApproximation

/-! # Smooth and twice differentiable tests for the transposed Laplacian

Uniform convergence of a test and of its Laplacian suffices for L¹
data. The measure need not be the volume of the metric used to compute
the Laplacian.
-/
@[expose] public section
namespace Kahler
open MeasureTheory

/-- Uniform error in a continuous test costs the L¹ norm of the weight. -/
theorem integral_mul_sub_le_of_uniform {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} {u v w : M → ℝ} (hu : Integrable u μ)
    (hv : Continuous v) (hw : Continuous w) {ε : ℝ} (cap : ∀ x, |v x - w x| ≤ ε) :
    |(∫ x, u x * v x ∂μ) - (∫ x, u x * w x ∂μ)| ≤ (∫ x, ‖u x‖ ∂μ) * ε := by
  have int {g : M → ℝ} (hg : Continuous g) : Integrable (fun x => u x * g x) μ :=
    integrableOn_univ.mp (hu.integrableOn.mul_continuousOn hg.continuousOn isCompact_univ)
  rw [← integral_sub (int hv) (int hw), ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hu.norm.mul_const ε) (ae_of_all _ fun x => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (cap x)) (norm_nonneg _)

namespace ComplexCover.Potential

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential) {μ : Measure M} {u f : M → ℝ}

/-- Test the equation against smooth scalars or all C² functions.
Both integrands use the given measure, without any density assumption. -/
theorem laplacian_test_iff_smooth
    (hu : Integrable u μ) (hf : Integrable f μ) :
    (∀ ξ : a.Test, (∫ x, u x * b.laplacian ξ.val x ∂μ) = ∫ x, ξ.val x * f x ∂μ) ↔
      ∀ ξ : M → ℝ, a.SmoothScalar ξ →
        (∫ x, u x * b.laplacian ξ x ∂μ) = ∫ x, ξ x * f x ∂μ := by
  have twice {ξ : M → ℝ} (hξ : a.SmoothScalar ξ) : a.Twice ξ :=
    fun i => (hξ i).of_le (by simp)
  refine ⟨fun h ξ hξ => h ⟨ξ,twice hξ⟩, fun h ξ => ?_⟩
  by_contra ne
  obtain ⟨ε,he,small⟩ := exists_pos_mul_lt (abs_pos.mpr (sub_ne_zero.mpr ne))
    ((∫ x, ‖u x‖ ∂μ) + ∫ x, ‖f x‖ ∂μ)
  obtain ⟨φ,hφ,val,lap⟩ := a.approximate_laplacians_smooth (fun _ : Unit => b) ξ.property he
  have left := integral_mul_sub_le_of_uniform hu (b.continuous_laplacian (twice hφ))
    (b.continuous_laplacian ξ.property) (lap ())
  have right := integral_mul_sub_le_of_uniform hf (a.continuous_test (twice hφ))
    (a.continuous_val ξ) val
  rw [abs_sub_comm, h φ hφ] at left
  simp_rw [mul_comm (f _) _] at right
  rw [add_mul] at small
  exact small.not_ge ((abs_sub_le _ _ _).trans (add_le_add left right))

end ComplexCover.Potential
end Kahler
