module

public import Kahler.CoverBochner
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Lichnerowicz quadratic form of a real smooth test

The pure Hessian, Laplacian and Ricci pairing are computed in the
same metric and with its probability volume. These identities do not
use a path of metrics, or assume that the metric is critical.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

omit [DecidableEq ι] in
theorem Test4.twice (v : a.Test4) : a.Twice v.val :=
  fun i => (v.property i).of_le (by norm_num)

namespace Potential
variable (b : a.Potential) (v : a.Test4)

theorem twice_laplacian : a.Twice (b.laplacian v.val) :=
  b.smooth_laplacian le_rfl (fun i => (v.property i).of_le (by norm_num))

theorem continuous_hessianPair (z : a.Test4) : Continuous (b.hessianPair v.val z.val) :=
  (Form.testHess v).continuous_contraction (Form.testHess z) b

theorem continuous_pureHessian : Continuous (b.pureHessian v.val) := by
  have hq := b.twice_laplacian v
  have hg := b.twice_gradEnergy (f := v.val) (fun i => (v.property i).of_le (by norm_num))
  have hp : a.Twice (v.val * b.laplacian v.val) := fun i => ((Test4.twice v) i).mul (hq i)
  have h := ((((b.continuous_laplacian hg).sub (b.continuous_laplacian hp)).add
    ((a.continuous_test (Test4.twice v)).mul (b.continuous_laplacian hq))).add
    ((b.continuous_laplacian (Test4.twice v)).pow 2)).sub (b.continuous_hessianPair v v)
  exact (h.sub (b.continuous_formGradient (Form.ricci b) (Test4.twice v))).congr
    (fun x => (b.bochner v x).symm)

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (w : a.Partition) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]

def lichnerowiczEnergy (f : M → ℝ) := ∫ x, b.pureHessian f x ∂b.probability ν

omit [CompactSpace M] in
theorem lichnerowiczEnergy_nonneg (f : M → ℝ) : 0 ≤ b.lichnerowiczEnergy ν f :=
  integral_nonneg (b.pureHessian_nonneg f)

include w

theorem integral_bilaplacian (v : a.Test4) :
    (∫ x, v.val x * b.laplacian (b.laplacian v.val) x ∂b.probability ν) =
      ∫ x, (b.laplacian v.val x)^2 ∂b.probability ν := by
  simp only [probability, integral_smul_measure,
    b.integral_laplacian_symm (b.twice_laplacian v) (Test4.twice v) w ν, sq]

theorem lichnerowicz_formula [Nonempty M] (v : a.Test4) :
    b.lichnerowiczEnergy ν v.val = (∫ x, (b.laplacian v.val x)^2 ∂b.probability ν) -
      ∫ x, b.formGradient (Form.ricci b) v.val x ∂b.probability ν := by
  have int {f : M → ℝ} (h : Continuous f) : Integrable f (b.probability ν) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq := b.twice_laplacian v
  have hg := b.twice_gradEnergy (f := v.val) (fun i => (v.property i).of_le (by norm_num))
  have hp : a.Twice (v.val * b.laplacian v.val) := fun i => ((Test4.twice v) i).mul (hq i)
  have i₁ := int (b.continuous_laplacian hg)
  have i₂ := int (b.continuous_laplacian hp)
  have i₃ := int ((a.continuous_test (Test4.twice v)).mul (b.continuous_laplacian hq))
  have i₄ := int ((b.continuous_laplacian (Test4.twice v)).pow 2)
  have i₅ := int (b.continuous_hessianPair v v)
  have i₆ := int (b.continuous_formGradient (Form.ricci b) (Test4.twice v))
  have mixed : (∫ x, b.hessianPair v.val v.val x ∂b.probability ν) =
      ∫ x, (b.laplacian v.val x)^2 ∂b.probability ν := by
    rw [probability, integral_smul_measure, integral_smul_measure, b.integral_hessian_sq w ν v.property]
  unfold lichnerowiczEnergy
  simp_rw [b.bochner v]
  erw [integral_sub ((((i₁.sub i₂).add i₃).add i₄).sub i₅) i₆,
    integral_sub (((i₁.sub i₂).add i₃).add i₄) i₅, integral_add ((i₁.sub i₂).add i₃) i₄,
    integral_add (i₁.sub i₂) i₃, integral_sub i₁ i₂]
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [b.mean_lap w ν hg, b.mean_lap w ν hp,
    b.integral_bilaplacian w ν v, mixed]
  ring

end Potential
end Kahler.ComplexCover
