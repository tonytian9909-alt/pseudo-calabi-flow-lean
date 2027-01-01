module

public import Kahler.GradientHolomorphic

/-! # Centering tests without changing their derivatives

The centering metric may be the limit of the measuring metrics.
Consequently subtracting one mean preserves all Dirichlet distances
to the test, including distances taken before passing to the limit.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open MeasureTheory ComplexHessian

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  {a : ComplexCover ι κ M}

namespace Potential
variable (k : a.Potential)

private theorem pull_dz_sub_const (v : M → ℝ) (c : ℝ) (x : M) (X Y : ι → ℂ) :
    dz X Y (k.pull k (fun y => v y - c) x) = dz X Y (k.pull k v x) := by
  have h : k.pull k (fun y => v y - c) x = fun z => k.pull k v x z - (c : ℂ) :=
    funext fun _ => Complex.ofReal_sub _ _
  funext z
  simp only [h, dz, fderiv_sub_const]

theorem gradEnergy_sub_const (v : M → ℝ) (c : ℝ) :
    k.gradEnergy (fun y => v y - c) = k.gradEnergy v := by
  funext x
  simp only [gradEnergy, NormalPair.movingPairing, Wedge.metric, ScalarHessian.grad,
    k.pull_dz_sub_const]

theorem pureHessian_sub_const (v : M → ℝ) (c : ℝ) :
    k.pureHessian (fun y => v y - c) = k.pureHessian v := by
  funext x
  simp only [pureHessian, NormalPair.pureEnergy, NormalPair.component, k.pull_dz_sub_const]

end Potential

variable [Fintype κ] [MeasurableSpace M] [BorelSpace M]

def Test4.center (v : a.Test4) (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    a.Test4 := v - Test4.const a (∫ x, v.val x ∂b.probability ν)

namespace Potential
variable (k b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
  (u v : a.Test4)

theorem mean_center [CompactSpace M] [Nonempty M] :
    (∫ x, (Test4.center v b ν).val x ∂b.probability ν) = 0 := by
  have int := (a.continuous_test (Test4.twice v)).integrable_of_hasCompactSupport
    (μ := b.probability ν) (HasCompactSupport.of_compactSpace _)
  change (∫ x, v.val x - (∫ y, v.val y ∂b.probability ν) ∂b.probability ν) = 0
  rw [integral_sub int (integrable_const _), integral_const]
  simp

theorem chartMetricGradient_center (i : κ) :
    k.chartMetricGradient (Test4.center v b ν).val i = k.chartMetricGradient v.val i := by
  have h : (Test4.center v b ν).val ∘ a.e i =
      fun z => (v.val ∘ a.e i) z - (∫ y, v.val y ∂b.probability ν) := rfl
  funext z
  rw [chartMetricGradient, h, fderiv_sub_const]
  rfl

theorem dirichlet_center :
    k.dirichlet ν (Test4.center v b ν).val = k.dirichlet ν v.val := by
  change k.dirichlet ν (fun y => v.val y - ∫ x, v.val x ∂b.probability ν) = _
  rw [dirichlet, k.gradEnergy_sub_const]
  rfl

theorem dirichlet_sub_center :
    k.dirichlet ν (u.val - (Test4.center v b ν).val) = k.dirichlet ν (u.val - v.val) := by
  have h : u.val - (Test4.center v b ν).val =
      fun y => (u.val - v.val) y - -(∫ x, v.val x ∂b.probability ν) := by
    funext y
    change u.val y - (v.val y - ∫ x, v.val x ∂b.probability ν) = (u.val y - v.val y) - -_
    ring
  rw [h, dirichlet, k.gradEnergy_sub_const]
  rfl

theorem lichnerowiczEnergy_center :
    k.lichnerowiczEnergy ν (Test4.center v b ν).val = k.lichnerowiczEnergy ν v.val := by
  change k.lichnerowiczEnergy ν (fun y => v.val y - ∫ x, v.val x ∂b.probability ν) = _
  rw [lichnerowiczEnergy, k.pureHessian_sub_const]
  rfl

end Potential
end Kahler.ComplexCover
