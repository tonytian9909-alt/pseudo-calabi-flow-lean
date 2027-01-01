module

public import Kahler.CenteredL2
public import Kahler.ShiftedL2

/-! # The positive linearized operator on mean-zero tests

Density weighting converts integration in the background probability to
integration in the moving metric. Its Laplacian already has zero mean,
so centering preserves the operator and its Dirichlet pairing.
-/

@[expose] public section
noncomputable section
namespace Kahler
open MeasureTheory
open scoped RealInnerProductSpace

/-- Removing a constant mode leaves pairings with mean-zero vectors unchanged. -/
theorem inner_centerL2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (u : ↥(centeredL2 μ)) (v : Lp ℝ 2 μ) :
    ⟪u, centerL2 μ v⟫ = ⟪u.val, v⟫ := by
  have hz : ⟪Lp.const 2 μ (1 : ℝ), u.val⟫ = 0 := u.property
  have scale (c : ℝ) : Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℝ) :=
    congrArg (Lp.const 2 μ) (mul_one c).symm
  change ⟪u.val, (centerL2 μ v).val⟫ = _
  rw [centerL2_val, inner_sub_right, scale, real_inner_smul_right,
    real_inner_comm (Lp.const 2 μ (1 : ℝ)), hz, mul_zero, sub_zero]

namespace ComplexCover.Potential

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  {a : ComplexCover ι κ X}

def centeredTest (b : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    a.Test →ₗ[ℝ] ↥(centeredL2 (b.probability ν)) :=
  (centerL2 (b.probability ν)).toLinearMap.comp (b.testL2 ν)

def centeredOperator (b g : a.Potential) (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] :
    a.Test →ₗ[ℝ] ↥(centeredL2 (b.probability ν)) :=
  (centerL2 (b.probability ν)).toLinearMap.comp (-b.lcmaL2 g ν)

variable {b g : a.Potential} {φ : X → ℝ} (rep : b.Represents g φ) (w : a.Partition)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure]
include rep w

theorem Represents.centeredOperator_val (ξ : a.Test) :
    (b.centeredOperator g ν ξ).val = -b.lcmaL2 g ν ξ := by
  have mean := g.mean_lap w ν ξ.property
  rw [rep.probability_ratio w ν, integral_exp_density (b.continuous_ratio g)] at mean
  change (centerL2 (b.probability ν) (-b.lcmaL2 g ν ξ)).val = _
  rw [map_neg]
  change -(centerL2 (b.probability ν) (b.lcmaL2 g ν ξ)).val = _
  rw [centerL2_val, integral_congr_ae (b.lcmaL2_ae g ν ξ), mean, map_zero, sub_zero]

theorem Represents.centeredOperator_inner (ξ η : a.Test) :
    ⟪b.centeredOperator g ν ξ, b.centeredTest ν η⟫ = g.pairing ν η.val ξ.val := by
  change ⟪b.centeredOperator g ν ξ, centerL2 (b.probability ν) (b.testL2 ν η)⟫ = _
  rw [inner_centerL2, rep.centeredOperator_val w ν, inner_neg_left,
    rep.lcmaL2_inner w ν, neg_neg]

end ComplexCover.Potential
end Kahler
