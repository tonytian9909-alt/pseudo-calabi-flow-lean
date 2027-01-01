module

public import Kahler.GradientChartIntegral
public import Kahler.ChartPeak

/-! # Local mass of moving-mean-zero functions

Choose the Poincaré constant and the chart density lower bound before
the moving metric and the test. No Hessian or Ricci bound is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Set Metric MeasureTheory

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [MetricSpace M]
  [CompactSpace M] [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  {a : ComplexCover ι κ M} (b : a.Potential)
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] (part : a.Partition) (w : a.UnitAtlas)

include w

theorem chart_sq_of_moving_mean (hp : UniformMovingPoincare (b.energyFamily part ν))
    (B : ℝ) (i : κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : a.Potential} {φ v : M → ℝ}, b.Represents u φ →
      (∀ x, |b.ratio u x| ≤ B) → a.Twice v → (∫ x, v x ∂u.probability ν) = 0 →
      (∫ z in ball 0 1, ‖v (a.e i z)‖^2 ∂ν) ≤ C * u.dirichlet ν v := by
  obtain ⟨P,hP,base⟩ := b.background_sq_of_moving_mean part ν hp B
  obtain ⟨D,hD,lo⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).exists_forall_le'
    ((b.continuous_density i).mono (w.inside i)) (fun z hz => b.density_pos i z (w.inside i hz))
  have pos : 0 ≤ (1 / D) * (b.volume ν).real univ :=
    mul_nonneg (div_nonneg zero_le_one hD.le) measureReal_nonneg
  refine ⟨_,mul_nonneg pos hP,fun {u φ v} rep upper hv mean => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (base rep upper hv mean) pos)
  refine b.chart_integral_le ν measurableSet_ball (ball_subset_closedBall.trans (w.inside i))
    zero_le_one hD (fun z hz => lo z (ball_subset_closedBall hz))
    ((a.continuous_test hv).pow 2) (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_
  intro z _
  simp [Real.norm_eq_abs]

end Kahler.ComplexCover.Potential
