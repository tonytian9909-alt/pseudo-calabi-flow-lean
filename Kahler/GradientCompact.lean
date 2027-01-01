module

public import Kahler.AtlasMetricBounds
public import Kahler.HolomorphicField
public import Kahler.GradientChartIntegral

/-! # Compactness for gradients of small pure Hessian energy

The field estimates are independent of the mean of the tests. A fixed
Haar measure is used for all charts and all members of the family.
-/
@[expose] public section
namespace Kahler.ComplexCover.UnitAtlas
open Set Metric Filter MeasureTheory
open scoped Topology

variable {A ι κ M : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [TopologicalSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  {D : Set A} {b : A → a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  (w : a.UnitAtlas) (fam : ∀ i, BallFamily D (fun p => (b p).v i))

include w fam

theorem holomorphic_gradient_subseq {V : ℝ} (mass : ∀ t, ((b t).volume ν).real univ = V)
    (solve : BallDbar ν) (hn : 0 < Fintype.card ι) (p : ℕ → A) (v : ℕ → a.Test4)
    (unit : ∀ n, (b (p n)).dirichlet ν (v n).val = 1)
    (low : Tendsto (fun n => (b (p n)).lichnerowiczEnergy ν (v n).val) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Y : a.HolomorphicField,
      ∀ i, ∀ K ⊆ ball 0 1, IsCompact K →
        Tendsto (fun n => ∫ x in K, ‖(b (p (σ n))).chartMetricGradient
          (v (σ n)).val i x - Y.field i x‖^2 ∂ν) atTop (𝓝 0) := by
  choose C m hc hm bound using w.metric_bounds fam
  let F i n := (b (p n)).chartMetricGradient (v n).val i
  refine w.holomorphic_subseq solve hn (B := fun i j => C i j / m i j * V) (F := F)
    (fun i n _ hx => (b (p n)).contDiffAt_chartMetricGradient (Test4.twice _) (w.inside i hx))
    (fun _ _ _ hi hj n => (b (p n)).chartMetricGradient_transition (Test4.twice _) hi hj) ?_ ?_
  · intro i j n
    have cap := (b (p n)).integral_chartMetricGradient_component_sq ν w i j
      (Test4.twice (v n)) (hc i j) (hm i j) (fun x h => (bound i j (p n) x h).2.2)
      (fun x h => (bound i j (p n) x h).2.1)
    rwa [mass,unit,mul_one] at cap
  · intro i j
    refine squeeze_zero (fun n => integral_nonneg fun _ => dbarMass_nonneg _ _)
      (g := fun n => C i j ^ 2 / m i j * V *
        (b (p n)).lichnerowiczEnergy ν (v n).val) ?_
      (by simpa only [mul_zero] using low.const_mul (C i j ^ 2 / m i j * V))
    intro n
    have cap := (b (p n)).integral_dbarMass_chartMetricGradient ν w i j (v n)
      (hc i j) (hm i j) (fun x h => (bound i j (p n) x h).2.2)
      (fun x h => (bound i j (p n) x h).2.1) (fun x h => (bound i j (p n) x h).1)
    rwa [mass] at cap

end Kahler.ComplexCover.UnitAtlas
