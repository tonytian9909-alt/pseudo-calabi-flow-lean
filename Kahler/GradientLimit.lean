module

public import Kahler.GradientCompact
public import Kahler.GradientRecovery
public import Kahler.GradientDirichletLimit

/-! # A smooth limit potential in the moving Dirichlet seminorm

First extract the field, then identify its real potential in the
limit metric. The additive constants enter only via local L² bounds.
Orthogonality is not required in this step.
-/
@[expose] public section
namespace Kahler.ComplexCover.UnitAtlas
open Set Metric Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator

variable {A ι κ M : Type*} [TopologicalSpace A] [CompactSpace A] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [TopologicalSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {a : ComplexCover ι κ M}
  {D : Set A} {b : A → a.Potential} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  (w : a.UnitAtlas) (fam : ∀ i, BallFamily D (fun p => (b p).v i))

include w fam

theorem gradient_limit {V : ℝ} (vol : ∀ t, ((b t).volume ν).real univ = V)
    (solve : BallDbar ν) (hn : 0 < Fintype.card ι)
    {p : ℕ → A} {l : A} (hp : Tendsto p atTop (𝓝 l)) (reg : (b l).Smooth)
    (v : ℕ → a.Test4)
    (mass : ∀ i, ∃ C : ℝ, ∀ n, (∫ z in ball 0 1, ‖(v n).val (a.e i z)‖^2 ∂ν) ≤ C)
    (unit : ∀ n, (b (p n)).dirichlet ν (v n).val = 1)
    (low : Tendsto (fun n => (b (p n)).lichnerowiczEnergy ν (v n).val) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ y : a.Test4, a.SmoothScalar y.val ∧
      (∀ i, DifferentiableOn ℂ ((b l).chartMetricGradient y.val i) (a.e i).source) ∧
      Tendsto (fun n => (b (p (σ n))).dirichlet ν ((v (σ n)).val - y.val)) atTop (𝓝 0) := by
  obtain ⟨σ,mono,Z,lim⟩ := w.holomorphic_gradient_subseq fam vol solve hn p v unit low
  have sub := hp.comp mono.tendsto_atTop
  obtain ⟨y,sm,eq⟩ := w.recover_gradient solve hn (b l) reg Z (b := b ∘ p ∘ σ) (v := v ∘ σ)
    (fun i => (mass i).imp fun _ h j => h (σ j))
    (fun i => (w.metric_limit fam sub i).mono (ball_subset_closedBall.trans (w.inside i))) lim
  refine ⟨σ,mono,y,sm,?_,w.tendsto_dirichlet_sub_of_chart fam ν sub vol (v ∘ σ) y ?_⟩
  · intro i
    have hol : DifferentiableOn ℂ (Z.field i) (a.e i).source :=
      fun x hx => ((Z.smooth i x hx).differentiableAt (by simp)).differentiableWithinAt
    exact hol.congr fun _ hx => eq _ _ hx
  · intro i K inside hk
    refine (lim i K inside hk).congr fun n => setIntegral_congr_fun hk.measurableSet fun x hx => ?_
    rw [eq i x (w.inside i (ball_subset_closedBall (inside hx)))]
    rfl

end Kahler.ComplexCover.UnitAtlas
