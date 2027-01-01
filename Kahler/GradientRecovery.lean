module

public import Kahler.ResidualCompact
public import Kahler.ScalarPatch

/-! # The holomorphic limit of moving gradients is a gradient

A second use of scalar holomorphic compactness recovers a global
smooth real potential. Only local strong L² convergence of the moving
gradients is required. The original scalar functions can vary by any
constants compatible with the mass bound.
-/
@[expose] public section
namespace Kahler.ComplexCover.UnitAtlas
open Metric Set MeasureTheory Filter
open scoped Topology Matrix.Norms.Operator

variable {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] [TopologicalSpace M]
  [CompactSpace M] {a : ComplexCover ι κ M} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
  (w : a.UnitAtlas)
local notation "W" => (ι → ℂ)

include w

theorem recover_gradient (solve : BallDbar ν) (hn : 0 < Fintype.card ι)
    (k : a.Potential) (hk : k.Smooth) (Z : a.HolomorphicField)
    {b : ℕ → a.Potential} {v : ℕ → a.Test4}
    (mass : ∀ i, ∃ C : ℝ, ∀ n, (∫ z in ball (0 : W) 1, ‖(v n).val (a.e i z)‖^2 ∂ν) ≤ C)
    (metric : ∀ i, TendstoLocallyUniformlyOn (fun n => (b n).metric i) (k.metric i)
      atTop (ball 0 1))
    (lim : ∀ i, ∀ K ⊆ ball 0 1, IsCompact K → Tendsto (fun n => ∫ z in K,
      ‖(b n).chartMetricGradient (v n).val i z - Z.field i z‖^2 ∂ν) atTop (𝓝 0)) :
    ∃ y : a.Test4, a.SmoothScalar y.val ∧
      ∀ i z, z ∈ (a.e i).source → k.chartMetricGradient y.val i z = Z.field i z := by
  obtain ⟨r,hr,lt,covers⟩ := w.inner_cover
  have src (i) := (ball_subset_ball lt.le).trans (ball_subset_closedBall.trans (w.inside i))
  obtain ⟨φ,_,F,reg,diff,conv⟩ :=
    w.local_potential_subseq solve hn k hk Z mass metric lim hr lt
  obtain ⟨u,hu,agree⟩ := scalar_patch covers src (v := fun n => (v (φ n)).val)
    (fun n => a.continuous_test (Test4.twice _)) reg conv
  have du : a.Twice u := fun i => (hu i).of_le (by simp)
  have localEq (i z) (hz : z ∈ ball (0 : W) r) :
      k.chartMetricGradient u i z = Z.field i z := by
    apply Z.gradient_eq_of_holomorphic_residual k hk du (src i hz)
    refine (diff i z hz).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact congrArg (fun t => t - Z.contraction k i y) (agree i hy)
  refine ⟨⟨u,fun i => (hu i).of_le (by simp)⟩,hu,fun i z hi => ?_⟩
  obtain ⟨j,hj,inside⟩ := inner_chart covers src i z
  have target : a.e j (a.tr i j z) ∈ (a.e i).target := by
    rw [show a.e j (a.tr i j z) = a.e i z from (a.tr_local hi hj).eq_of_nhds]
    exact (a.e i).map_source hi
  have e := k.chartMetricGradient_transition du (a.tr_mem hj) target
  have left : a.tr j i (a.tr i j z) = z := (a.tr_left hi hj).eq_of_nhds
  rw [localEq j _ inside, Z.transition _ _ _ (a.tr_mem hj) target, left] at e
  exact e.symm

end Kahler.ComplexCover.UnitAtlas
