module

public import PCF.CkAlphaEstimate.HigherAtlas
public import Kahler.MetricBallNorm
import Kahler.DirectionalNorm

/-! # Reading the Cᵏ potential size from the interior Schauder estimates -/
@[expose] public section
noncomputable section
namespace PCF.ParabolicTheory.Higher
open Kahler Spatial ContinuationEstimates Set Metric Filter
open scoped ContDiff Topology

variable {H M κ : Type*} [MetricSpace M] {n : ℕ} {a : ComplexCover (Fin n) κ M}
  {c : CoverFamily a H} {N : Norms H n} {e : H → ℝ}

/-- Size of the global potential, with the fixed background removed. -/
def chartSize (c : CoverFamily a H) (k : ℕ) (h : H) :=
  ballNorm (a.localScalar (c.φ h)) k

theorem ChartGeometry.unitAtlas (d : ChartGeometry c N e)
    (cover : ∀ x, ∃ i, ∃ z ∈ ball 0 1, a.e i z = x) : a.UnitAtlas :=
  ⟨fun i => (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2)).trans (d.charts i),cover⟩

variable [Finite κ]

/-- Only the order and the background enter the additive term. -/
theorem ChartGeometry.norms (d : ChartGeometry c N e) (w : a.UnitAtlas)
    (bg : c.b.Smooth) (smooth : ∀ h, a.SmoothScalar (c.φ h)) :
    ChartNorms c N (chartSize c) e where
  toChartGeometry := d
  read k C := by
    have hb := w.potential bg
    refine ⟨max 0 C + ballNorm c.b.v k,fun h cap => ?_⟩
    have hu := w.potential (bg.of_represents (c.represents h) (smooth h))
    refine ballNorm_le (add_nonneg (le_max_left _ _) (hb.nonneg _)) fun i j hj x hx => ?_
    have eq : a.localScalar (c.φ h) i =ᶠ[𝓝 x] (c.u h).v i - c.b.v i := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (c.represents h i y (w.inside i (ball_subset_closedBall hy))).symm
    rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_sub_apply
      ((hu.at_ball i hx).of_le (by simp)) ((hb.at_ball i hx).of_le (by simp))]
    exact (norm_sub_le _ _).trans (add_le_add
      (((cap i).iterated isOpen_ball (fun _ hy => hu.at_ball i hy) (hj.trans (by omega)) hx).trans
        (le_max_right _ _)) (hb.le i hj hx))

end PCF.ParabolicTheory.Higher
