module

public import PCF.Flow.ConvergenceObservables
public import Kahler.ChartPotentialBound
public import Kahler.FrameRange
public import Kahler.BoundedFrameTrace

/-! # From the initial-value chart to the Chen–Zheng interior estimates

The same partition measures the global two-jet norm and restricts it to
each outer ball. The background and the moving potential determine both
the trace and the two-sided ellipticity constant.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.CoverModel.Analysis
open Kahler MeasureTheory Set Metric PCF.ParabolicTheory.Higher

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [haar : ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)}
  [CompleteSpace E] [CompleteSpace F] (r : c.Analysis)
  (inside : ∀ i, closedBall 0 2 ⊆ (a.e i).source) (atlas : a.UnitAtlas)

include inside in
theorem total_bound (L : ℝ) :
    ∃ K, ∀ h, r.norms.potential r.norms.α h ≤ L →
      ∀ i, Spatial.Bound r.norms.α (ball 0 2) K 2 ((c.family.u h).v i) := by
  obtain ⟨A,B,_,pos,bd⟩ := c.coordinates.pieces.total_bound c.family.b r.ha r.hl
    zero_lt_two inside c.distance.chartBiLip
  refine ⟨A + B * L,fun h cap i => ?_⟩
  exact (bd (c.family.represents h) (c.potential_c3 h) i).mono Subset.rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left cap pos))

include inside atlas in
/-- All comparison constants are fixed before choosing a trajectory. -/
theorem chartGeometry :
    ChartGeometry c.family r.norms (fun h => c.family.b.ellipticity (c.family.u h)) where
  charts := inside
  c2 := r.total_bound inside
  trace L := by
    obtain ⟨K,bound⟩ := r.total_bound inside L
    obtain ⟨S,cap⟩ := atlas.frame_trace_bound c.family.b r.α K
    exact ⟨S,fun h hh => cap _ (bound h hh)⟩
  compare h _ cap := c.family.b.ellipticity_le (c.family.u h) (by simpa using c.dim) cap
  range D := by
    obtain ⟨lo,hi,lp,hp,H⟩ := c.family.b.ellipticity_range (fun _ => closedBall 0 2)
      (fun _ => isCompact_closedBall _ _) inside D
    exact ⟨⟨lo,hi,lp,hp⟩,fun h hh i y hy => H (c.family.u h) hh i y (ball_subset_closedBall hy)⟩

/-- Quantitative smoothing follows from the common compact restart.
The remaining data are geometric comparisons on the chosen atlas. -/
def higherData : HigherData r where
  ellipticity h := c.family.b.ellipticity (c.family.u h)
  geometry := r.chartGeometry inside atlas
  cover := atlas.cover

end PCF.Flow.CoverModel.Analysis
