module

public import PCF.StaticEstimates.StaticLCMA
public import LCMA.TraceRegularity
import Mathlib.Tactic.NormNum

/-! # From a compact Kähler background to normalized weak solutions

The projected solve and moving Poincaré bound used to construct the
Green operator are already available for the weak modulus estimates.
No additional literature hypothesis or flow data are needed.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory NormalizedChart

theorem LCMAReferences.sources {X κ : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [Fintype κ] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    {a : ComplexCover (Fin n) κ X} {b : a.Potential}
    (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (ref : LCMAReferences b)
    (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n) :
    LCMA.UniformSourceEstimates a.cutoffs ν b := by
  let := hd.connected
  have pos : (0:ℝ) < 1/2 := by norm_num
  have lt : (1:ℝ)/2 < 1 := by norm_num
  let c := chart b ν hd hb hn pos lt
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := ‹Nonempty X›
  have sm := smoothGeometry ν b hd hb hn pos lt
  have sol := ref.chart_solvable ν hd hb hn pos lt
  have pi := (ref.sobolev.full a.cutoffs ν hd hb (Fintype.card_fin n) hn).1
  exact (ref.regularity ν hd hb hn).withSources pi
    (fun g hg => c.smoothProjection ν x sm sol g hg)

open scoped Manifold ContDiff

/-- Starting point for the source criteria and the trace solve of §4. -/
theorem manifold_lcma_sources {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → LCMA.UniformSourceEstimates h.atlas.cutoffs volume b := by
  intro h b
  let := b.chartMetric
  intro ref
  exact ref.sources volume b.chartMetric_background h.smooth hn

end PCF.Flow
