module

public import PCF.Stability.Projection.CompactOrbit
public import PCF.CkAlphaEstimate.AtlasGeometry

/-! # Compact enclosure of interior states

One bound on the logarithmic density and one positive waiting time give
a common compact set in the strong topology, across all time origins and
all solutions. The potential map uses the uniform topology on functions.
-/
@[expose] public section
namespace PCF.Flow.CoverModel.Analysis
open Kahler MeasureTheory PCF.Flow.ParabolicTheory

variable {H X κ E F Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [Nonempty X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {P : PCF.ParabolicTheory.Poisson E Y} {ι : E →L[ℝ] F} {log : E → F}
  {c : CoverModel H a ν (P.evolution ι log)} (r : c.Analysis)

include r in
theorem compact_interior_family (inside : ∀ i, Metric.closedBall 0 2 ⊆ (a.e i).source)
    (atlas : a.UnitAtlas) (e : c.Estimates) {U : Set H} {τ : ℝ}
    (hf : c.model.FBound U) (ht : 0 < τ) :
    letI := TopologicalSpace.induced c.coord inferInstance
    ∃ K, IsCompact K ∧ interiorStates c.model U τ ⊆ K ∧
      ContinuousOn c.model.mabuchi K ∧ ContinuousOn c.potentialMap K := by
  let := TopologicalSpace.induced c.coord inferInstance
  let high := r.higherData inside atlas
  have tr := HigherData.traceEstimate r (e.resolventEstimates r)
  have geo := from_density r.criterion tr high.higher U hf τ ht
  obtain ⟨K,compact,sub,_⟩ := high.compact_families _ (regular_region ht) geo
  exact ⟨K,compact,sub,r.mabuchi_continuous.continuousOn,c.continuous_potentialMap.continuousOn⟩

end PCF.Flow.CoverModel.Analysis
