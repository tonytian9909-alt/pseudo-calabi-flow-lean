module

public import PCF.StaticEstimates.StaticLCMA
public import LCMA.CurveLog

/-! # The logarithmic endpoint for the LCMA equation on Kähler curves -/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory
open scoped Manifold ContDiff

/-- Tian–Zheng (1.11b) for m > 1 and the critical continuity of
Remark 5.23. Only the fixed background uses Li–Yau. -/
theorem manifold_lcma_curve_log {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ X]
    {g : HermitianField (Fin 1) X} (K : g.IsKahler) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → b.LiYauReferenceAt → LCMA.UniformCurveLog volume b := by
  intro h b
  let := b.chartMetric
  intro ref har
  exact (manifold_lcma K Nat.one_pos ref).curve_log b.chartMetric_background h.smooth
    (Fintype.card_fin 1) (ref.curve rfl) (har.realHarnackAt (by simp))

end PCF.Flow
