module

public import PCF.StaticEstimates.StaticLCMA
public import LCMA.UniformLp

/-! # Uniform weak LCMA estimates for Lᵖ sources on a compact Kähler manifold -/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory
open scoped Manifold ContDiff

/-- Corollary 1.8(iii). Only this extension of the weak estimate
needs the extra Monge–Ampère inputs. On curves the first mixed
power is obtained by the local recursion without Dinew. -/
theorem manifold_lcma_lp {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    LCMAReferences b → b.Kolodziej → (n ≠ 1 → LCMA.Dinew b) →
      LCMA.UniformLpEstimates h.atlas.cutoffs volume b := by
  intro h b
  let := b.chartMetric
  intro ref ko high
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  exact (manifold_lcma K hn ref).lp h.smooth dim ko (fun ne => high (by simpa using ne))

end PCF.Flow
