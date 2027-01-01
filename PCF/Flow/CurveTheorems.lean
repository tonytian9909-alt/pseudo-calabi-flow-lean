module

public import PCF.Flow.ReferencesByDimension
public import PCF.Flow.ManifoldTheorems
import Mathlib.Tactic.NormNum

/-! # The smooth metric problem on a compact Kähler curve

The dimension-specific hypotheses are displayed without a conditional
high-dimensional premise. The solution and the two covariant norms in
the limit are those of the general metric theorem.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin 1) X}

/-- The two Yau inputs are on the signed Ricci backgrounds only. No
weighted ∂̄ solver or independent spectral estimate is an input. -/
theorem manifold_curve_global_and_limit (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    b.RiemannianHeat → Schauder.Lunardi 2 (1/4) → Schauder.Lunardi 2 (1/2) →
    (∀ i, (ComplexCover.Form.metric (b.onBalls.ricciBackground h.smooth.onBalls i)).YauEquation) →
    ∃ m U, TangentFlow K volume g₀ m U ∧
      ((ComplexCover.Form.metric b.unitWedge).DarvasPathBound →
        (ComplexCover.Form.metric b).BermanMinimum →
        (ComplexCover.Form.metric b).BermanUniqueness →
        (ComplexCover.Form.metric b).ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) := by
  intro h b
  let := b.chartMetric
  intro heat lower upper penalty
  have ref : GlobalReferences b h.smooth :=
    GlobalReferences.curve_iff.mpr ⟨heat,lower,by norm_num; exact upper,penalty⟩
  obtain ⟨m,U,flow,lim⟩ := manifold_global_and_limit K L same one_pos ref
  exact ⟨m,U,flow,fun dist minimum rigid => lim ⟨dist,minimum,rigid⟩⟩

end PCF.Flow
