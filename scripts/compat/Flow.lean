import RealWedge
import PCF.Main

/-! Apply one positive-slope theorem on all necessary backgrounds.
This optional check depends on the upstream definition of LogVolume.
It is run separately from the main build. -/

namespace PCF.Flow
open Kahler MeasureTheory
open scoped Manifold ContDiff

section Higher
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X}

theorem manifold_higher_from_solver (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) (hn : 2 ≤ n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    let A := h.atlas.ballRefinement
    A.BallReference →
    (∀ k : A.Potential, k.RiemannianHeat) →
    A.LiYauReference →
    DemaillyC2 (Fin n) → A.LiSchoen →
    Schauder.Lunardi (2*n) (1/4) →
    b.unitWedge.NashSobolevAt (2*n) (nashGain n) →
    b.ChenHeReference (4*n) →
    Kahler.Compat.AuxiliarySolver n (EuclideanSpace ℂ (Fin n)) X →
    ∃ m U, TangentFlow K volume g₀ m U ∧
      (g.toForm.unitWedge.DarvasPathBound →
        g.toForm.BermanMinimum →
        g.toForm.BermanUniqueness →
        g.toForm.ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) := by
  intro h b
  let := b.chartMetric
  intro A balls heat harnack dbar mean schauder sobolev chenHe solve
  exact manifold_higher_global_and_limit K L same hn balls heat harnack dbar mean schauder
    sobolev chenHe (Kahler.Compat.yauEquation_of_solver _ solve)
    (fun _ => Kahler.Compat.yauEquation_of_solver _ solve)

end Higher

section Curve
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin 1) X}

theorem manifold_curve_from_solver (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    b.RiemannianHeat → Schauder.Lunardi 2 (1/4) → Schauder.Lunardi 2 (1/2) →
    Kahler.Compat.AuxiliarySolver 1 (EuclideanSpace ℂ (Fin 1)) X →
    ∃ m U, TangentFlow K volume g₀ m U ∧
      (g.toForm.unitWedge.DarvasPathBound →
        g.toForm.BermanMinimum →
        g.toForm.BermanUniqueness →
        g.toForm.ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) := by
  intro h b
  let := b.chartMetric
  intro heat lower upper solve
  exact manifold_curve_global_and_limit K L same heat lower upper
    (fun _ => Kahler.Compat.yauEquation_of_solver _ solve)

end Curve
end PCF.Flow

#print axioms PCF.Flow.manifold_higher_from_solver
#print axioms PCF.Flow.manifold_curve_from_solver
