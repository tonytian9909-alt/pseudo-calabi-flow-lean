import PCF.Main

/- Independent type check of the statements in the accompanying survey.
No proof automation is used in the application of the main theorem. -/
set_option autoImplicit false
set_option warningAsError true

namespace Survey
open Kahler MeasureTheory PCF.Flow
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
  {g g₀ : HermitianField (Fin n) X}

theorem global_and_limit (K : g.IsKahler) (L : g₀.IsKahler)
    (same : Nonempty (g₀.toForm.diff g.toForm).DeRhamPrimitive) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    letI := h.potential.chartMetric
    GlobalReferences h.potential h.smooth →
      ∃ m U, TangentFlow K volume g₀ m U ∧
        (FormLimitReferences g.toForm → g.toForm.ProperModulo →
          ∃ gLim ψ, TangentLimit K volume m U gLim ψ) :=
  manifold_global_and_limit K L same hn

-- Explicitly fix the order of the rate, regularity and time quantifiers.
omit [T2Space X] [ConnectedSpace X] in
theorem all_orders {K : g.IsKahler} {m : ℝ → HermitianField (Fin n) X} {U : ℝ → X → ℝ}
    {gLim : HermitianField (Fin n) X} {ψ : X → ℝ}
    (limit : TangentLimit K volume m U gLim ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
      K.toForm.locallyKahler.potential.scalarNorm (U t - ψ) (k+2) +
        tangentFormNorm K (m t) gLim k ≤ C * Real.exp (-δ * t) :=
  limit.rate

#print axioms Survey.global_and_limit
#print axioms Survey.all_orders
end Survey
