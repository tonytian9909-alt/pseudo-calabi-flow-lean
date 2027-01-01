module

public import PCF.Properness.WindowProblem
public import PCF.Flow.BackgroundProblem
public import Kahler.ClosedManifold

/-! # Density moments from a single background Kähler metric -/
@[expose] public section
namespace PCF.Flow
open Kahler DensityMoments MeasureTheory Set
open scoped Manifold ContDiff

/-- The same references as in the global problem also suffice for the
independent all-orders estimate on a prescribed smooth solution. -/
theorem GlobalReferences.volume_form {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype κ] {n : ℕ}
    {a : ComplexCover (Fin n) κ X} {b : a.Potential} {hb : b.Smooth}
    (ref : GlobalReferences b hb) (hn : 0 < n) (hd : b.BackgroundDistance) :
    0 < coefficient b ∧ ∀ p : ℝ, 1 < p → Bounds b p :=
  DensityMoments.volume_form hd hb hn (ref.heat hn hd) ref.lunardi ref.envelopes.toContactReferences

/-- Theorem 6.2 with only the references needed on this branch.
The path and its initial potential are quantified inside Bounds. -/
theorem manifold_volume_form {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    b.RiemannianHeat → Schauder.Lunardi (2*n) (1/4) →
      b.onBalls.ContactReferences h.smooth.onBalls →
        0 < coefficient b ∧ ∀ p : ℝ, 1 < p → Bounds b p := by
  intro h b
  let := b.chartMetric
  intro heat sch refs
  have hd := b.chartMetric_background
  exact DensityMoments.volume_form hd h.smooth hn
    (heat.existence hd.connected (by simpa using hn) h.smooth.metricRegular) sch refs

/-- The global reference bundle supplies both the finite-time and the
moving-window bound. Only the distance comparison is added here. -/
theorem GlobalReferences.window_moments {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [Fintype κ] {n : ℕ}
    {a : ComplexCover (Fin n) κ X} {b : a.Potential} {hb : b.Smooth}
    (ref : GlobalReferences b hb) (hn : 0 < n) (hd : b.BackgroundDistance)
    (distance : (ComplexCover.Form.metric b).DarvasComparison)
    (proper : (ComplexCover.Form.metric b).ProperModulo)
    {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure] {U : ℝ → X → ℝ}
    (path : CurvaturePath b ν U (Ici 0)) (zero : EnergyLevel b ν U (Ici 0) 0) :
    WindowBounds b U :=
  DensityMoments.windows hd hb hn (ref.heat hn hd) ref.lunardi ref.envelopes.toContactReferences
    distance proper path zero

/-- Proposition 6.7 on the original manifold. One sequence of automorphisms
works for all real orders p > 1 on the given normalized solution. -/
theorem manifold_window_moments {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ X]
    {g : HermitianField (Fin n) X} (K : g.IsKahler) (hn : 0 < n) :
    let h := K.toForm.locallyKahler
    let b := h.potential
    letI := b.chartMetric
    b.RiemannianHeat → Schauder.Lunardi (2*n) (1/4) →
      b.onBalls.ContactReferences h.smooth.onBalls →
        (ComplexCover.Form.metric b).DarvasComparison → (ComplexCover.Form.metric b).ProperModulo →
          ∀ (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] (U : ℝ → X → ℝ),
            CurvaturePath b ν U (Ici 0) → EnergyLevel b ν U (Ici 0) 0 → WindowBounds b U := by
  intro h b
  let := b.chartMetric
  intro heat sch refs distance proper ν haar U path zero
  have hd := b.chartMetric_background
  exact DensityMoments.windows hd h.smooth hn
    (heat.existence hd.connected (by simpa using hn) h.smooth.metricRegular)
    sch refs distance proper path zero

end PCF.Flow
