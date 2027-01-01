module

public import PCF.Equation.Charts.NormalizedChart
public import PCF.ShortTime.ChartHeat
public import PCF.Equation.Poisson.BackgroundPoisson
public import Kahler.AutClassPoisson

/-! # Class preservation from the heat equation on the background

Only the linear data used by the short-time problem are needed here.
No flow trajectory or group action on potentials is assumed.
-/
@[expose] public section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)

include ν hd hb hn pos lt in
/-- The frozen heat problem supplies the same Poisson solver for
class preservation, lifting the initial metric and cscK comparison. -/
theorem poisson_of_heat (heat : b.HeatExistence)
    (est : Schauder.WholeSpace (Fin n → ℂ) β) : b.ClassicalPoisson ν := by
  let c := chart b ν hd hb hn pos lt
  exact c.background_poisson ν (c.frozen_of_schauder heat est)

include ν hd hb hn pos lt in
theorem preserves_of_heat (heat : b.HeatExistence)
    (est : Schauder.WholeSpace (Fin n → ℂ) β) :
    ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) := by
  have solve := poisson_of_heat b ν hd hb hn pos lt heat est
  exact solve.aut₀_preserves hb

end PCF.Flow.NormalizedChart
