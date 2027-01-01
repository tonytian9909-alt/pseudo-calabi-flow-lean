module

public import PCF.ShortTime.ChartHeat
public import Kahler.Heat.RiemannianHeat
public import Kahler.Parabolic.ParabolicSchauderReference
import Kahler.BackgroundConnected
import Kahler.SmoothMetric
public import PCF.Equation.Charts.NormalizedChart
public import PCF.Equation.PressureEvolution
public import PCF.ShortTime.SolutionFamily

/-! # Local well-posedness with no continuation inputs

The same open ball works for the path and its weak time derivative.
Both maps are smooth there, and the Lipschitz constant is chosen
before comparing any two starting points. No exponent is lost.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set Metric

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}

namespace CoverChart
variable {H E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : E →L[ℝ] F}
  (c : CoverChart H a ι) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]

abbrev StableFamily := PCF.ParabolicTheory.SolutionFamily ι (c.Evolves ν)

theorem stable_family (heat : c.FrozenHeat) {u : ℝ → E} {T : ℝ} (ht : 0 < T)
    (sol : c.Evolves ν u (Icc 0 T)) : c.StableFamily ν (u 0) T := by
  let := c.completeStrong
  let := c.completeWeak
  obtain ⟨x⟩ := ‹Nonempty X›
  have th := c.cauchy ν x heat
  exact th.stable_family ht (fun _ => c.evolves_iff ν x heat _ _) sol

end CoverChart

namespace NormalizedChart
variable (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)

theorem frozen (heat : b.RiemannianHeat) (sch : Schauder.Lunardi (2*n) β) :
    (chart b ν hd hb hn pos lt).FrozenHeat :=
  (chart b ν hd hb hn pos lt).frozen_of_schauder
    (heat.existence hd.connected (by simpa using hn) hb.metricRegular) (sch.complex hn pos lt)

/-- The initial datum need not be smooth or have energy zero. Both
external estimates concern fixed linear equations. -/
theorem short_time (heat : b.RiemannianHeat) (sch : Schauder.Lunardi (2*n) β)
    {a₀ : a.cutoffs.Strong β} (ha : a₀ ∈ (chart b ν hd hb hn pos lt).domain) :
    ∃ T : ℝ, 0 < T ∧ (chart b ν hd hb hn pos lt).StableFamily ν a₀ T := by
  let c := chart b ν hd hb hn pos lt
  have frozen := frozen b ν hd hb hn pos lt heat sch
  obtain ⟨r,hr,T,ht,localSol⟩ := c.local_existence ν frozen ha
  obtain ⟨u,initial,sol,_⟩ := localSol a₀ (mem_ball_self hr)
  exact ⟨T,ht,initial ▸ c.stable_family ν frozen ht sol⟩

end NormalizedChart
end PCF.Flow
