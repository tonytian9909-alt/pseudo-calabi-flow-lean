module

public import PCF.Convergence.PairedLimit

/-! # Fixed-coordinate neighbourhood stability for the two scalar lifts

The initial ball and the all-time smallness conclusion concern the
centered potential of §7. The two limits represent the same metric.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory Set

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure] {β : ℝ}

local notation "W" => a.ballRefinement.cutoffs

/-- The radius is chosen before the datum, and the limiting coordinate
belongs to the requested ball in the same gauge as the trajectory. -/
def StableAt (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
    (c : CoverChart (State b.onBalls ν) a.ballRefinement ((W).inclusion β))
    (l : (W).Strong β) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ z : (W).Strong β, ‖z - l‖ ≤ ε →
    z ∈ c.domain ∧ ∃ u v, c.BothGauges ν z u v ∧ (∀ t ∈ Ici 0, ‖u t - l‖ < η) ∧
      ∃ w : (W).Strong β, ‖w - l‖ < η ∧ PairedLimit b c u v w

variable (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  (pos : 0 < β) (lt : β < 1)

/-- Stability around any normalized cscK representative, including one
different from the background. The estimates already used for global
existence suffice for the spectral argument. -/
theorem stable_at (l : State b ν) (crit : ((family b ν).u l).ConstantScalar) :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    ∀ d : c.ContinuationData ν, d.cover.Estimates →
      StableAt b ν c (c.coord (rechartState ν a.ballRechart b l)) := by
  intro c d e
  let high := d.analysis.higherData a.ballRefinement_inside a.ballRefinement_unit
  have hl := high.isCscK (l := rechartState ν a.ballRechart b l)
    ((rechart_cscK ν a.ballRechart l).mpr crit)
  intro η he
  obtain ⟨ε,hε,start⟩ := d.nearby e high hl he
  refine ⟨ε,hε,fun z hz => ?_⟩
  obtain ⟨adm,u,sol,energy,stay,y,hy,_,near,rate⟩ := start z hz
  obtain ⟨v,both⟩ := sol.both d.heat
  refine ⟨adm,u,v,both,stay,c.restored y (d.cover.energy z),near,?_⟩
  have stat := high.constantScalar hy
  have lim := restored_limit ν hd hb hn pos lt d sol energy stat rate
  exact lim.paired_of_rate d high a.ballRefinement_unit (fun h => h.property.1) hb both stat rate

end PCF.Flow.NormalizedChart
