module

public import PCF.Convergence.PairedLimit
public import PCF.Flow.BackgroundProblem
public import PCF.Properness.IntrinsicProper

/-! # Initial-value problem for arbitrary admissible little Hölder data

The initial datum can have nonzero energy. Choose the strong exponent
first and the Morrey order next, before invoking the references or
choosing the initial potential. The convergence statement uses the
same trajectory and the original atlas.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.GlobalReferences
open Kahler MeasureTheory Set NormalizedChart

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {hb : b.Smooth} {β q : ℝ} (ref : GlobalReferences b hb β q)
  (hn : 0 < n) (hd : b.BackgroundDistance) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (pos : 0 < β) (lt : β < 1) (hq : 2 * (n : ℝ) < q) (hgap : β < 1 - 2 * (n : ℝ) / q)

local notation "W" => a.ballRefinement.cutoffs

include ref hq hgap

/-- Global solvability in the gauges of both sections 5 and 7. -/
theorem strong_global :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    ∀ z ∈ c.domain, ∃ u v, c.BothGauges ν z u v := by
  intro c z adm
  let d := ref.data hn hd ν pos lt hq hgap
  obtain ⟨u,sol,_⟩ := d.global (ref.estimates hn hd ν pos lt hq hgap) z adm
  exact ⟨u,sol.both d.heat⟩

/-- Use only positive-time slices of the given solution. No smooth
initial lift or energy-zero condition occurs in the hypotheses. -/
theorem strong_limit (extra : LimitReferences b) (proper : ProperEnergy b ν) :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    ∀ {z : (W).Strong β} {u v : ℝ → (W).Strong β}, c.BothGauges ν z u v →
      ∃ w, PairedLimit b c u v w := by
  intro c z u v both
  have sol := both.1
  let := hd.connected
  let r := a.ballRechart
  let d := ref.data hn hd ν pos lt hq hgap
  have e := ref.estimates hn hd ν pos lt hq hgap
  have est := ref.lunardi.complex hn pos lt
  have curve := fun h => (ref.curveHeat hn hd h).onBalls
  have gain := ref.potentialEstimateAt hn hd ν hq
  obtain ⟨p,s⟩ := ref.movingOnBalls hn hd ν
  have po := (rechart_properEnergy ν r).mpr proper
  have preserves := preserves_class b.onBalls ν hd.onBalls hb.onBalls hn pos lt ref.spatial curve est
  have pr := (properEnergy_iff_isProper ν preserves hd.connected).mp po
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  have lo := (r.darvasLower_iff b ν).mpr ((extra.darvas hb).lower ν dim hb)
  have minimum := (extra.minimum.inClass ν dim).rechart r hb
  have rigid := (extra.rigidity.inClass dim).rechart r hb
  have adm : z ∈ c.domain := sol.1 ▸ sol.2.1.2.1 (show (0:ℝ) ∈ Ici 0 from le_rfl)
  obtain ⟨_,sv,energy,conv⟩ := NormalizedChart.convergence b.onBalls ν hd.onBalls hb.onBalls
    hn pos lt ref.spatial curve est p s hq hgap gain lo minimum rigid
    a.ballRefinement_inside a.ballRefinement_unit e.toStaticEstimates z adm
  obtain ⟨y,crit,rate⟩ := conv pr
  have same := sv.2.2.1 u sol.1 sol.2.1
  have level (t : ℝ) (ht : t ∈ Ici 0) : d.cover.energy (u t) = d.cover.energy z := by
    rw [← same ht]
    exact energy t ht
  have tail := rate.congr (ψ := d.cover.state ∘ d.cover.normalize ∘ u)
    (fun _ ht => congrArg (d.cover.state ∘ d.cover.normalize) (same ht.le))
  have lim := restored_limit ν hd hb hn pos lt d sol level crit tail
  let high := d.analysis.higherData a.ballRefinement_inside a.ballRefinement_unit
  exact ⟨_,lim.paired_of_rate d high a.ballRefinement_unit (fun h => h.property.1) hb both crit tail⟩

end PCF.Flow.GlobalReferences
