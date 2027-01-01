module

public import PCF.Properness.WindowTransfer
public import PCF.Properness.WindowMoments
public import PCF.Properness.NormalizedSymmetry
public import PCF.C0Estimate.VolumeForm
public import PCF.Equation.Charts.ChartClass
public import Kahler.PathDistance.D1Reference
import Kahler.PathDistance.RechartD1

/-! # Tian–Zheng Proposition 6.7 for a smooth zero-energy trajectory

The same automorphism acts throughout each window. The bounds descend
from the fixed ball refinement to the original background, preserving
the order of the choices and the two endpoints of every closed window.
-/
@[expose] public section
namespace PCF.Flow
open Kahler MeasureTheory Set NormalizedChart
open Kahler.ComplexCover (Form)

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} {ν : Measure (Fin n → ℂ)} [ν.IsAddHaarMeasure]
  {hd : b.BackgroundDistance} {hb : b.Smooth} {hn : 0 < n}
  {β : ℝ} {pos : 0 < β} {lt : β < 1}

namespace NormalizedChart
open DensityMoments

theorem densityMoment_eq (heat : (chart b ν hd hb hn pos lt).FrozenHeat)
    (h : State b ν) (p : ℝ) :
    densityMoment b p h.val = (momentModel b ν hd hb hn pos lt heat).model.momentAt p h := by
  rw [densityMoment, b.represents_self.meanAt_eq ν, Model.momentAt, momentModel_density heat]
  rfl

/-- On one atlas, connectedness gives uniqueness of the normalized potential
and of the velocity. No moving Sobolev constant is needed. -/
theorem density_windows (heat : (chart b ν hd hb hn pos lt).FrozenHeat)
    (refs : b.ContactReferences hb)
    (preserves : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x))
    (lo : Kahler.External.DarvasLower b ν) (proper : ProperEnergy b ν)
    {φ : ℝ → State b ν}
    (sol : (momentModel b ν hd hb hn pos lt heat).model.Solution φ (Ici 0)) :
    ∃ σ : ℕ → a.Aut₀, σ 0 = 1 ∧ ∀ p : ℝ, 1 < p → ∃ B : ℝ, 0 < B ∧
      ∀ j : ℕ, ∀ t ∈ Icc (j : ℝ) (j + 2 : ℝ),
        densityMoment b p (pull ν (b.aut₀Action preserves) (σ j) (φ t)).val ≤ B := by
  let m := momentModel b ν hd hb hn pos lt heat
  let := pathMetric b ν
  let := action ν (b.aut₀Action preserves) hd.connected
  have static : m.ContactEstimates := m.contactEstimates_iff.mpr refs
  let act := coverAction heat preserves lo
  have h := (properEnergy_iff_isProper ν preserves hd.connected).mp proper
  obtain ⟨σ,first,bounds⟩ := static.window_moments (normalized b ν)
    (momentEndpoints heat) act h sol
  refine ⟨σ,first,fun p order => ?_⟩
  obtain ⟨B,positive,cap⟩ := bounds p order
  refine ⟨B,positive,fun j t ht => ?_⟩
  rw [densityMoment_eq heat]
  exact cap j t ht

end NormalizedChart

namespace DensityMoments

theorem windows_of_frozen
    (frozen : (chart b.onBalls volume hd.onBalls hb.onBalls hn pos lt).FrozenHeat)
    (refs : b.onBalls.ContactReferences hb.onBalls)
    (preserves : ∀ g : a.ballRefinement.Aut₀, b.onBalls.PreservesClass (fun x => g • x))
    (lo : Kahler.External.DarvasLower b.onBalls volume) (pr : ProperEnergy b.onBalls volume)
    {U : ℝ → X → ℝ} (path : CurvaturePath b ν U (Ici 0)) (zero : EnergyLevel b ν U (Ici 0) 0) :
    WindowBounds b U := by
  obtain ⟨φ,sol,read⟩ := solution_onBalls (hd := hd) (hb := hb) frozen
    (path.changeHaar volume) (zero.changeHaar volume) (convex_Ici 0) (uniqueDiffOn_Ici 0)
  obtain ⟨σ,first,bounds⟩ := density_windows (b := b.onBalls) (hd := hd.onBalls) (hb := hb.onBalls)
    (hn := hn) (pos := pos) (lt := lt) frozen refs preserves lo pr sol
  let symm := b.onBalls.aut₀Action preserves
  exact WindowBounds.of_balls (b := b) (U := U) (φ := φ) (fun t ht => (read t ht).1) σ first
    (fun j t => pull volume symm (σ j) (φ t))
    (fun j t => pull_metric volume symm (σ j) (φ t)) bounds

/-- The estimates concern the given global curve. The proof uses only
the distance comparison among the three static results for convergence. -/
theorem windows (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
    (heat : b.HeatExistence) (sch : Schauder.Lunardi (2*n) (1/4))
    (refs : b.onBalls.ContactReferences hb.onBalls)
    (distance : (Form.metric b).DarvasComparison)
    (proper : (Form.metric b).ProperModulo) {U : ℝ → X → ℝ}
    (path : CurvaturePath b ν U (Ici 0)) (zero : EnergyLevel b ν U (Ici 0) 0) :
    WindowBounds b U := by
  have pos : (0:ℝ) < 1/4 := by norm_num
  have lt : (1:ℝ)/4 < 1 := by norm_num
  let r := a.ballRechart
  let c := chart b.onBalls volume hd.onBalls hb.onBalls hn pos lt
  have frozen := c.frozen_of_schauder heat.onBalls (sch.complex hn pos lt)
  let μ : Measure (Fin n → ℂ) := volume
  have dim : 0 < Fintype.card (Fin n) := by simpa using hn
  let := hd.connected
  have lo := (r.darvasLower_iff b μ).mpr (distance.lower μ dim hb)
  have pr := (rechart_properEnergy μ r).mpr ((formProper_iff μ b).mp proper)
  have preserves := preserves_of_heat b.onBalls volume hd.onBalls hb.onBalls hn pos lt
    heat.onBalls (sch.complex hn pos lt)
  exact windows_of_frozen (b := b) (hd := hd) (hb := hb) (hn := hn) (pos := pos) (lt := lt)
    frozen refs preserves lo pr path zero

end DensityMoments
end PCF.Flow
