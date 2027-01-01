module

public import PCF.Flow.RefinedProblem
public import PCF.Convergence.InitialLimit
public import PCF.ShortTime.ClassicalSolution
public import Kahler.RechartHeat
public import Kahler.RechartInequalities
public import Kahler.SmoothMovingEstimates

/-! # The initial value problem in the given Kähler class

The analytic estimates requiring a fixed ball atlas are applied there.
The initial value, equation, path distance, group, properness and cscK
limit are all stated on the original cover. The initial energy is retained.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)
  (curveHeat : n = 1 → b.HeatExistence)
  (est : Schauder.WholeSpace (Fin n → ℂ) β)
  (smoothP : UniformMovingPoincare (b.smoothEnergyFamily a.cutoffs ν))
  (smoothS : UniformMovingSobolev n (b.smoothEnergyFamily a.cutoffs ν))
  {q : ℝ} (hq : 2 * (n : ℝ) < q) (gap : β < 1 - 2 * (n : ℝ) / q)
  {φ : X → ℝ} {u₀ : a.Potential}

/-- No group action or high-order estimate enters this existence theorem. -/
theorem global_of_potential (spatial : n ≠ 1 → LCMA.SpatialInputs a)
    (gain : b.PotentialEstimate ν q (1 - 2 * (n : ℝ) / q) hd.chartBiLip a.cutoffs) :
    let poincare := b.extend_poincare a.cutoffs ν hd hb smoothP
    let sobolev := b.extend_sobolev a.cutoffs ν hd hb smoothS
    let c := chart b ν hd hb hn pos lt
    let d := continuation b ν hd hb hn pos lt spatial curveHeat est poincare sobolev hq gap gain
    ∀ (_ : d.cover.StaticEstimates) (rep : b.Represents u₀ φ),
      ∃ u, c.GlobalSolution ν (initial hd pos lt rep) u ∧
        let U := fun t x => c.ev x (a.cutoffs.inclusion β (u t))
        GeometricSolution b ν φ U ∧
          (a.SmoothScalar φ → UniqueClassical b ν φ U) := by
  intro poincare sobolev c d e rep
  obtain ⟨u,sol,energy⟩ := global b ν hd hb hn pos lt spatial curveHeat est poincare sobolev
    hq gap gain e _ (admissible ν hd hb hn pos lt rep)
  have geo := sol.geometric d (funext (initial_value ν hd hb hn pos lt rep)) ⟨u₀,rep⟩ energy
  exact ⟨u,sol,geo,sol.classical d.smooth d.heat geo⟩

include ν hd hb hn pos lt curveHeat est in
/-- Prove class preservation on the same refinement as the estimates,
then return to the original cover. -/
theorem preserves_on_original (spatial : n ≠ 1 → LCMA.SpatialInputs a.ballRefinement) :
    ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) :=
  (a.ballRechart.aut₀_preserves_iff b).mp
    (preserves_class b.onBalls ν hd.onBalls hb.onBalls hn pos lt spatial
      (fun h => (curveHeat h).onBalls) est)

/-- The background heat and Schauder inputs also give preservation of the class.
The exponent in `CscKLimit` is independent
of the chart, compact set, derivative orders and waiting time. -/
theorem original_convergence
    (spatial : n ≠ 1 → LCMA.SpatialInputs a.ballRefinement)
    (gain : b.onBalls.PotentialEstimate ν q (1 - 2 * (n : ℝ) / q)
      hd.onBalls.chartBiLip a.ballRefinement.cutoffs)
    (lo : Kahler.External.DarvasLower b ν)
    (minimum : Kahler.External.ChenTianMinimumIn b ν)
    (rigid : Kahler.External.CscKUniquenessIn b) :
    let poincare := b.extend_poincare a.cutoffs ν hd hb smoothP
    let sobolev := b.extend_sobolev a.cutoffs ν hd hb smoothS
    let preserves := preserves_on_original ν hd hb hn pos lt curveHeat est spatial
    let r := a.ballRechart
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    let d := continuation b.onBalls ν hd.onBalls hb.onBalls hn pos lt spatial
      (fun h => (curveHeat h).onBalls) est
      ((r.poincare_iff ν a.cutoffs r.atlas.cutoffs b).mpr poincare)
      ((r.sobolev_iff ν a.cutoffs r.atlas.cutoffs b n).mpr sobolev) hq gap gain
    ∀ (_ : d.cover.StaticEstimates) (rep : b.Represents u₀ φ),
      ∃ u, c.GlobalSolution ν (initial hd.onBalls pos lt rep.onBalls) u ∧
        let U := fun t x => c.ev x (a.ballRefinement.cutoffs.inclusion β (u t))
        GeometricSolution b ν φ U ∧
          (a.SmoothScalar φ → UniqueClassical b ν φ U) ∧
          (IsProper ν b preserves hd.connected →
            CscKLimitOn b ν U (b.aubinMabuchi ν u₀ φ) (startTimes a φ)) := by
  intro poincare sobolev preserves r c d e rep
  have hp := (r.poincare_iff ν a.cutoffs r.atlas.cutoffs b).mpr poincare
  have hs := (r.sobolev_iff ν a.cutoffs r.atlas.cutoffs b n).mpr sobolev
  obtain ⟨u,sol,_,energy,conv⟩ := convergence_of_potential ν hd hb hn pos lt spatial
    (fun h => (curveHeat h).onBalls) est hp hs hq gap gain
    ((r.darvasLower_iff b ν).mpr lo)
    (minimum.rechart r hb) (rigid.rechart r hb) e rep
  have init := funext (initial_value ν hd.onBalls hb.onBalls hn pos lt rep.onBalls)
  have ball := sol.geometric d init ⟨u₀.onBalls,rep.onBalls⟩ energy
  have geom := ball.of_rechart r
  let U := fun t x => c.ev x (a.ballRefinement.cutoffs.inclusion β (u t))
  have full (sm : a.SmoothScalar φ) : a.SpatiallySmoothOn U (Set.Icc 0 1) := by
    apply r.compatible.spatiallySmoothOn
    refine sol.2.1.global_spatial d.smooth d.heat ?_ one_pos
    exact r.compatible.smoothScalar_iff.mpr (show a.SmoothScalar (U 0) by
      rw [show U 0 = φ from geom.initial]
      exact sm)
  refine ⟨u,sol,geom,fun sm => UniqueClassical.of_rechart r
    (sol.classical d.smooth d.heat ball (r.compatible.smoothScalar_iff.mpr sm)),fun proper => ?_⟩
  obtain ⟨y,stat,rate⟩ := conv ((rechart_proper ν r preserves hd.connected).mpr proper)
  refine (geometric_limit hb geom ?_ stat rate).with_initial geom full
  intro t ht x
  refine (d.normalized_value sol ht x).trans ?_
  have mem := admissible ν hd.onBalls hb.onBalls hn pos lt rep.onBalls
  have value := d.energy_of_represents mem (u := u₀.onBalls) rep.onBalls
  rw [energy t ht.le,value]
  exact congrArg (_ - ·) (r.aubinMabuchi b u₀ ν φ)

end PCF.Flow.NormalizedChart
