module

public import PCF.Flow.NormalizedProblem
public import Kahler.RechartDistance
public import PCF.Properness.RechartState

/-! # Initial potentials in arbitrary charts

Use the original background distance and the same scalar function throughout.
Global existence can use the original cover. For convergence choose the inner
and outer balls before specifying the analytic estimates on that cover.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory PCF.Flow.ParabolicTheory
open scoped ComplexOrder

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  {b : a.Potential} (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1) {φ : X → ℝ} {u₀ : a.Potential}

section Original
variable [Fintype κ]

/-- A represented potential need not be normalized, or smooth to all orders. -/
def initial (rep : b.Represents u₀ φ) : a.cutoffs.Strong β :=
  a.cutoffs.ofContDiff hd pos lt (fun i => (rep.smooth i).of_le (by norm_num))

theorem initial_value (rep : b.Represents u₀ φ) (x : X) :
    (chart b ν hd hb hn pos lt).ev x (a.cutoffs.inclusion β (initial hd pos lt rep)) = φ x :=
  rfl

theorem admissible (rep : b.Represents u₀ φ) :
    initial hd pos lt rep ∈ (chart b ν hd hb hn pos lt).domain := by
  intro i y hy
  change (b.metric i y + a.hessian φ i y).PosDef
  rw [ComplexCover.hessian, rep.gram hy, add_sub_cancel]
  exact u₀.positive i y hy

end Original

variable (spatial : n ≠ 1 → LCMA.SpatialInputs a.ballRefinement)
  (curveHeat : n = 1 → b.onBalls.HeatExistence)
  (est : Schauder.WholeSpace (Fin n → ℂ) β)
  (poincare : UniformMovingPoincare (b.onBalls.energyFamily a.ballRefinement.cutoffs ν))
  (sobolev : UniformMovingSobolev n (b.onBalls.energyFamily a.ballRefinement.cutoffs ν))
  {q : ℝ} (hq : 2 * (n : ℝ) < q) (gap : β < 1 - 2 * (n : ℝ) / q)
  (gain : b.onBalls.PotentialEstimate ν q (1 - 2 * (n : ℝ) / q)
      hd.onBalls.chartBiLip a.ballRefinement.cutoffs)

/-- No atlas shape or comparison hypotheses are imposed on the original
charts. Only the background needs to be smooth. -/
theorem convergence_of_potential
    (lo : Kahler.External.DarvasLower b.onBalls ν)
    (minimum : Kahler.External.ChenTianMinimumIn b.onBalls ν)
    (rigid : Kahler.External.CscKUniquenessIn b.onBalls) :
    let c := chart b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    let d := continuation b.onBalls ν hd.onBalls hb.onBalls hn pos lt spatial curveHeat
      est poincare sobolev hq gap gain
    let preserves := preserves_class b.onBalls ν hd.onBalls hb.onBalls hn pos lt spatial curveHeat est
    letI := metric b.onBalls ν lo
    letI := action ν (b.onBalls.aut₀Action preserves) hd.connected
    ∀ (_ : d.cover.StaticEstimates) (rep : b.Represents u₀ φ),
      let start := initial hd.onBalls pos lt rep.onBalls
      ∃ u, c.GlobalSolution ν start u ∧
        (∀ x, c.ev x (a.ballRefinement.cutoffs.inclusion β (u 0)) = φ x) ∧
        (∀ t ∈ Set.Ici 0, d.cover.energy (u t) = d.cover.energy start) ∧
        (ProperModulo a.ballRefinement.Aut₀ (origin b.onBalls ν) d.cover.model.mabuchi →
          ∃ y : State b.onBalls ν, ((family b.onBalls ν).u y).ConstantScalar ∧
            PositiveExponential (atlasErrors (c := family b.onBalls ν) a.ballRefinement_unit
              (fun h => h.property.1)) (d.cover.state ∘ d.cover.normalize ∘ u) y) := by
  intro c d preserves e rep start
  obtain ⟨u,sol,energy,conv⟩ := convergence b.onBalls ν hd.onBalls hb.onBalls hn pos lt
    spatial curveHeat est poincare sobolev hq gap gain lo minimum rigid
    a.ballRefinement_inside a.ballRefinement_unit e start
    (admissible ν hd.onBalls hb.onBalls hn pos lt rep.onBalls)
  refine ⟨u,sol,fun x => ?_,energy,conv⟩
  rw [sol.1]
  exact initial_value ν hd.onBalls hb.onBalls hn pos lt rep.onBalls x

end PCF.Flow.NormalizedChart
