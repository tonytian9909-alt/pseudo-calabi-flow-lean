module

public import PCF.Continuation.ScalarGlobal
public import PCF.Equation.Charts.ChartClass
public import PCF.Properness.NormalizedSymmetry
public import PCF.Properness.CoverRigidity
public import PCF.Dissipation.CoverSpectrum
public import PCF.CkAlphaEstimate.AtlasGeometry

/-! # Specialization to the normalized smooth slice of a given atlas

There is no abstract state space parameter here. The strong and weak
spaces, the background and moving volumes, and the smooth representatives
are determined by the original data. At a fixed Sobolev exponent the upper
Morrey exponent can be used without a further loss.
-/
@[expose] public section
noncomputable section
namespace PCF.Flow.NormalizedChart
open Kahler MeasureTheory

variable {X κ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [Fintype κ]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {a : ComplexCover (Fin n) κ X}
  (b : a.Potential) (ν : Measure (Fin n → ℂ)) [ν.IsAddHaarMeasure]
  (hd : b.BackgroundDistance) (hb : b.Smooth) (hn : 0 < n)
  {β : ℝ} (pos : 0 < β) (lt : β < 1)

variable (spatial : n ≠ 1 → LCMA.SpatialInputs a) (curveHeat : n = 1 → b.HeatExistence)

include hd hb hn spatial curveHeat in
/-- In higher dimensions the reference heat equation is already part
of the geometric input to the LCMA argument. -/
theorem background_heat : b.HeatExistence := by
  by_cases one : n = 1
  · exact curveHeat one
  exact ((spatial one).heat.solve b).existence hd.connected (by simpa using hn) hb.metricRegular

variable (est : Schauder.WholeSpace (Fin n → ℂ) β)
  (poincare : UniformMovingPoincare (b.energyFamily a.cutoffs ν))
  (sobolev : UniformMovingSobolev n (b.energyFamily a.cutoffs ν))
  {q : ℝ} (hq : 2 * (n : ℝ) < q) (gap : β < 1 - 2 * (n : ℝ) / q)
  (gain : b.PotentialEstimate ν q (1 - 2 * (n : ℝ) / q) hd.chartBiLip a.cutoffs)

include ν hd hb hn pos lt spatial curveHeat est in
theorem preserves_class : ∀ g : a.Aut₀, b.PreservesClass (fun x => g • x) :=
  preserves_of_heat b ν hd hb hn pos lt (background_heat b hd hb hn spatial curveHeat) est

def continuation : (chart b ν hd hb hn pos lt).ContinuationData ν where
  smooth := smoothGeometry ν b hd hb hn pos lt
  heat := (chart b ν hd hb hn pos lt).frozen_of_schauder
    (background_heat b hd hb hn spatial curveHeat) est
  normalized := normalized b ν
  poincare := poincare
  sobolev := sobolev
  q := q
  α := 1 - 2 * (n : ℝ) / q
  hq := hq
  gap := gap
  limit := le_rfl
  gain := gain

/-- The initial value is in the two-jet space on the actual partition.
The same background geometry determines both the heat and LCMA inputs. -/
theorem global :
    let d := continuation b ν hd hb hn pos lt spatial curveHeat est poincare sobolev hq gap gain
    ∀ (_ : d.cover.StaticEstimates) (initial : a.cutoffs.Strong β),
      initial ∈ (chart b ν hd hb hn pos lt).domain →
        ∃ u, (chart b ν hd hb hn pos lt).GlobalSolution ν initial u ∧
          ∀ t ∈ Set.Ici 0, d.cover.energy (u t) = d.cover.energy initial := by
  intro d
  exact fun e => d.global ⟨e,spatial⟩

open PCF.Flow.ParabolicTheory

/-- Properness uses the ambient Darvas distance and the identity
component of the biholomorphisms. The test functions and the
holomorphic gradient directions are determined by the given atlas. -/
theorem convergence
    (lo : Kahler.External.DarvasLower b ν)
    (minimum : Kahler.External.ChenTianMinimumIn b ν)
    (rigid : Kahler.External.CscKUniquenessIn b)
    (inside : ∀ i, Metric.closedBall 0 2 ⊆ (a.e i).source) (atlas : a.UnitAtlas) :
    let c := chart b ν hd hb hn pos lt
    let d := continuation b ν hd hb hn pos lt spatial curveHeat est poincare sobolev hq gap gain
    let preserves := preserves_class b ν hd hb hn pos lt spatial curveHeat est
    letI := metric b ν lo
    letI := action ν (b.aut₀Action preserves) hd.connected
    ∀ (_ : d.cover.StaticEstimates),
      ∀ initial ∈ c.domain, ∃ u, c.GlobalSolution ν initial u ∧
        (∀ t ∈ Set.Ici 0, d.cover.energy (u t) = d.cover.energy initial) ∧
        (ProperModulo a.Aut₀ (origin b ν) d.cover.model.mabuchi →
          ∃ y : State b ν, ((family b ν).u y).ConstantScalar ∧
            PositiveExponential (atlasErrors (c := family b ν) atlas (fun h => h.property.1))
              (d.cover.state ∘ d.cover.normalize ∘ u) y) := by
  intro c d preserves
  let symmetry := b.aut₀Action preserves
  let := metric b ν lo
  let := action ν symmetry hd.connected
  intro e initial adm
  let high := d.analysis.higherData inside atlas
  let act := coverAction d.heat preserves lo
  obtain ⟨u,sol,energy,conv⟩ := d.convergence ⟨e,spatial⟩ high act
    (high.localGeometries act.toPullback (fun _ _ => rfl) minimum rigid
      (high.localSpectra ⟨e,spatial⟩)) initial adm
  refine ⟨u,sol,energy,fun proper => ?_⟩
  obtain ⟨y,stat,rate⟩ := conv proper
  exact ⟨y,high.constantScalar stat,rate⟩

end PCF.Flow.NormalizedChart
