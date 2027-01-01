module

public import PCF.ShortTime.HeatTrace
public import PCF.Equation.Poisson.StaticPoisson
public import Kahler.Parabolic.ParabolicRange
public import Kahler.Parabolic.ParabolicTrace
public import Kahler.HolderSpaces.JetInterpolation

/-! # Solvability along the whole cone from the background heat equation

The classical heat equation is used only at the origin. On the rest
of the cone it suffices to estimate solutions with zero initial value.
Each potential has its own estimate constant. There is no prescribed
bound on the constants along a smoothing sequence.
-/
@[expose] public section
namespace PCF.Flow.CoverChart
open Kahler Parabolic

variable {H X κ E F : Type*} [MetricSpace X] [CompactSpace X] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a : ComplexCover (Fin n) κ X} {ι : E →L[ℝ] F} (c : CoverChart H a ι)
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]

/-- One class of trajectories with a mean square trace suffices. -/
theorem dense_background (heat : c.family.b.HeatExistence)
    (est : Apriori ι (c.lap 0)) : DenseForcing ι (c.lap 0) := by
  let := c.completeStrong
  let := c.completeWeak
  have comp : CompactInterpolation ι c.scalar :=
    c.coordinates.compact_product c.distance.chartBiLip c.scalar c.scalar_apply
  have inj : Function.Injective c.scalar :=
    fun _ _ h => c.lower.sep _ _ (fun x => DFunLike.congr_fun h x)
  exact est.denseForcing comp inj (c.dense_heat_traces heat)

theorem frozen_of_estimate (heat : c.family.b.HeatExistence)
    (est : ∀ u ∈ c.domain, Apriori ι (c.lap u)) : c.FrozenHeat := by
  let := c.completeStrong
  let := c.completeWeak
  exact localRange_of_dense c.convex_domain.isPreconnected c.smooth_lap.continuousOn est
    c.zero_domain (c.dense_background heat (est _ c.zero_domain))

end PCF.Flow.CoverChart
