module

public import Kahler.RiemannianBalls
public import PCF.LCMA.Extremals
public import Kahler.ChartRiemannian
public import Kahler.ChartVariation
public import Kahler.DemaillyC2
public import Kahler.DemaillyPoint
public import Kahler.MeanValue
public import PCF.LCMA.Inverse
public import PCF.LCMA.RicciGeometry
public import PCF.LCMA.Surface
public import PCF.LCMA.DirectDecay

/-! # Uniform estimates on the spatial balls used by the resolvent

The fixed inner radius precedes the choice of the outer radius. The
same rescaled distances must work for the heat comparisons, interior
supersolutions, and the conversion to background distance.
-/
@[expose] public section
namespace PCF.LCMA
open Kahler ComplexCover MeasureTheory
open scoped Manifold

variable {ι κ X H : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
  [MeasurableSpace X] {a : ComplexCover ι κ X} {b : a.Potential}

/-- Static analytic inputs, independent of the background potential,
the family of slices and the coordinate Haar unit. The point estimate uses Lebesgue
measure and the ∂̄ estimate is needed only for C² weights, with volume ωⁿ/n!. The heat and ball inputs use the original real volume.
The product mean value estimate has its own volume convention. -/
structure SpatialInputs [CompactSpace X] [Fintype κ] [BorelSpace X]
    (a : ComplexCover ι κ X) : Prop where
  comparison : a.BallReference
  heat : HeatTheory a
  extension : DemaillyPoint ι
  dbar : DemaillyC2 ι
  liSchoen : a.LiSchoen

/-- On an already metrized space the distance convention is explicit. -/
structure SpatialGeometry [CompactSpace X] [Fintype κ] [BorelSpace X]
    (b : a.Potential) : Prop
    extends SpatialInputs a where
  riemannian :
    letI := a.realAtlas
    letI := b.tangentMetric
    IsRiemannianManifold 𝓘(ℝ, ι → ℂ) X

/-- Starting with the topology and the background potential, the
distance convention follows from the construction of the metric. -/
theorem SpatialGeometry.of_chartMetric {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [Fintype κ] {atlas : ComplexCover ι κ M} (k : atlas.Potential) :
    letI := k.chartMetric
    SpatialInputs atlas → SpatialGeometry k :=
  let _ := k.chartMetric
  fun input => ⟨input,k.chartMetric_riemannian⟩

/-- Shared localization for oscillation decay and local mass estimates.
All six conclusions refer to the very same rescaled distance. -/
structure SpatialControl (d : Family H X) (p : H → b.SameClass) (μ : Measure X)
    (B : ℝ) (δ : H → ℝ → X → X → ℝ) : Prop where
  comparison : DistanceComparison d B δ
  continuous : ∀ h, (∀ x, |d.F h x| ≤ B) → ∀ r, 0 < r → r ≤ 1 → ∀ z, Continuous (δ h r z)
  growth : BallGrowth d μ B δ
  caps : DistanceCaps d p B δ
  heat : UniformHeat d B δ
  interior : InteriorEstimates d p μ B δ

/-- Retain the same local barriers for the projected capacity argument. -/
theorem SpatialGeometry.control_with_barriers [Nonempty X] [BorelSpace X] [CompactSpace X] [Fintype κ]
    {d : Family H X} {p : H → b.SameClass} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    (geo : SpatialGeometry b) (w : a.Partition)
    (conn : ConnectedSpace X) (smooth : SmoothImplicit p)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
    (hn : 0 < Fintype.card ι) (osc : PotentialOscillation b)
    (poisson : AuxiliaryPoisson p ν) (pi : UniformMovingPoincare (b.energyFamily w ν)) :
    ∀ B : ℝ, 0 ≤ B → SpatialControl d p (b.probability ν) B (rescaled p) ∧
      FixedBarriers d p B (rescaled p) := by
  intro B hB
  let := conn
  have base := b.background_of_isRiemannian geo.riemannian
  obtain ⟨cmp,C,hC,lower⟩ := rescaled_comparison base hn osc solve density hB
  have ricciBalls := geo.comparison.saloffCoste.balls
  have est := ball_estimates_of_ricci (ν := ν) conn hn smooth hC lower ricciBalls
  have auxHeat := geo.heat.auxiliary conn hn smooth hC lower solve
  have dist := cmp.metric
  have balls : AuxiliaryBalls d p ν B (rescaled p) :=
    ⟨cmp.continuous,est,fun _ _ hr k step =>
      ⟨k.linked_of_linked (b := b) (Chain.Linked.of_isGLB base),rescaled_eq hr step⟩⟩
  have minima := minimum_poincare (a := a) (geo.dbar.dbarL2.changeHaar ν)
  have mean := local_log_mean (ν := ν) geo.liSchoen ricciBalls
  have tests := extremal_of_tests (b := b) w minima mean
  have peaks := tests.peaks (geo.extension.pointL2.changeHaar ν) w conn hn smooth hB hC lower ricciBalls cmp density
  have fixed := peaks.barriers cmp solve density
  have bounds := fixed.bounds cmp
  have green := poisson.green w pi density hB
  have caps := bounds.caps dist balls.continuous
  have heat := auxHeat.uniform solve density dist caps hB
  have small := auxHeat.smallSupport w balls solve density dist green
  have loc := balls.interior w solve density heat small (caps.interior dist balls.continuous density)
  exact ⟨⟨cmp,balls.continuous,balls.growth w solve density,caps,heat,loc⟩,fixed⟩

theorem SpatialGeometry.control [Nonempty X] [BorelSpace X] [CompactSpace X] [Fintype κ]
    {d : Family H X} {p : H → b.SameClass} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    (geo : SpatialGeometry b) (w : a.Partition)
    (conn : ConnectedSpace X) (smooth : SmoothImplicit p)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
    (hn : 0 < Fintype.card ι) (osc : PotentialOscillation b)
    (poisson : AuxiliaryPoisson p ν) (pi : UniformMovingPoincare (b.energyFamily w ν)) :
    ∀ B : ℝ, 0 ≤ B → SpatialControl d p (b.probability ν) B (rescaled p) :=
  fun B hB => (geo.control_with_barriers w conn smooth solve density hn osc poisson pi B hB).1

theorem SpatialGeometry.decay [Nonempty X] [BorelSpace X] [CompactSpace X] [Fintype κ]
    {d : Family H X} {p : H → b.SameClass} {ν : Measure (ι → ℂ)} [ν.IsAddHaarMeasure]
    (geo : SpatialGeometry b) (w : a.Partition)
    (conn : ConnectedSpace X) (smooth : SmoothImplicit p)
    (solve : ∀ h, ImplicitSolvableAt (p h)) (density : ∀ h, b.ratio (p h).val = d.F h)
    (hn : 0 < Fintype.card ι) (osc : PotentialOscillation b)
    (poisson : AuxiliaryPoisson p ν) (pi : UniformMovingPoincare (b.energyFamily w ν)) :
    UniformDecay d p := by
  intro B hB
  have c := geo.control w conn smooth solve density hn osc poisson pi B hB
  obtain ⟨A,hA,gain⟩ := c.heat.scales
  exact spatial_decay c.comparison.background c.interior.density hA gain

/-- For a surface the fixed background estimates suffice. The geometric
inputs from §§2–4 and §5.1 are only used in higher dimension. -/
theorem SurfaceAnalysis.decay [Nonempty X] [BorelSpace X] [CompactSpace X]
    {d : Family H X} {p : H → b.SameClass}
    {μ : Measure X} [IsProbabilityMeasure μ] (s : SurfaceAnalysis b μ)
    (one : Fintype.card ι = 1) : UniformDecay d p := by
  obtain ⟨J,hj,estimate⟩ := s.holder one
  obtain ⟨scales,decay⟩ := decay_of_half_holder (X := X) hj
  intro _ _
  refine ⟨scales,?_⟩
  intro h _ t ht _ u v _ hv app
  apply decay u v t ht
  intro M E hm he bound err
  exact estimate (p h).val v hv M _ hm (mul_nonneg (inv_pos.mpr ht).le he) bound
    (app.source ht err)

end PCF.LCMA
