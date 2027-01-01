module

public import Kahler.ChartRiemannian
public import Kahler.RicciBalls
import Kahler.BallNormalization
import Kahler.RiemannianAverage

/-! # From comparison on complete Riemannian manifolds to probability balls

Use the actual distance and volume of each individual metric in the
external estimate. The normalization factor may depend on the metric.
It cancels in both estimates, with no change to the constants.
-/
@[expose] public section
namespace Kahler.ComplexCover
open MeasureTheory Set Manifold
open scoped ContDiff Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
  [MetricSpace X] [CompactSpace X] {a : ComplexCover ι κ X}
local notation "J" => 𝓘(ℝ, ι → ℂ)

namespace Potential
variable [PreconnectedSpace X] (k : a.Potential)

theorem dist_eq_pathDistance :
    letI := k.chartMetric
    ∀ x y, dist x y = k.pathDistance x y := by
  let := k.chartMetric
  intro x y
  rw [k.pathDistance_eq k.linked]
  exact (Chain.distance_eq (k.chartMetric_background x y)).symm

theorem metric_ball_eq :
    letI := k.chartMetric
    ∀ z R, Metric.ball z R = k.pathBall z R := by
  let := k.chartMetric
  intro z R
  ext x
  rw [Metric.mem_ball, dist_comm, k.dist_eq_pathDistance]
  rfl

end Potential

variable [Fintype κ] [MeasurableSpace X] [BorelSpace X]

/-- Saloff-Coste, §5.6.3, Theorem 5.6.4 and the p = 1 argument of
Theorem 5.6.6, pp. 177–179. Only compact manifolds and C² tests are
needed. Both constants precede the choice of metric and Ricci bound. -/
def SaloffCoste (a : ComplexCover ι κ X) : Prop :=
  letI := a.realAtlas
  ∀ (_ : ConnectedSpace X), 0 < Fintype.card ι →
  ∃ U L : ℝ, 0 < U ∧ 0 < L ∧
  ∀ k : a.Potential, k.MetricRegular ∞ →
    letI := k.chartMetric
    letI := k.tangentMetric
    IsRiemannianManifold J X → CompleteSpace X →
    ∀ K : ℝ, 0 < K → k.RealRicciLower K → ∀ z : X,
      (∀ s R : ℝ, 0 < s → s < R →
        k.riemannianVolume.real (Metric.ball z R) ≤
          (R / s) ^ (2 * Fintype.card ι) *
            Real.exp (Real.sqrt ((2 * (Fintype.card ι : ℝ) - 1) * K) * R) *
            k.riemannianVolume.real (Metric.ball z s)) ∧
      (∀ R : ℝ, 0 < R → ∀ g : X → ℝ, ContMDiff J 𝓘(ℝ) 2 g →
        (∫ x in Metric.ball z R, |g x - (⨍ y in Metric.ball z R, g y ∂k.riemannianVolume)|
          ∂k.riemannianVolume) ≤ U * R * Real.exp (L * Real.sqrt K * R) *
            ∫ x in Metric.ball z (2 * R), k.differentialNorm g x ∂k.riemannianVolume)

theorem SaloffCoste.balls (ref : a.SaloffCoste) : a.RicciBalls := by
  let := a.realAtlas
  intro conn hn
  obtain ⟨U,L,hu,hl,est⟩ := ref conn hn
  refine ⟨U,L,hu,hl,fun k smooth K hk lower z => ?_⟩
  let := k.chartMetric
  let := k.tangentMetric
  obtain ⟨vol,poincare⟩ := est k smooth k.chartMetric_riemannian inferInstance K hk lower z
  simp only [k.metric_ball_eq] at vol poincare
  let c := (k.riemannianVolume univ)⁻¹
  have hc : 0 < c.toReal := by
    unfold c
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr k.riemannianVolume_real_pos
  rw [Potential.riemannianProbability, ProbabilityTheory.cond, Measure.restrict_univ]
  exact ⟨fun s R hs hr => relative_smul_volume _ c (vol s R hs hr),
    fun R hr g hg => poincare_smul_volume _ hc (poincare R hr g hg)⟩

end Kahler.ComplexCover
