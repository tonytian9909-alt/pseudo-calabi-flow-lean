module

public import Kahler.CurveLength
public import Kahler.SegmentLength

/-! # Equality of the chart distance and the Riemannian path distance

Use mathlib's infimum over C¹ paths, with the tangent norm supplied
by the potential. Connectedness ensures there is a finite chart chain.
The comparison does not use geodesics.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Set Filter Manifold
open scoped Bundle Topology Manifold ENNReal

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
local notation "J" => 𝓘(ℝ, ι → ℂ)

/-- Real-valued path distance. Use the extended distance before
establishing that the endpoints belong to the same component. -/
def pathDistance [TopologicalSpace X] {a : ComplexCover ι κ X} (k : a.Potential) (x y : X) : ℝ :=
  letI := a.realAtlas
  letI := k.tangentMetric
  (riemannianEDist J x y).toReal

variable [MetricSpace X] {a : ComplexCover ι κ X} (k : a.Potential)

theorem riemannianEDist_eq (link : Chain.Linked k.step) (x y : X) :
    letI := a.realAtlas
    letI := k.tangentMetric
    riemannianEDist J x y = ENNReal.ofReal (k.chartDistance x y) := by
  let := a.realAtlas
  let := k.tangentMetric
  refine le_antisymm ?_ (k.chartDistance_le_riemannianEDist link x y)
  apply ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto (k.chartDistance x y)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (k.chartDistance x y))))
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨t,p,_,lt⟩ := (link.isGLB x y).exists_between hr
  exact (k.riemannianEDist_le_chain p).trans (ENNReal.ofReal_le_ofReal lt.le)

theorem pathDistance_eq (link : Chain.Linked k.step) :
    k.pathDistance = k.chartDistance := by
  funext x y
  exact (congrArg ENNReal.toReal (k.riemannianEDist_eq link x y)).trans
    (ENNReal.toReal_ofReal (Chain.distance_nonneg _ _ _))

end Kahler.ComplexCover.Potential
