module

public import Kahler.ChartMetric
public import Kahler.RiemannianDistance
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! # Riemannian distance for a complex cover

An existing metric can be used when it has the correct path distance.
Alternatively the metric constructed from the potential has this
property by construction. Neither assertion involves Ricci curvature.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Manifold
open scoped Bundle Manifold

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι]
local notation "J" => 𝓘(ℝ, ι → ℂ)

section
variable [MetricSpace X] {a : ComplexCover ι κ X} (k : a.Potential)

theorem isRiemannian_of_background (base : k.BackgroundDistance) :
    letI := a.realAtlas
    letI := k.tangentMetric
    IsRiemannianManifold J X := by
  let := a.realAtlas
  let := k.tangentMetric
  refine ⟨fun x y => ?_⟩
  rw [edist_dist,k.riemannianEDist_eq (Chain.Linked.of_isGLB base)]
  exact congrArg ENNReal.ofReal (Chain.distance_eq (base x y)).symm

theorem background_of_isRiemannian [PreconnectedSpace X] :
    letI := a.realAtlas
    letI := k.tangentMetric
    IsRiemannianManifold J X → k.BackgroundDistance := by
  let := a.realAtlas
  let := k.tangentMetric
  intro h x y
  have eq := h.out x y
  rw [edist_dist,k.riemannianEDist_eq k.linked] at eq
  have e : dist x y = Chain.distance k.step x y :=
    (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (Chain.distance_nonneg _ _ _)).mp eq
  rw [e]
  exact k.linked.isGLB x y

end

/-- A positive chart potential induces both tangent inner products
and a compatible Riemannian distance on the original space. -/
theorem chartMetric_riemannian [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] {a : ComplexCover ι κ X} (k : a.Potential) :
    letI := k.chartMetric
    letI := a.realAtlas
    letI := k.tangentMetric
    IsRiemannianManifold J X := by
  let := k.chartMetric
  exact k.isRiemannian_of_background k.chartMetric_background

end Kahler.ComplexCover.Potential
