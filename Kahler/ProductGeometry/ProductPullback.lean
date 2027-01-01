module

public import Kahler.ProductGeometry.ProductTangent
public import Kahler.PullbackMetric
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Pulling the product metric back to a chart

The product parametrization acts by the given chart on the horizontal
factor and the identity on the line. Its tangent pullback is the same
bilinear form used by the product volume and divergence formulas.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle
open scoped Manifold Topology

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential) {l : ℝ}
local notation "E" => (ι → ℂ)
local notation "P" => (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ))

def productPullbackMetric (hl : 0 < l) (i : κ) (p : E × ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  letI := a.realAtlas
  letI := k.productTangentMetric hl
  let e := Prod.map (a.e i) (id : ℝ → ℝ)
  let D := (mfderiv P P e p).comp (tangentSpaceCastModel P p).symm.toContinuousLinearMap
  ((k.productTangentMetric hl).g.inner (e p)).bilinearComp D D

theorem productPullbackMetric_eq (hl : 0 < l) {i : κ} {p : E × ℝ}
    (hi : p.1 ∈ (a.e i).source) :
    k.productPullbackMetric hl i p = productMetricForm l (k.pullbackMetric i p.1) := by
  let := a.realAtlas
  have hd := ((a.contMDiffOn_param i).contMDiffAt
    ((a.e i).open_source.mem_nhds hi)).mdifferentiableAt one_ne_zero
  have dt : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) id p.2 := mdifferentiableAt_id
  dsimp only [productPullbackMetric]
  rw [mfderiv_prodMap (p := p) hd dt, mfderiv_id]
  rfl

/-- Neighborhood agreement allows differentiation of the pullback. -/
theorem productPullbackMetric_eventually (hl : 0 < l) {i : κ} {p : E × ℝ}
    (hi : p.1 ∈ (a.e i).source) :
    k.productPullbackMetric hl i =ᶠ[𝓝 p]
      fun q => productMetricForm l (k.pullbackMetric i q.1) :=
  (continuousAt_fst.tendsto.eventually ((a.e i).open_source.eventually_mem hi)).mono
    fun _ h => k.productPullbackMetric_eq hl h

end Kahler.ComplexCover.Potential
