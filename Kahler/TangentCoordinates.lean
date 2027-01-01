module

public import Kahler.TangentMetric
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Kahler.RealMetricTransition

/-! # Local coordinates for the tangent metric

The bilinear form at y is initially defined using the preferred chart
at y. In the bundle trivialization at x, both vectors change charts
by the same differential. Thus the resulting form uses the fixed
chart at x throughout its domain.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Bundle Filter MatrixCalculus
open scoped Manifold Topology

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] {a : ComplexCover ι κ X}

local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)

/-- The inverse tangent trivialization based at x differentiates the
transition from x's chart to the chart attached to the fiber over y. -/
theorem tangent_symm_chart (x : X) {y : X} (hy : y ∈ (a.e (a.index x)).target) (v : E) :
    letI := a.realAtlas
    letI := a.realAtlas_manifold
    tangentSpaceCastModel J y ((trivializationAt E (TangentSpace J) x).symm y v) =
      fderiv ℝ (a.tr (a.index x) (a.index y)) ((a.e (a.index x)).symm y) v := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  have mem : y ∈ (trivializationAt E (TangentSpace J) x).baseSet := hy
  have src : y ∈ (chartAt E x).source := hy
  rw [← Trivialization.symmL_apply (R := ℝ) _ mem,
    TangentBundle.symmL_trivializationAt_eq_core src, tangentBundleCore_coordChange_achart,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

namespace Potential
variable [DecidableEq ι] (k : a.Potential)

/-- The fixed-chart form in the coordinates used by `contMDiffAt_hom_bundle`. -/
theorem tangentMetric_inCoordinates (x : X) {y : X} (hy : y ∈ (a.e (a.index x)).target) :
    letI := a.realAtlas
    letI := a.realAtlas_manifold
    letI := k.tangentMetric
    ContinuousLinearMap.inCoordinates E (TangentSpace J) (E →L[ℝ] ℝ)
      (fun t : X => TangentSpace J t →L[ℝ] ℝ) x y x y (k.tangentMetric.g.inner y) =
      realMetricForm (k.metric (a.index x) ((a.e (a.index x)).symm y)) := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  let := k.tangentMetric
  have mem : y ∈ (trivializationAt E (TangentSpace J) x).baseSet := hy
  have atY : a.e (a.index x) ((a.e (a.index x)).symm y) ∈ (a.e (a.index y)).target := by
    rw [(a.e _).right_inv hy]
    exact a.mem y
  ext v w
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial X ℝ) mem mem (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  let lift := (trivializationAt E (TangentSpace J) x).symm y
  change realMetricForm (k.metric (a.index y) (a.point y))
    (tangentSpaceCastModel J y (lift v)) (tangentSpaceCastModel J y (lift w)) = _
  unfold lift
  rw [tangent_symm_chart x hy, tangent_symm_chart x hy,
    k.realMetric_transition ((a.e _).map_target hy) atY v w]
  simp only [tr, Function.comp_apply, (a.e _).right_inv hy, point]

theorem tangentMetric_inCoordinates_eventually (x : X) :
    letI := a.realAtlas
    letI := a.realAtlas_manifold
    letI := k.tangentMetric
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace J) (E →L[ℝ] ℝ)
      (fun t : X => TangentSpace J t →L[ℝ] ℝ) x y x y (k.tangentMetric.g.inner y))
      =ᶠ[𝓝 x] fun y => realMetricForm (k.metric (a.index x) ((a.e (a.index x)).symm y)) :=
  ((a.e _).open_target.eventually_mem (a.mem x)).mono fun _ hy =>
    k.tangentMetric_inCoordinates x hy

end Potential
end Kahler.ComplexCover
