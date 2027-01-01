module

public import Kahler.TangentMetric
public import Kahler.RealMetricTransition
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # Pullback of the tangent inner product by a local parametrization

The chart used to pull back the metric need not be the chart selected
at the point. Its differential acts on both arguments.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Bundle MatrixCalculus
open scoped Manifold

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] {a : ComplexCover ι κ M}
  {i : κ} {y : ι → ℂ}

local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)

theorem param_mfderiv (hi : y ∈ (a.e i).source) (v : E) :
    letI := a.realAtlas
    tangentSpaceCastModel J (a.e i y) (mfderiv J J (a.e i) y ((tangentSpaceCastModel J y).symm v)) =
      fderiv ℝ (a.tr i (a.index (a.e i y))) y v := by
  let := a.realAtlas
  have hd := ((a.contMDiffOn_param i).contMDiffAt
    ((a.e i).open_source.mem_nhds hi)).mdifferentiableAt one_ne_zero
  rw [hd.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

namespace Potential
variable [DecidableEq ι] (k : a.Potential)

/-- The two slots of the tangent inner product pulled back along a chart. -/
def pullbackMetric (i : κ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  letI := a.realAtlas
  letI := k.tangentMetric
  let D := (mfderiv J J (a.e i) y).comp (tangentSpaceCastModel J y).symm.toContinuousLinearMap
  (k.tangentMetric.g.inner (a.e i y)).bilinearComp D D

theorem pullbackMetric_eq (hi : y ∈ (a.e i).source) :
    k.pullbackMetric i y = realMetricForm (k.metric i y) := by
  let := a.realAtlas
  let x := a.e i y
  let D := mfderiv J J (a.e i) y
  ext v w
  change realMetricForm (k.metric (a.index x) (a.point x))
    (tangentSpaceCastModel J x (D ((tangentSpaceCastModel J y).symm v)))
    (tangentSpaceCastModel J x (D ((tangentSpaceCastModel J y).symm w))) = _
  unfold D x
  rw [param_mfderiv hi, param_mfderiv hi, k.realMetric_transition hi (a.mem (a.e i y)) v w]
  rfl

end Potential
end Kahler.ComplexCover
