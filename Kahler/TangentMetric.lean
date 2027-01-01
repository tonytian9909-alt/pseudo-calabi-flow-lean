module

public import Kahler.RealAtlas
public import Kahler.RealMetricForm
public import Kahler.ChartSpeed
public import Mathlib.Topology.VectorBundle.Riemannian
public import Kahler.QuadraticBound

/-! # The Riemannian inner product on each tangent space

This construction uses the preferred chart and preserves the topology
of the tangent space. Smooth dependence on the base point is a separate
statement about the bundle.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover.Potential
open Bundle MatrixCalculus
open scoped Manifold ComplexOrder RealInnerProductSpace

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)

local notation "J" => 𝓘(ℝ, ι → ℂ)

/-- The inner product is twice the real part of the Hermitian form.
No metric on the base is required to define the tangent metric. -/
@[instance_reducible]
def tangentMetric :
    letI := a.realAtlas
    RiemannianBundle (fun x : X => TangentSpace J x) := by
  letI := a.realAtlas
  let G x := k.metric (a.index x) (a.point x)
  have pos (x) : (G x).PosDef := k.positive _ _ (a.point_mem x)
  refine ⟨⟨fun x => realMetricForm (G x),?_,?_,?_,?_⟩⟩
  · exact fun x => realMetricForm_symm (pos x).isHermitian
  · exact fun x => realMetricForm_pos (pos x)
  · intro x
    exact ((realMetricForm (G x)).continuous.clm_apply continuous_id).continuousAt
  · intro x
    exact isVonNBounded_of_positive_form _ (realMetricForm_pos (pos x))

theorem tangent_norm :
    letI := a.realAtlas
    letI := k.tangentMetric
    ∀ (x : X) (v : TangentSpace J x),
      ‖v‖ = k.speed (a.index x) (a.point x) (tangentSpaceCastModel J x v) := by
  let := a.realAtlas
  let := k.tangentMetric
  intro x v
  rw [norm_eq_sqrt_real_inner]
  exact congrArg Real.sqrt (realMetricForm_apply (k.metric (a.index x) (a.point x)) _ _)

end Kahler.ComplexCover.Potential
