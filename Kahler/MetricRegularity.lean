module

public import Kahler.TangentCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Regularity of the intrinsic real metric

A Cᵐ expression in a fixed chart gives a Cᵐ section of the bundle of
bilinear forms. In particular, the basic C⁴ potentials give C² metrics.
-/
@[expose] public section
namespace Kahler.ComplexCover.Potential
open Bundle MatrixCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.Operator

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X]
  {a : ComplexCover ι κ X} (k : a.Potential)
local notation "E" => (ι → ℂ)
local notation "J" => 𝓘(ℝ, E)

/-- Intrinsic regularity of the same tangent inner products as those
used by `pathDistance`. No choice of distance or measure is involved. -/
def MetricRegular (m : ℕ∞ω) : Prop :=
  letI := a.realAtlas
  letI := a.realAtlas_manifold
  letI := k.tangentMetric
  IsContMDiffRiemannianBundle J m E (fun x : X => TangentSpace J x)

theorem metricRegular_of_local {m : ℕ∞ω}
    (reg : ∀ i y, y ∈ (a.e i).source →
      ContDiffAt ℝ m (fun z => realMetricForm (k.metric i z)) y)
    (coords : letI := a.realAtlas
              ∀ i, ContMDiffOn J J m (a.e i).symm (a.e i).target) :
    k.MetricRegular m := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  let := k.tangentMetric
  refine ⟨k.tangentMetric.g.inner,?_,fun _ _ _ => rfl⟩
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,?_⟩
  have d := (coords (a.index x)).contMDiffAt ((a.e _).open_target.mem_nhds (a.mem x))
  have c := contMDiffAt_iff_contDiffAt.mpr (reg _ _ (a.point_mem x))
  exact (c.comp (f := (a.e (a.index x)).symm) x d).congr_of_eventuallyEq (k.tangentMetric_inCoordinates_eventually x)

theorem metricRegular_two : k.MetricRegular 2 := by
  let := a.realAtlas
  let := a.realAtlas_manifold_of_le (show 2 ≤ (4 : ℕ∞ω) by norm_num)
  exact k.metricRegular_of_local (fun _ _ h => k.contDiffAt_realMetric h)
    (fun i => contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (a.coord_mem_atlas i)))

end Kahler.ComplexCover.Potential
