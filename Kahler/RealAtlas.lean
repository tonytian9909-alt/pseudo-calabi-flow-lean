module

public import Kahler.ComplexCover
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The real atlas of a complex coordinate cover

The preferred chart uses the same index as the local metric and its
derivatives. All other coordinate maps remain in the atlas as well.
No metric or compactness assumption on the space is needed.
-/
@[expose] public section
namespace Kahler.ComplexCover
open IsManifold
open scoped Manifold ContDiff

variable {ι κ X : Type*} [Fintype ι] [TopologicalSpace X] (a : ComplexCover ι κ X)

/-- Coordinate maps go from the covered space to the model space. -/
@[instance_reducible]
noncomputable def realAtlas : ChartedSpace (ι → ℂ) X where
  atlas := Set.range fun i => (a.e i).symm
  chartAt x := (a.e (a.index x)).symm
  mem_chart_source := a.mem
  chart_mem_atlas x := ⟨a.index x, rfl⟩

theorem coord_mem_atlas (i : κ) :
    letI := a.realAtlas
    (a.e i).symm ∈ atlas (ι → ℂ) X :=
  ⟨i, rfl⟩

theorem realAtlas_manifold_of_le {n : ℕ∞ω} (hn : n ≤ 4) :
    letI := a.realAtlas
    IsManifold 𝓘(ℝ, ι → ℂ) n X := by
  let := a.realAtlas
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ y hy
  exact (((a.transition i j y hy.1.1 hy.1.2).restrict_scalars ℝ).of_le hn).contDiffWithinAt

theorem realAtlas_manifold :
    letI := a.realAtlas
    IsManifold 𝓘(ℝ, ι → ℂ) 1 X :=
  a.realAtlas_manifold_of_le (by norm_num)

theorem contMDiffOn_param (i : κ) :
    letI := a.realAtlas
    ContMDiffOn 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, ι → ℂ) 1 (a.e i) (a.e i).source := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  exact contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas (a.coord_mem_atlas i))

theorem contMDiffOn_coord (i : κ) :
    letI := a.realAtlas
    ContMDiffOn 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, ι → ℂ) 1 (a.e i).symm (a.e i).target := by
  let := a.realAtlas
  let := a.realAtlas_manifold
  exact contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas (a.coord_mem_atlas i))

end Kahler.ComplexCover
