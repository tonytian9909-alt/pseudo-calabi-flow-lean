module

public import Kahler.AtlasSmooth

/-! # The canonical holomorphic structure of a complex cover -/
@[expose] public section
namespace Kahler.ComplexCover
open IsManifold
open scoped Manifold ContDiff

/-- The same chart choices used for real scalar functions exhibit the
complex manifold on which the geometric estimates are invoked. -/
theorem complexAtlas_smooth {ι κ M : Type*} [Fintype ι] [TopologicalSpace M]
    (a : ComplexCover ι κ M) :
    letI := a.realAtlas
    IsManifold 𝓘(ℂ, ι → ℂ) ∞ M := by
  let := a.realAtlas
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  have op := ((a.e i).trans (a.e j).symm).open_source
  have reg : ContDiffOn ℂ 1 (a.tr i j) ((a.e i).trans (a.e j).symm).source :=
    fun y hy => ((a.transition i j y hy.1 hy.2).of_le (by norm_num)).contDiffWithinAt
  exact (holomorphic_smooth op reg).mono fun _ hy => hy.1

end Kahler.ComplexCover
