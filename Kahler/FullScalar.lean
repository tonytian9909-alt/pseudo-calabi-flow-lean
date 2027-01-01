module

public import Kahler.FullAtlas
public import Kahler.FormConstantScalar

/-! # Constant scalar curvature on every preferred chart

The finite cover chosen for integration and the full family of
manifold charts both evaluate the same scalar function.
-/
@[expose] public section
namespace Kahler.HermitianField
open ComplexCover
open scoped ContDiff Manifold

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℂ) M] [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] [CompactSpace M]
  {g : HermitianField ι M}

theorem IsKahler.constantScalar_iff (h : g.IsKahler) :
    g.fullForm.ConstantScalar ↔ g.toForm.ConstantScalar := by
  let k := h.fullForm.locallyKahler
  have eq (l : M) (y : ι → ℂ) (hy : y ∈ ((fullAtlas ι M).e l).source) :=
    k.scalar_chart k (u := k.potential) (fun _ _ hz => k.metric hz) hy
  refine (Form.constantScalar_iff_of_chart k.potential.scalarCurvature
    (G := g.fullForm) eq).trans ?_
  exact (Form.constantScalar_iff_of_chart k.potential.scalarCurvature
    (G := g.toForm) (fun i => eq i.val)).symm

end Kahler.HermitianField
