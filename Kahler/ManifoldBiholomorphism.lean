module

public import Kahler.ManifoldCover
public import Kahler.CoverBiholomorphicEquiv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Complex manifold maps in a chosen coordinate cover

Differentiability in the finite cover agrees with manifold differentiability
as soon as each inverse parametrization belongs to the maximal atlas.
-/
@[expose] public section
namespace Kahler.ComplexCover
open IsManifold
open scoped Manifold ContDiff

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]
  {a : ComplexCover ι κ M} {σ : M → M}

local notation "I" => 𝓘(ℂ, ι → ℂ)

theorem complexDifferentiable_iff
    (chart : ∀ i, (a.e i).symm ∈ maximalAtlas I 1 M) :
    a.ComplexDifferentiable σ ↔ MDifferentiable I I σ := by
  constructor
  · intro h x
    obtain ⟨i,hi⟩ := a.covers x
    obtain ⟨j,hj⟩ := a.covers (σ x)
    have ht : σ (a.e i ((a.e i).symm x)) ∈ (a.e j).target := by
      rwa [(a.e i).right_inv hi]
    have d := (h.differentiable ((a.e i).map_target hi) ht).mdifferentiableAt
    have src := mdifferentiableAt_of_mem_maximalAtlas (chart i) hi
    have tgt := mdifferentiableAt_symm_of_mem_maximalAtlas (chart j) ((a.e j).map_target ht)
    refine (tgt.comp x (d.comp x src)).congr_of_eventuallyEq ?_
    filter_upwards [(a.e i).open_target.mem_nhds hi,
      h.continuous.continuousAt.eventually ((a.e j).open_target.mem_nhds hj)] with z hs hz
    simp only [inCharts, Function.comp_apply, (a.e i).right_inv hs]
    exact ((a.e j).right_inv hz).symm
  · intro h
    refine ⟨h.continuous, ?_⟩
    intro i j y hi hj
    have src := mdifferentiableAt_symm_of_mem_maximalAtlas (chart i) hi
    have tgt := mdifferentiableAt_of_mem_maximalAtlas (chart j) hj
    exact (tgt.comp y ((h _).comp y src)).differentiableAt

variable (ι M) [CompactSpace M] [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M]

theorem of_manifold_complexDifferentiable :
    (of_manifold ι M).ComplexDifferentiable σ ↔ MDifferentiable I I σ :=
  complexDifferentiable_iff fun i =>
    subset_maximalAtlas (chart_mem_atlas (ι → ℂ) i.val)

theorem of_manifold_mapsHolomorphically [DecidableEq ι] (e : M ≃ M)
    (h : MDifferentiable I I e) (k : MDifferentiable I I e.symm) :
    (of_manifold ι M).MapsHolomorphically e :=
  ((of_manifold_complexDifferentiable ι M).mpr h).mapsHolomorphically (e := e)
    ((of_manifold_complexDifferentiable ι M).mpr k)

end Kahler.ComplexCover
