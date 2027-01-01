module

public import Kahler.AtlasSmooth
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Joint regularity in a parameter and a complex cover

Only the spatial variable is reparametrized. The parameter set may
have endpoints. The target is any real normed vector space.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Set Manifold Filter
open scoped ContDiff Manifold Topology

variable {ι κ M T F : Type*} [Fintype ι] [TopologicalSpace M]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (a : ComplexCover ι κ M)

theorem joint_of_charts_iff [ChartedSpace (ι → ℂ) M]
    (param : ∀ i, ContMDiffOn 𝓘(ℝ,ι → ℂ) 𝓘(ℝ,ι → ℂ) ∞ (a.e i) (a.e i).source)
    (coord : ∀ i, ContMDiffOn 𝓘(ℝ,ι → ℂ) 𝓘(ℝ,ι → ℂ) ∞ (a.e i).symm (a.e i).target)
    {n : ℕ∞ω} (hn : n ≤ ∞) (I : Set T) (u : T × M → F) :
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,T) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ,F) n u (I ×ˢ univ) ↔
      ∀ i, ContDiffOn ℝ n (fun p : T × (ι → ℂ) => u (p.1,a.e i p.2)) (I ×ˢ (a.e i).source) := by
  have dt : ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) n id I := contMDiffOn_id
  constructor
  · intro h i
    have d := dt.prodMap ((param i).of_le hn)
    have eq := h.comp d (fun _ hp => ⟨hp.1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at eq
    exact contMDiffOn_iff_contDiffOn.mp eq
  · intro h p hp
    let i := a.index p.2
    have d := dt.prodMap ((coord i).of_le hn)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at d
    have eq := (contMDiffOn_iff_contDiffOn.mpr (h i)).comp d
      (fun _ hq => ⟨hq.1, (a.e i).map_target hq.2⟩)
    have du := eq.congr (f₁ := u) fun q hq => congrArg (fun x => u (q.1,x))
      ((a.e i).right_inv hq.2).symm
    apply (du p ⟨hp.1,a.mem p.2⟩).mono_of_mem_nhdsWithin
    have near := continuousAt_snd.preimage_mem_nhds ((a.e i).open_target.mem_nhds (a.mem p.2))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds near] with q hq h
    exact ⟨hq.1,h⟩

theorem joint_contMDiffOn_iff {n : ℕ∞ω} (hn : n ≤ ∞) (I : Set T) (u : T × M → F) :
    letI := a.realAtlas
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,T) 𝓘(ℝ,ι → ℂ)) 𝓘(ℝ,F) n u (I ×ˢ univ) ↔
      ∀ i, ContDiffOn ℝ n (fun p : T × (ι → ℂ) => u (p.1,a.e i p.2)) (I ×ˢ (a.e i).source) := by
  let := a.realAtlas
  exact a.joint_of_charts_iff a.contMDiffOn_param_smooth a.contMDiffOn_coord_smooth hn I u

end Kahler.ComplexCover
