module

public import Kahler.ChartPartition
public import Kahler.ComplexCover

/-! # Finite coordinate covers of compact complex manifolds

The complex and underlying real manifolds use exactly the same charts.
Compactness is used only to select finitely many of them. Hausdorff
separation enters when a subordinate smooth partition is requested.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set IsManifold
open scoped Manifold ContDiff

section Restrict

variable {𝕜 V M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [TopologicalSpace M] [ChartedSpace V M] {n : ℕ∞ω}

/-- A change between ordinary atlas members on an open subset of the model space. -/
theorem atlas_transition [IsManifold 𝓘(𝕜,V) n M]
    {e f : OpenPartialHomeomorph M V} (he : e ∈ atlas V M) (hf : f ∈ atlas V M) :
    ContDiffOn 𝕜 n (f ∘ e.symm) (e.symm.trans f).source := by
  have h := compatible_of_mem_maximalAtlas (I := 𝓘(𝕜,V)) (n := n)
    (subset_maximalAtlas he) (subset_maximalAtlas hf)
  simpa [contDiffPregroupoid] using h.1

/-- Restrict the scalars of a manifold modelled on a normed space,
without changing its charted space. -/
theorem isManifold_restrictScalars (𝕜' : Type*) [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜' 𝕜] [NormedSpace 𝕜' V] [IsScalarTower 𝕜' 𝕜 V]
    [IsManifold 𝓘(𝕜,V) n M] : IsManifold 𝓘(𝕜',V) n M := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  simpa using (atlas_transition (𝕜 := 𝕜) (n := n) he hf).restrict_scalars 𝕜'

end Restrict

namespace ComplexCover

variable (ι M : Type*) [Fintype ι] [TopologicalSpace M] [ChartedSpace (ι → ℂ) M]

theorem realManifold [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M] :
    IsManifold 𝓘(ℝ, ι → ℂ) ∞ M :=
  isManifold_restrictScalars (𝕜 := ℂ) ℝ

variable [CompactSpace M]

omit [Fintype ι] in
theorem exists_centers :
    ∃ s : Finset M, ∀ x : M, ∃ i : s, x ∈ (chartAt (ι → ℂ) i.val).source := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (ι → ℂ) x).source) (fun _ => (chartAt _ _).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  refine ⟨s, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨i, hi⟩, hx⟩

/-- The finite index set of selected chart centers, independent of all potentials. -/
def centers : Finset M := (exists_centers ι M).choose

variable [IsManifold 𝓘(ℂ, ι → ℂ) ∞ M]

/-- Inverse charts give the parametrizations used for local potentials and integration. -/
def of_manifold : ComplexCover ι ↥(centers ι M) M where
  e i := (chartAt (ι → ℂ) i.val).symm
  covers := (exists_centers ι M).choose_spec
  transition i j _ hi hj := by
    have h := atlas_transition (𝕜 := ℂ) (n := ∞)
      (chart_mem_atlas (ι → ℂ) i.val) (chart_mem_atlas (ι → ℂ) j.val)
    exact (h.of_le (by simp : (4 : ℕ∞ω) ≤ ∞)).contDiffAt
      ((OpenPartialHomeomorph.open_source _).mem_nhds ⟨hi, hj⟩)

theorem of_manifold_smooth (i : centers ι M) :
    ContMDiffOn 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, ι → ℂ) ∞ ((of_manifold ι M).e i)
      ((of_manifold ι M).e i).source := by
  let := realManifold ι M
  exact contMDiffOn_chart_symm (x := i.val)

variable [T2Space M]

/-- A partition for the chosen finite cover of a compact Hausdorff complex manifold. -/
def manifoldPartition : ChartPartition 𝓘(ℝ, ι → ℂ) (of_manifold ι M).e :=
  letI := realManifold ι M
  ChartPartition.of_cover _ _ (of_manifold ι M).covers

theorem manifoldPartition_smooth (i : centers ι M) :
    ContDiffOn ℝ ∞ ((manifoldPartition ι M).w i ∘ (of_manifold ι M).e i)
      ((of_manifold ι M).e i).source :=
  (manifoldPartition ι M).smooth_on i (of_manifold_smooth ι M i)

end ComplexCover
end Kahler
