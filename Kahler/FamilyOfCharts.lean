module

public import Kahler.WeightedExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth parameter dependence in a global little Hölder space

The scalar family is given independently of the partition. A single
bounded linear extension on each thickened piece preserves the specified
parameter regularity. The partition identity recovers the original field.
-/
@[expose] public section
namespace Kahler.ComplexCover.Partition
open Little Metric Set

variable {I κ X F P : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : ComplexCover I κ X}

theorem smoothFamily (w : a.Partition) (r : Realization X F)
    (lip : ∀ i, ChartBiLip (a.e i)) {U : Set P} {m : WithTop ℕ∞} (f : P → X → ℝ)
    (h : ∀ i, ∀ D : Set (I → ℂ), [CompactSpace ↥D] → D ⊆ (a.e i).source →
      ∃ g : P → Space r.β ↥D ℝ, ContDiffOn ℝ m g U ∧
        ∀ u ∈ U, ∀ z : D, ev z (g u) = f u (a.e i z)) :
    ∃ G : P → F, ContDiffOn ℝ m G U ∧ ∀ u ∈ U, ∀ x, r.ev x (G u) = f u x := by
  have piece (i : κ) : ∃ G : P → F, ContDiffOn ℝ m G U ∧
      ∀ u ∈ U, ∀ x, r.ev x (G u) = w.w i x * f u x := by
    have hk := w.piece_compact i
    obtain ⟨δ,hδ,src⟩ := hk.exists_cthickening_subset_open (a.e i).open_source (w.piece_subset i)
    let D := cthickening δ (w.piece i)
    let : CompactSpace ↥D := isCompact_iff_compactSpace.mp hk.cthickening
    have sub : w.piece i ⊆ interior D := (self_subset_thickening hδ _).trans
      (thickening_subset_interior_cthickening _ _)
    obtain ⟨T,e⟩ := w.weightedExtension r i (lip i) D sub src
    obtain ⟨g,reg,val⟩ := h i D src
    exact ⟨T ∘ g, T.contDiff.comp_contDiffOn reg, fun u hu => e (g u) (f u) (val u hu)⟩
  choose G reg val using piece
  refine ⟨fun u => ∑ i, G i u, ContDiffOn.sum (fun i _ => reg i), fun u hu x => ?_⟩
  simp only [map_sum, val _ u hu, ← Finset.sum_mul, w.one, one_mul]

end Kahler.ComplexCover.Partition
