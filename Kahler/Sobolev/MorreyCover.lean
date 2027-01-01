module

public import Kahler.Sobolev.MorreyJet
public import Kahler.HolderSpaces.JetRestart
public import Kahler.HolderSpaces.JetLocalBound
import Mathlib.Tactic.Choose

/-! # Uniform second-order Hölder norms from chartwise W³ᵠ control

The W³ᵠ estimates may depend on the chart and the compact set. Enlarge
each partition piece before using Morrey and then take a finite maximum.
-/
@[expose] public section
namespace Kahler.ComplexCover.Partition
open Set Metric MeasureTheory Morrey

variable {I κ X : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  {a : ComplexCover I κ X} (w : a.Partition) (ν : Measure (I → ℂ)) [ν.IsAddHaarMeasure]
  {q α : ℝ}

theorem holderNorm_bound (lip : ∀ i, ChartBiLip (a.e i)) (hq : 1 ≤ q)
    (ha : 0 < α) (lt : α < 1) (gap : α ≤ exponent (I → ℂ) q)
    (P : (X → ℝ) → Prop)
    (localBound : ∀ i (D : Set (I → ℂ)), IsCompact D → D ⊆ (a.e i).source →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ f, P f → ThirdBound ν D q A (f ∘ a.e i)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f, P f →
      ∀ hf : ∀ i, ContDiffOn ℝ 3 (f ∘ a.e i) (a.e i).source, holderNorm lip hf w α ≤ R := by
  have bound (i : κ) : ∃ L : ℝ, ∀ f, P f →
      ∀ hf : ∀ j, ContDiffOn ℝ 3 (f ∘ a.e j) (a.e j).source,
        ‖w.pieceJet α i (w.ofChartBiLip lip ha lt hf)‖ ≤ L := by
    have hk := w.piece_compact i
    obtain ⟨r,hr,sub⟩ := hk.exists_cthickening_subset_open (a.e i).open_source (w.piece_subset i)
    have near := (self_subset_thickening hr (w.piece i)).trans
      (thickening_subset_interior_cthickening _ _)
    obtain ⟨A,hA,cap⟩ := localBound i _ hk.cthickening sub
    obtain ⟨L,_,le⟩ := jet_bound (B := ℝ) ν hk hk.cthickening (a.e i).open_source sub near
      hq ha lt gap hA
    exact ⟨L, fun f hf reg => le _ (reg i) (cap f hf)⟩
  choose L le using bound
  obtain ⟨S,hS⟩ := (finite_range L).bddAbove
  obtain ⟨R,hR,cap⟩ := w.bound_of_pieceJet lip ha (max S 0) (le_max_right _ _)
  refine ⟨R,hR,fun f hf reg => ?_⟩
  rw [holderNorm_eq lip reg w ha lt]
  exact cap _ fun i => (le i f hf reg).trans ((hS (mem_range_self i)).trans (le_max_left _ _))

end Kahler.ComplexCover.Partition
