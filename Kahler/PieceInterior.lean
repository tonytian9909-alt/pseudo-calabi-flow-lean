module

public import Kahler.CoverApproximation
public import Kahler.CoverResolvent

/-! # Interiors of the chart pieces of a partition

The open nonzero sets of the weights cover the manifold. In each chart
their images are dense in the corresponding piece, so interior regularity
can be used independently of any smoothness of the piece's boundary.
-/
@[expose] public section
namespace Kahler.ComplexCover.Partition

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace M]
  {a : ComplexCover ι κ M} (w : a.Partition)

private theorem support_interior (i : κ) :
    (a.e i).symm '' Function.support (w.w i) ⊆ interior (w.piece i) := by
  have sub := (subset_tsupport (w.w i)).trans (w.support i)
  exact interior_maximal (Set.image_mono (subset_tsupport (w.w i)))
    ((a.e i).symm.isOpen_image_of_subset_source (w.continuous i).isOpen_support sub)

theorem piece_dense (i : κ) : w.piece i ⊆ closure (interior (w.piece i)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact closure_mono (w.support_interior i)
    (mem_closure_image ((a.e i).symm.continuousAt (w.support i hx)) hx)

theorem piece_interior_cover (x : M) : ∃ i, ∃ y ∈ interior (w.piece i), a.e i y = x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((w.one x).trans_ne one_ne_zero)
  have hx := Function.mem_support.mpr hi
  exact ⟨i, _, w.support_interior i ⟨x, hx, rfl⟩,
    (a.e i).right_inv (w.support i (subset_tsupport (w.w i) hx))⟩

theorem twice_of_piece {f : M → ℝ}
    (h : ∀ i, ContDiffOn ℝ 2 (f ∘ a.e i) (interior (w.piece i))) : a.Twice f := by
  intro i y hi
  obtain ⟨j, z, hz, e⟩ := w.piece_interior_cover (a.e i y)
  have hs := w.piece_subset j (interior_subset hz)
  have hj : a.e i y ∈ (a.e j).target := e ▸ (a.e j).map_source hs
  have ht : a.tr i j y ∈ interior (w.piece j) := by
    rwa [tr, Function.comp_apply, ← e, (a.e j).left_inv hs]
  have d : ContDiffAt ℝ 2 (a.tr i j) y :=
    ((a.transition i j y hi hj).restrict_scalars ℝ).of_le (by norm_num)
  have df := (h j).contDiffAt (isOpen_interior.mem_nhds ht)
  exact ((df.comp y d).congr_of_eventuallyEq
    ((a.tr_local hi hj).mono fun _ he => congrArg f he.symm)).contDiffWithinAt

end Kahler.ComplexCover.Partition
