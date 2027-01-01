module

public import Kahler.CoverShrink
public import Kahler.Rechart
import Mathlib.Topology.ShrinkingLemma

/-! # Finite refinements subordinate to prescribed coordinate neighbourhoods

Different points may require different restrictions of the same chart.
Keep the chosen centres as indices so that each restriction retains the
original coordinate functions and its own local data.
-/

@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

/-- Reindex the cover by finitely many centres, with no change of coordinates. -/
def repeatCharts (s : Finset M)
    (cov : ∀ x, ∃ i : s, x ∈ (a.e (a.index i.val)).target) : a.Rechart ↥s where
  old i := a.index i.val
  change _ := Homeomorph.refl _
  hol _ := contDiff_id
  inv _ := contDiff_id
  covers := cov

/-- Choose a finite covering family, then shrink inside the images of the
given neighbourhoods. The original atlas need not be finite. -/
theorem exists_local_refinement [CompactSpace M] [T2Space M] (U : M → Set (ι → ℂ))
    (op : ∀ x, IsOpen (U x)) (center : ∀ x, a.point x ∈ U x)
    (inside : ∀ x, U x ⊆ (a.e (a.index x)).source) :
    ∃ (s : Finset M) (cov : ∀ x, ∃ i : s, x ∈ (a.e (a.index i.val)).target)
      (r : (a.repeatCharts s cov).atlas.Shrink), ∀ i : s, (r.atlas.e i).source ⊆ U i.val := by
  let V (x : M) := a.e (a.index x) '' U x
  have openV (x : M) : IsOpen (V x) :=
    (a.e _).isOpen_image_of_subset_source (op x) (inside x)
  have sub (x : M) : V x ⊆ (a.e (a.index x)).target :=
    image_subset_iff.mpr fun _ hy => (a.e _).map_source (inside x hy)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V openV
    (fun x _ => mem_iUnion.mpr ⟨x,a.point x,center x,a.point_eq x⟩)
  have cover (x : M) : ∃ i : s, x ∈ V i.val := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  have cov (x : M) : ∃ i : s, x ∈ (a.e (a.index i.val)).target := by
    obtain ⟨i,hi⟩ := cover x
    exact ⟨i,sub _ hi⟩
  obtain ⟨D,covers,openD,small⟩ := exists_iUnion_eq_closure_subset
    (fun i : s => openV i.val) (fun _ => Set.toFinite _)
    (eq_univ_of_forall fun x => mem_iUnion.mpr (cover x))
  let r : (a.repeatCharts s cov).atlas.Shrink :=
    ⟨D,openD,fun x => mem_iUnion.mp (covers.symm ▸ mem_univ x),fun i => (small i).trans (sub i.val)⟩
  refine ⟨s,cov,r,fun i y hy => ?_⟩
  have mem : a.e (a.index i.val) y ∈ V i.val := small i (subset_closure hy.2)
  obtain ⟨z,hz,eq⟩ := mem
  have e : z = y := (a.e (a.index i.val)).injOn (inside i.val hz) hy.1 eq
  exact e ▸ hz

end Kahler.ComplexCover
