module

public import Kahler.CoverApproximation
public import Kahler.HolderSpaces.LittleRealization
public import Kahler.HolderSpaces.LittleExtension
import Kahler.SmoothJet

/-! # Extending a little Hölder field with a partition weight

The cutoff is applied on the compact coordinate set before extension by
zero. This works on nonconvex sets and requires no regularity of their
boundary.
-/
@[expose] public section
namespace Kahler.ComplexCover.Partition
open Little

variable {I κ X F : Type*} [Fintype I] [Fintype κ] [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ComplexCover I κ X}

/-- A single linear extension works for every local field. The comparison
function `f` need only agree with the field inside the chosen chart. -/
theorem weightedExtension (w : a.Partition) (r : Realization X F) (i : κ)
    (lip : ChartBiLip (a.e i)) (D : Set (I → ℂ)) [CompactSpace ↥D]
    (sub : w.piece i ⊆ interior D) (src : D ⊆ (a.e i).source) :
    ∃ T : Space r.β ↥D ℝ →L[ℝ] F, ∀ (u : Space r.β ↥D ℝ) (f : X → ℝ),
      (∀ z : D, ev z u = f (a.e i z)) → ∀ x, r.ev x (T u) = w.w i x * f x := by
  let ρ := Jet.field r.pos r.lt (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥D))
    (a.e i).open_source src (w.cutoff i i)
  have val (z : D) : ev z ρ = w.w i (a.e i z) := rfl
  have supp (u : Space r.β ↥D ℝ) : mul ρ u ∈ supported r.β D (w.piece i) ℝ := by
    intro z hz
    have off : a.e i z ∉ tsupport (w.w i) :=
      fun h => hz ⟨_,h,(a.e i).left_inv (src z.property)⟩
    rw [ev_mul, val, image_eq_zero_of_notMem_tsupport off, zero_mul]
  let cut := (mul ρ).codRestrict (supported r.β D (w.piece i) ℝ) supp
  let ext := extend (B := ℝ) r.pos lip (w.piece_compact i) sub src
  refine ⟨r.equiv.symm.toContinuousLinearMap.comp (ext.comp cut), fun u f h x => ?_⟩
  refine (r.ev_symm x (ext (cut u))).trans ?_
  by_cases hx : x ∈ a.e i '' w.piece i
  · obtain ⟨z,hz,rfl⟩ := hx
    let y : D := ⟨z,interior_subset (sub hz)⟩
    refine (ev_extend r.pos lip (w.piece_compact i) sub src (cut u) y).trans ?_
    exact (ev_mul ρ u y).trans (congrArg₂ (· * ·) (val y) (h y))
  · have off : x ∉ tsupport (w.w i) :=
      fun h => hx ⟨_,⟨x,h,rfl⟩,(a.e i).right_inv (w.support i h)⟩
    rw [image_eq_zero_of_notMem_tsupport off, zero_mul]
    exact ev_extend_of_notMem r.pos lip (w.piece_compact i) sub src (cut u) hx

end Kahler.ComplexCover.Partition
