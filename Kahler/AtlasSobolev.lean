module

public import Kahler.CoverShrink
public import Kahler.Sobolev.MorreyVolume

/-! # Finite-atlas Sobolev norms of classical functions

The domains cover the manifold and have compact closure inside the
original chart domains. The choice can be made before selecting a
function and can include any one prescribed compact coordinate set.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCover
open Set MeasureTheory Morrey

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace X]
  {a : ComplexCover ι κ X}

/-- Enlarge one member of a shrinking so that the smaller chart
contains the given compact coordinate set. -/
theorem shrink_containing [NormalSpace X] [T2Space X] {i : κ} {D : Set (ι → ℂ)}
    (hd : IsCompact D) (sub : D ⊆ (a.e i).source) :
    ∃ r : a.Shrink, D ⊆ (r.atlas.e i).source := by
  classical
  have compact := hd.image_of_continuousOn ((a.e i).continuousOn.mono sub)
  obtain ⟨U,ho,incl,inside⟩ := normal_exists_closure_subset compact.isClosed (a.e i).open_target
    (image_subset_iff.mpr fun _ hy => (a.e i).map_source (sub hy))
  let s := a.shrink
  let r : a.Shrink := {
    domain := fun j => s.domain j ∪ if j = i then U else ∅
    isOpen := fun j => (s.isOpen j).union (by split <;> first | exact ho | exact isOpen_empty)
    covers := fun x => (s.covers x).imp fun _ hx => Or.inl hx
    inside := fun j => by
      rw [closure_union]
      refine union_subset (s.inside j) ?_
      by_cases e : j = i
      · simpa [e] using inside
      · simp [e] }
  refine ⟨r,fun y hy => ⟨sub hy,Or.inr ?_⟩⟩
  simpa using incl (mem_image_of_mem (a.e i) hy)

namespace Shrink

variable (r : a.Shrink) (μ : Measure (ι → ℂ))

/-- Sum of unrooted moments over the charts and all orders up to k.
Use on smooth functions with compact chart closures. -/
def jetMoment (k : ℕ) (q : ℝ) (f : X → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.range (k+1), ∫ y in closure (r.atlas.e i).source,
    ‖iteratedFDeriv ℝ j (f ∘ a.e i) y‖ ^ q ∂μ

theorem moment_le_jetMoment {k j : ℕ} (hj : j ≤ k) (q : ℝ) (f : X → ℝ) (i : κ) :
    (∫ y in closure (r.atlas.e i).source, ‖iteratedFDeriv ℝ j (f ∘ a.e i) y‖ ^ q ∂μ) ≤
      r.jetMoment μ k q f := by
  unfold jetMoment
  refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑ m ∈ Finset.range (k+1),
    ∫ y in closure (r.atlas.e l).source, ‖iteratedFDeriv ℝ m (f ∘ a.e l) y‖ ^ q ∂μ)
      (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun m => ∫ y in closure (r.atlas.e i).source,
    ‖iteratedFDeriv ℝ m (f ∘ a.e i) y‖ ^ q ∂μ) (fun _ _ => integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Read the four classical moments in a fixed chart. -/
theorem thirdBound {q A : ℝ} (hq : 0 < q) (hA : 0 ≤ A) {f : X → ℝ}
    (h : (r.jetMoment μ 3 q f) ^ q⁻¹ ≤ A) (i : κ) :
    ThirdBound μ (closure (r.atlas.e i).source) q (A ^ q) (f ∘ a.e i) := by
  have nn : 0 ≤ r.jetMoment μ 3 q f := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have cap (j : ℕ) (hj : j ≤ 3) :=
    (r.moment_le_jetMoment μ hj q f i).trans ((Real.rpow_inv_le_iff_of_pos nn hA hq).mp h)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa only [norm_iteratedFDeriv_zero] using cap 0 (by decide)
  · simpa only [norm_iteratedFDeriv_one] using cap 1 (by decide)
  · have h2 := cap 2 (by decide)
    simp_rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h2
    exact h2
  · have h3 := cap 3 (by decide)
    simp_rw [← norm_iteratedFDeriv_fderiv (n := 2),
      ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h3
    exact h3

end Shrink
end Kahler.ComplexCover
