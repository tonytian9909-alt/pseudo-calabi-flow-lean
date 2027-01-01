module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Set.Finite.Lattice

/-! # Uniform oscillation from local bounds on a connected compact space

A neighborhood and a bound may depend on the center, but must work
for the entire family there. No continuity of the maps is required.
-/
@[expose] public section
namespace Kahler
open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]

theorem uniform_distance_of_local {Y : Type*} [PseudoMetricSpace Y]
    (P : (X → Y) → Prop) (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ A : ℝ,
      ∀ f, P f → ∀ y ∈ U, dist (f y) (f x) ≤ A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f, P f → ∀ x y, dist (f x) (f y) ≤ A := by
  choose U near A localBound using h
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  let R := {x : X | ∃ B : ℝ, ∀ f, P f → dist (f x) (f o) ≤ B}
  have op : IsOpen R := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨B,hB⟩
    filter_upwards [near x] with y hy
    exact ⟨A x + B,fun f hf => (dist_triangle _ (f x) _).trans
      (add_le_add (localBound x f hf y hy) (hB f hf))⟩
  have oc : IsOpen Rᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [near x] with y hy
    rintro ⟨B,hB⟩
    exact hx ⟨A x + B,fun f hf => (dist_triangle_left _ _ (f y)).trans
      (add_le_add (localBound x f hf y hy) (hB f hf))⟩
  have all : R = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp oc,op⟩
    ⟨o,0,fun f _ => (dist_self (f o)).le⟩
  choose B bound using (show ∀ x, ∃ C : ℝ, ∀ f, P f → dist (f x) (f o) ≤ C from
    fun x => show x ∈ R from all.symm ▸ mem_univ x)
  obtain ⟨s,_,cover⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => near x
  obtain ⟨C,hC⟩ := ((s.finite_toSet).image (fun x => A x + B x)).bddAbove
  have fixed (f) (hf : P f) (y : X) : dist (f y) (f o) ≤ max 0 C := by
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (cover (mem_univ y))
    exact (dist_triangle _ (f x) _).trans ((add_le_add (localBound x f hf y hy)
      (bound x f hf)).trans ((hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)))
  exact ⟨_, add_nonneg (le_max_left _ _) (le_max_left _ _), fun f hf x y =>
    (dist_triangle_right _ _ (f o)).trans (add_le_add (fixed f hf x) (fixed f hf y))⟩

theorem uniform_oscillation_of_local (P : (X → ℝ) → Prop)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ A : ℝ, ∀ f, P f → ∀ y ∈ U, |f y - f x| ≤ A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f, P f → ∀ x y, |f x - f y| ≤ A :=
  uniform_distance_of_local P h

end Kahler
