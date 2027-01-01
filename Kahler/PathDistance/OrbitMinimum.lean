module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Nearest points on parametrized subsets of a metric slice

Distances between admissible potentials can be defined on a larger
function space. Only the slice needs the pseudometric identities.
Compactness of a parametrization near one point suffices for existence.
Separation and a midpoint inequality enter only for uniqueness.
-/
@[expose] public section
namespace Kahler
open Set Filter Metric
open scoped Topology

variable {X : Type*} {d : X → X → ℝ} {S : Set X}

/-- The distance is unrestricted off the given set. -/
structure PseudoMetricOn (d : X → X → ℝ) (S : Set X) : Prop where
  diag : ∀ {x}, x ∈ S → d x x = 0
  symm : ∀ {x y}, x ∈ S → y ∈ S → d x y = d y x
  triangle : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → d x z ≤ d x y + d y z

namespace PseudoMetricOn

variable (h : PseudoMetricOn d S) {g o x y : X}
include h

theorem nonneg (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ d x y := by
  have t := h.triangle hx hy hx
  rw [h.diag hx, h.symm hy hx] at t
  linarith only [t]

/-- Only points in this ball can improve the distance from the base point. -/
theorem radius (ho : o ∈ S) (hg : g ∈ S) (hx : x ∈ S)
    (near : d g x ≤ d g o) : d o x ≤ 2 * d o g := by
  rw [two_mul]
  exact (h.triangle ho hg hx).trans (add_le_add le_rfl (near.trans_eq (h.symm hg ho)))

section
variable {E : Type*} [TopologicalSpace E] {Φ : E → X} {K : Set E}

/-- Continuity of distance to a fixed point, without a topology on X. -/
theorem continuousOn_dist (hg : g ∈ S) (maps : MapsTo Φ K S)
    (ct : ∀ v ∈ K, ContinuousWithinAt (fun w => d (Φ w) (Φ v)) K v) :
    ContinuousOn (fun w => d g (Φ w)) K := by
  intro v hv
  have small : Tendsto (fun w => d (Φ w) (Φ v)) (𝓝[K] v) (𝓝 0) := by
    rw [← h.diag (maps hv)]
    exact ct v hv
  have c : Tendsto (fun _ : E => d g (Φ v)) (𝓝[K] v) (𝓝 (d g (Φ v))) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using c.sub small)
    (by simpa only [add_zero] using c.add small) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact sub_le_iff_le_add.mpr (h.triangle hg (maps hw) (maps hv))
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (h.triangle hg (maps hv) (maps hw)).trans_eq
      (congrArg (d g (Φ v) + ·) (h.symm (maps hv) (maps hw)))

/-- A compact chart covering the relevant part of the orbit suffices.
No inverse or injectivity of the parametrization is required. -/
theorem exists_nearest_of_compact {O : Set X} (hg : g ∈ S) (ho : o ∈ O)
    (sub : O ⊆ S) (compact : IsCompact K) (maps : MapsTo Φ K O)
    (ct : ∀ v ∈ K, ContinuousWithinAt (fun w => d (Φ w) (Φ v)) K v)
    (cover : ∀ x ∈ O, d o x ≤ 2 * d o g → x ∈ Φ '' K) :
    ∃ v ∈ K, ∀ x ∈ O, d g (Φ v) ≤ d g x := by
  have encloses (x) (hx : x ∈ O) (near : d g x ≤ d g o) :=
    cover x hx (h.radius (sub ho) hg (sub hx) near)
  obtain ⟨u,hu,rfl⟩ := encloses o ho le_rfl
  obtain ⟨v,hv,minimal⟩ := compact.exists_isMinOn ⟨u,hu⟩
    (h.continuousOn_dist hg (fun _ hw => sub (maps hw)) ct)
  refine ⟨v,hv,fun x hx => ?_⟩
  rcases le_total (d g x) (d g (Φ u)) with near|far
  · obtain ⟨w,hw,rfl⟩ := encloses x hx near
    exact minimal hw
  exact (minimal hu).trans far

end

/-- A radially expanding chart on a finite-dimensional space admits a
nearest point. The radius is measured in the norm of the parameter. -/
theorem exists_nearest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : E → X} (hg : g ∈ S)
    (maps : ∀ v, Φ v ∈ S) (base : Φ 0 = o) (radial : ∀ v, ‖v‖ ≤ d o (Φ v))
    (ct : ∀ v, ContinuousAt (fun w => d (Φ w) (Φ v)) v) :
    ∃ v, ‖v‖ ≤ 2 * d o g ∧ ∀ w, d g (Φ v) ≤ d g (Φ w) := by
  let := FiniteDimensional.proper ℝ E
  have cover : ∀ x ∈ range Φ, d o x ≤ 2 * d o g → x ∈ Φ '' closedBall 0 (2 * d o g) := by
    rintro _ ⟨v,rfl⟩ le
    exact ⟨v,by simpa only [mem_closedBall,dist_zero_right] using (radial v).trans le,rfl⟩
  obtain ⟨v,hv,minimal⟩ := h.exists_nearest_of_compact hg (show o ∈ range Φ from ⟨0,base⟩)
    (range_subset_iff.mpr maps) (isCompact_closedBall _ _) (fun w _ => mem_range_self w)
    (fun w _ => (ct w).continuousWithinAt) cover
  exact ⟨v,by simpa only [mem_closedBall,dist_zero_right] using hv,
    fun w => minimal _ (mem_range_self w)⟩

/-- Two minimizers agree if the comparison set admits the CAT(0)
midpoint estimate for distances from g. Separation is needed only on O. -/
theorem nearest_unique {O : Set X} (hg : g ∈ S) (sub : O ⊆ S)
    (sep : ∀ x ∈ O, ∀ y ∈ O, d x y = 0 → x = y)
    (mid : ∀ x ∈ O, ∀ y ∈ O, ∃ m ∈ O,
      d g m ^ 2 ≤ (d g x ^ 2 + d g y ^ 2) / 2 - d x y ^ 2 / 4)
    (hx : x ∈ O) (hy : y ∈ O)
    (px : ∀ z ∈ O, d g x ≤ d g z) (py : ∀ z ∈ O, d g y ≤ d g z) :
    x = y := by
  obtain ⟨m,hm,estimate⟩ := mid x hx y hy
  have low := (sq_le_sq₀ (h.nonneg hg (sub hx)) (h.nonneg hg (sub hm))).mpr (px m hm)
  rw [le_antisymm (py x hx) (px y hy)] at estimate
  apply sep x hx y hy
  exact eq_zero_of_pow_eq_zero (show d x y ^ 2 = 0 by linarith only [low,estimate,sq_nonneg (d x y)])

end PseudoMetricOn
end Kahler
