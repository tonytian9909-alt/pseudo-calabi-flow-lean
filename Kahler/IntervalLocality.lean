module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-! # Locality on closed subintervals

An endpoint belonging to the original interval only requires a one-sided
neighbourhood. Unique differentiability excludes isolated time points,
where tests on positive-length subintervals would be vacuous.
-/

@[expose] public section
namespace Kahler
open Set Filter
open scoped Topology

variable {s : Set ℝ}

/-- A closed subinterval of positive length containing a relative
neighbourhood of the prescribed time. -/
theorem exists_Icc_mem_nhdsWithin (cv : Convex ℝ s) (unique : UniqueDiffOn ℝ s)
    {t : ℝ} (ht : t ∈ s) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ s ∧ Icc l r ∈ 𝓝[s] t := by
  obtain ⟨l, hl, left⟩ : ∃ l ∈ s, Ici l ∈ 𝓝[s] t := by
    by_cases h : ∃ y ∈ s, y < t
    · obtain ⟨y, hy, lt⟩ := h
      exact ⟨y, hy, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds lt)⟩
    · exact ⟨t, ht, mem_of_superset self_mem_nhdsWithin
        (fun y hy => le_of_not_gt fun lt => h ⟨y, hy, lt⟩)⟩
  obtain ⟨r, hr, right⟩ : ∃ r ∈ s, Iic r ∈ 𝓝[s] t := by
    by_cases h : ∃ y ∈ s, t < y
    · obtain ⟨y, hy, lt⟩ := h
      exact ⟨y, hy, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds lt)⟩
    · exact ⟨t, ht, mem_of_superset self_mem_nhdsWithin
        (fun y hy => le_of_not_gt fun lt => h ⟨y, hy, lt⟩)⟩
  have near : Icc l r ∈ 𝓝[s] t := inter_mem left right
  refine ⟨l, r, ?_, cv.ordConnected.out hl hr, near⟩
  have tin := mem_of_mem_nhdsWithin ht near
  have := accPt_principal_iff_nhdsWithin.mp (unique t ht).accPt
  have punctured : Icc l r ∈ 𝓝[s \ {t}] t := nhdsWithin_mono t sdiff_subset near
  obtain ⟨y, hy, _, ne⟩ := Filter.nonempty_of_mem (inter_mem punctured self_mem_nhdsWithin)
  rcases lt_or_gt_of_ne (show y ≠ t from ne) with lt | gt
  · exact (hy.1.trans_lt lt).trans_le tin.2
  · exact (tin.1.trans_lt gt).trans_le hy.2

/-- Joint regularity follows from regularity on every nondegenerate
closed time interval, without any openness assumption on the spatial set. -/
theorem contDiffOn_prod_of_Icc {W B : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (cv : Convex ℝ s) (unique : UniqueDiffOn ℝ s)
    {U : Set W} {f : ℝ × W → B} {m : WithTop ℕ∞}
    (h : ∀ l r : ℝ, l < r → Icc l r ⊆ s → ContDiffOn ℝ m f (Icc l r ×ˢ U)) :
    ContDiffOn ℝ m f (s ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨l, r, lt, sub, near⟩ := exists_Icc_mem_nhdsWithin cv unique ht
  have reg := h l r lt sub (t, x) ⟨mem_of_mem_nhdsWithin ht near, hx⟩
  exact reg.mono_of_mem_nhdsWithin
    (mem_nhdsWithin_prod_iff.mpr ⟨_, near, _, self_mem_nhdsWithin, Subset.rfl⟩)

end Kahler
