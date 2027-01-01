module

public import Kahler.ComplexCover

/-! # Uniform bounds on a compact subset of a complex cover

Choose a compact coordinate neighbourhood inside a chart at each
point. A large enough constant on a compact domain may then be used
uniformly over the original space, even if the property to be bounded
uses a discontinuous choice of chart or frame.
-/
@[expose] public section
namespace Kahler.ComplexCover
open Filter Set
open scoped Topology

variable {ι κ M : Type*} [Fintype ι] [TopologicalSpace M] (a : ComplexCover ι κ M)

/-- A point and a compact coordinate piece whose image is a neighbourhood.
No global finiteness of the coordinate cover is needed. -/
theorem compact_neighbourhood (x : M) :
    ∃ (i : κ) (K : Set (ι → ℂ)), IsCompact K ∧ K ⊆ (a.e i).source ∧
      a.e i '' K ∈ 𝓝 x := by
  obtain ⟨K, hc, hm, hk⟩ := exists_compact_subset (a.e _).open_source (a.point_mem x)
  refine ⟨a.index x, K, hc, hk, ?_⟩
  simpa only [point_eq] using
    (a.e _).image_mem_nhds (a.point_mem x) (mem_interior_iff_mem_nhds.mp hm)

/-- The property holds for every larger constant. This formulation
allows compact sets to be joined by taking the maximum. -/
theorem uniform_of_charts {S : Set M} (hs : IsCompact S) (P : ℝ → M → Prop)
    (h : ∀ (i : κ) (K : Set (ι → ℂ)), IsCompact K → K ⊆ (a.e i).source →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ d ≥ c, ∀ y ∈ K, P d (a.e i y)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ d ≥ c, ∀ x ∈ S, P d x := by
  refine hs.induction_on (p := fun s => ∃ c : ℝ, 0 ≤ c ∧ ∀ d ≥ c, ∀ x ∈ s, P d x)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t st ⟨c, hc, h⟩
    exact ⟨c, hc, fun d hd x hx => h d hd x (st hx)⟩
  · rintro s t ⟨c, hc, h₁⟩ ⟨b, _, h₂⟩
    refine ⟨max c b, hc.trans (le_max_left _ _), ?_⟩
    rintro d hd x (hx | hx)
    · exact h₁ d ((le_max_left _ _).trans hd) x hx
    · exact h₂ d ((le_max_right _ _).trans hd) x hx
  · intro x _
    obtain ⟨i, K, hc, hk, hm⟩ := a.compact_neighbourhood x
    obtain ⟨c, h₀, bound⟩ := h i K hc hk
    refine ⟨a.e i '' K, mem_nhdsWithin_of_mem_nhds hm, c, h₀, ?_⟩
    rintro d hd _ ⟨y, hy, rfl⟩
    exact bound d hd y hy

end Kahler.ComplexCover
