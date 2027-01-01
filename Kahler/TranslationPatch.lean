module

public import Kahler.ChartTranslation

/-! # A fixed translation region and preservation of prior compact sets -/
@[expose] public section
namespace Kahler.ChartTranslation
open Set Filter Metric
open scoped Topology

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]
  {e : OpenPartialHomeomorph W X} {y : W} (t : ChartTranslation e y)

/-- Fix the new patch before asking for any approximation tolerance. -/
theorem patch :
    ∃ V : Set W, IsOpen V ∧ y ∈ V ∧ V ⊆ e.source ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ V, ∀ d ∈ closedBall (0 : W) r, t.σ (-d) (e z) = e (z - d) ∧ z - d ∈ e.source := by
  obtain ⟨U,hU,V,hV,eq⟩ := mem_nhds_prod_iff.mp t.joint
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨interior V ∩ e.source, isOpen_interior.inter e.open_source,
    ⟨mem_interior_iff_mem_nhds.mpr hV,t.center⟩,inter_subset_right,r,hr,?_⟩
  intro z hz d hd
  have neg : -d ∈ U := sub (by simpa only [mem_closedBall,dist_zero_right,norm_neg] using hd)
  have h : t.α (-d) z = z - d := by
    rw [sub_eq_add_neg]
    exact eq (show (-d,z) ∈ U ×ˢ V from ⟨neg,interior_subset hz.1⟩)
  rw [t.chart _ z hz.2, ← h]
  exact ⟨rfl,t.maps _ hz.2⟩

/-- A single parameter radius keeps an open neighbourhood of a previously
treated compact set within its smooth region. -/
theorem preserve {K U : Set X} (hk : IsCompact K) (op : IsOpen U) (sub : K ⊆ U) :
    ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ O, ∀ d ∈ closedBall (0 : W) r, t.σ (-d) x ∈ U := by
  have ct : Continuous (fun p : W × X => t.σ (-p.1) p.2) :=
    t.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have inside : ({0} : Set W) ×ˢ K ⊆ (fun p : W × X => t.σ (-p.1) p.2) ⁻¹' U := by
    rintro ⟨_,x⟩ ⟨(rfl : _ = 0),h⟩
    simp only [mem_preimage, neg_zero, t.zero]
    exact sub h
  obtain ⟨D,O,hD,hO,mem,ko,fit⟩ := generalized_tube_lemma isCompact_singleton hk
    (op.preimage ct) inside
  obtain ⟨r,hr,small⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds (mem (mem_singleton 0)))
  exact ⟨O,hO,ko,r,hr,fun x hx d hd => fit (show (d,x) ∈ D ×ˢ O from ⟨small hd,hx⟩)⟩

end Kahler.ChartTranslation

