module

public import Kahler.Sobolev.MorreyInterior
public import Kahler.ChartTranslationLip
public import Kahler.CompactCover

/-! # Global Hölder estimates from interior Morrey bounds

The local moment bounds may depend on the chart and the compact
coordinate piece, but must be uniform over the family. Compactness
of the space of pairs gives one Hölder constant without reducing the
exponent or requiring a preferred finite atlas.
-/
@[expose] public section
namespace Kahler
open Set Filter Metric MeasureTheory
open scoped Topology

variable {M B : Type*} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup B]

/-- Local bounds on values control pairs off the diagonal. Close to the
diagonal use the given common Hölder estimate. The neighborhoods and
constants need not depend continuously on the center. -/
theorem holder_family_of_local_bounds {S : Set (M → B)} {γ : ℝ} (hγ : 0 ≤ γ)
    (loc : ∀ x : M, (∃ A : ℝ, ∀ᶠ y in 𝓝 x, ∀ f ∈ S, ‖f y‖ ≤ A) ∧
      ∃ H : ℝ, ∀ᶠ p : M × M in 𝓝 (x,x), ∀ f ∈ S,
        ‖f p.1 - f p.2‖ ≤ H * dist p.1 p.2 ^ γ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ S, ∀ x y, ‖f x - f y‖ ≤ L * dist x y ^ γ := by
  have near (x y : M) : ∃ C : ℝ, ∀ᶠ p : M × M in 𝓝 (x,y), ∀ f ∈ S,
      ‖f p.1 - f p.2‖ ≤ C * dist p.1 p.2 ^ γ := by
    by_cases e : x = y
    · subst y
      exact (loc x).2
    obtain ⟨A,hA⟩ := (loc x).1
    obtain ⟨D,hD⟩ := (loc y).1
    obtain ⟨C,hC⟩ := exists_gt ((A + D) / dist x y ^ γ)
    have ct : Continuous (fun p : M × M => C * dist p.1 p.2 ^ γ) :=
      continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const (fun _ => .inr hγ))
    have lt := (div_lt_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr e) γ)).mp hC
    refine ⟨C,?_⟩
    filter_upwards [continuousAt_fst.eventually hA, continuousAt_snd.eventually hD,
      ct.continuousAt.eventually (lt_mem_nhds lt)] with p hx hy hp f hf
    exact (norm_sub_le _ _).trans ((add_le_add (hx f hf) (hy f hf)).trans hp.le)
  have all : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝ˢ (univ : Set (M × M)), ∀ f ∈ S,
      ‖f z.2.1 - f z.2.2‖ ≤ z.1 * dist z.2.1 z.2.2 ^ γ := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    rintro ⟨x,y⟩ _
    obtain ⟨C,h⟩ := near x y
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C), tendsto_snd.eventually h]
      with z hz hp f hf
    exact (hp f hf).trans (mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨L,hL,bound⟩ := ((eventually_ge_atTop 0).and all.curry).exists
  exact ⟨L,hL,fun f hf x y => bound.self_of_nhdsSet (x,y) (mem_univ _) f hf⟩

namespace ComplexCover
open Morrey

variable {ι κ : Type*} [Fintype ι] {a : ComplexCover ι κ M}
  (ν : Measure (ι → ℂ)) [ν.IsAddHaarMeasure] {q : ℝ}

/-- Only the inverse coordinate maps are used in the metric comparison.
The exponent is taken at the real dimension of the coordinate space. -/
theorem global_morrey_norm [NormedSpace ℝ B] [CompleteSpace B]
    (lip : ∀ i, ChartBiLip (a.e i)) {S : Set (M → B)}
    (reg : ∀ f ∈ S, ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source)
    (hq : 1 ≤ q) (pos : 0 < exponent (ι → ℂ) q)
    (cap : ∀ i (D : Set (ι → ℂ)), IsCompact D → D ⊆ (a.e i).source →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ f ∈ S, FirstBound ν D q A (f ∘ a.e i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ S, ∀ x y,
      ‖f x - f y‖ ≤ L * dist x y ^ exponent (ι → ℂ) q := by
  apply holder_family_of_local_bounds pos.le
  intro x
  obtain ⟨i,K,hk,src,nb⟩ := a.compact_neighbourhood x
  let e := a.e i
  have piece : ∀ᶠ y in 𝓝 x, y ∈ e.target ∧ e.symm y ∈ K := by
    filter_upwards [nb] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨e.map_source (src hz), by rwa [e.left_inv (src hz)]⟩
  obtain ⟨r,hr,sub⟩ := hk.exists_cthickening_subset_open e.open_source src
  obtain ⟨A,hA,bd⟩ := cap i _ hk.cthickening sub
  have fit : cthickening (2 * (r/2)) K ⊆ cthickening r K := by
    rw [mul_div_cancel₀ _ two_ne_zero]
  have hm := mass_pos ν
  have hc : 0 ≤ cost ν q A :=
    div_nonneg (mul_nonneg zero_le_two (add_nonneg hm.le hA)) pos.le
  constructor
  · refine ⟨(cost ν q A * (r/2) ^ exponent (ι → ℂ) q +
      (mass ν + A) * (r/2) ^ (-(Module.finrank ℝ (ι → ℂ) : ℝ) / q)) / mass ν,?_⟩
    filter_upwards [piece] with y hy f hf
    have h := sup_bound ν hk.cthickening e.open_source sub fit hq pos
      (reg f hf i) (bd f hf) (half_pos hr) hy.2
    rwa [Function.comp_apply, e.right_inv hy.1] at h
  · have hx := piece.self_of_nhds.1
    obtain ⟨L,s,hs,hsL⟩ := (lip i).2 x hx
    have near := piece.and (eventually_mem_set.mpr hs)
    have d : ContinuousAt (fun p : M × M => dist (e.symm p.1) (e.symm p.2)) (x,x) :=
      ((e.continuousAt_symm hx).comp continuousAt_fst).dist
        ((e.continuousAt_symm hx).comp continuousAt_snd)
    have small : ∀ᶠ p : M × M in 𝓝 (x,x), dist (e.symm p.1) (e.symm p.2) < r/2 :=
      d.eventually (gt_mem_nhds (by simpa using half_pos hr))
    refine ⟨2 * cost ν q A / mass ν * (L : ℝ) ^ exponent (ι → ℂ) q,?_⟩
    filter_upwards [continuousAt_fst.eventually near, continuousAt_snd.eventually near, small]
      with p hy hz h f hf
    have le := near_bound ν hk.cthickening e.open_source sub fit hq pos
      (reg f hf i) (bd f hf) hy.1.2 hz.1.2 h.le
    rw [Function.comp_apply, Function.comp_apply, e.right_inv hy.1.1, e.right_inv hz.1.1] at le
    rw [mul_assoc, ← Real.mul_rpow L.coe_nonneg dist_nonneg]
    exact le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (hsL.dist_le_mul _ hy.2 _ hz.2) pos.le)
      (div_nonneg (mul_nonneg zero_le_two hc) hm.le))

theorem global_morrey (lip : ∀ i, ChartBiLip (a.e i)) {S : Set (M → ℝ)}
    (reg : ∀ f ∈ S, ∀ i, ContDiffOn ℝ 1 (f ∘ a.e i) (a.e i).source)
    (hq : 1 ≤ q) (pos : 0 < exponent (ι → ℂ) q)
    (cap : ∀ i (D : Set (ι → ℂ)), IsCompact D → D ⊆ (a.e i).source →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ f ∈ S, FirstBound ν D q A (f ∘ a.e i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ S, ∀ x y,
      |f x - f y| ≤ L * dist x y ^ exponent (ι → ℂ) q := by
  simpa only [Real.norm_eq_abs] using global_morrey_norm ν lip reg hq pos cap

end ComplexCover
end Kahler
