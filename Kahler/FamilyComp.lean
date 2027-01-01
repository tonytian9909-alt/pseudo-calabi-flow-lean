module

public import Kahler.HolderSpaces.LittleFamily

/-! # Local composition of little Hölder families

Only the two moving arguments need a common distance bound. In particular
the inner map can collapse points or be defined arbitrarily outside the
coordinate neighbourhood.
-/
@[expose] public section
namespace Kahler.Little.FamilyAt
open Filter
open scoped Topology NNReal

variable {β : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Metric
variable {A X Y : Type*} [TopologicalSpace A] [MetricSpace X] [MetricSpace Y]
  {b : A} {x : X}

theorem comp {f : A → Y → E} {g : A → X → Y} (h : FamilyAt β f b (g b x))
    (hb : 0 < β) (ct : ContinuousAt (fun p : A × X => g p.1 p.2) (b,x))
    (lip : ∃ K : ℝ≥0, ∀ᶠ p : A × X × X in 𝓝 (b,x,x),
      dist (g p.1 p.2.1) (g p.1 p.2.2) ≤ K * dist p.2.1 p.2.2) :
    FamilyAt β (fun a y => f a (g a y)) b x := by
  refine ⟨h.value.tendsto.comp (continuousAt_fst.prodMk_nhds ct), ?_⟩
  obtain ⟨K, hk⟩ := lip
  have left : Tendsto (fun p : A × X × X => g p.1 p.2.1) (𝓝 (b,x,x)) (𝓝 (g b x)) :=
    ct.tendsto.comp ((continuous_fst.prodMk continuous_snd.fst).tendsto (b,x,x))
  have right : Tendsto (fun p : A × X × X => g p.1 p.2.2) (𝓝 (b,x,x)) (𝓝 (g b x)) :=
    ct.tendsto.comp ((continuous_fst.prodMk continuous_snd.snd).tendsto (b,x,x))
  have near := h.inc.tendsto.comp ((continuous_fst.tendsto (b,x,x)).prodMk_nhds (left.prodMk_nhds right))
  have small := near.norm.const_mul ((K : ℝ)^β)
  rw [quotient_diag, norm_zero, mul_zero] at small
  rw [ContinuousAt, quotient_diag, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  obtain ⟨U,hU,V,hV,all⟩ := mem_nhds_prod_iff.mp hk
  obtain ⟨L,hL,R,hR,sub⟩ := mem_nhds_prod_iff.mp hV
  have hLR := inter_mem hL hR
  rw [nhds_prod_eq, nhds_prod_eq]
  filter_upwards [prod_mem_prod hU (prod_mem_prod hLR hLR)] with p hp
  have localLip : LipschitzOnWith K (g p.1) (L ∩ R) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz =>
      all (show (p.1,y,z) ∈ U ×ˢ V from ⟨hp.1,sub ⟨hy.1,hz.2⟩⟩)
  exact norm_quotient_comp_le hb (f p.1) localLip.to_restrict
    (⟨_,hp.2.1⟩,⟨_,hp.2.2⟩)

theorem of_lip {f : A → X → E} (hb : 0 < β) (lt : β < 1)
    (ct : ContinuousAt (fun p : A × X => f p.1 p.2) (b,x))
    (lip : ∃ K : ℝ≥0, ∀ᶠ p : A × X × X in 𝓝 (b,x,x),
      dist (f p.1 p.2.1) (f p.1 p.2.2) ≤ K * dist p.2.1 p.2.2) :
    FamilyAt β f b x := by
  have h : FamilyAt β (fun _ : A => id) b (f b x) :=
    ⟨continuousAt_snd, ((continuous_quotient_lipschitz hb lt
      (LipschitzWith.id (α := E))).comp continuous_snd).continuousAt⟩
  exact h.comp (g := f) hb ct lip

end Metric

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {b : A} {x : X} {f : A → X → E}

/-- Restrict a joint local Lipschitz estimate to pairs with the same parameter. -/
theorem lip_of_contDiffAt (h : ContDiffAt ℝ 1 (fun p : A × X => f p.1 p.2) (b,x)) :
    ∃ K : ℝ≥0, ∀ᶠ p : A × X × X in 𝓝 (b,x,x),
      dist (f p.1 p.2.1) (f p.1 p.2.2) ≤ K * dist p.2.1 p.2.2 := by
  obtain ⟨K, s, hs, hk⟩ := h.exists_lipschitzOnWith
  refine ⟨K, ?_⟩
  filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (b,x,x)) hs,
    ((continuous_fst.prodMk continuous_snd.snd).tendsto (b,x,x)) hs] with p h₁ h₂
  have e := hk.dist_le_mul (p.1,p.2.1) h₁ (p.1,p.2.2) h₂
  simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using e

theorem of_contDiffAt (hb : 0 < β) (lt : β < 1)
    (h : ContDiffAt ℝ 1 (fun p : A × X => f p.1 p.2) (b,x)) :
    FamilyAt β f b x :=
  of_lip hb lt h.continuousAt (lip_of_contDiffAt (f := f) h)

end Kahler.Little.FamilyAt
