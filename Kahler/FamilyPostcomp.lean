module

public import Kahler.HolderSpaces.LittleFamily

/-! # Local postcomposition of little Hölder families

The outer function needs a Lipschitz bound only near the base value.
This allows functions defined smoothly on an open set, such as the
logarithm of a positive determinant.
-/
@[expose] public section
namespace Kahler.Little.FamilyAt
open Filter
open scoped Topology NNReal

variable {A X E F : Type*} [TopologicalSpace A] [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {β : ℝ} {f : A → X → E} {b : A} {x : X} {g : E → F}

theorem postcomp (h : FamilyAt β f b x)
    (lip : ∃ K : ℝ≥0, ∃ s ∈ 𝓝 (f b x), LipschitzOnWith K g s) :
    FamilyAt β (fun a y => g (f a y)) b x := by
  obtain ⟨K,s,hs,hl⟩ := lip
  refine ⟨(hl.continuousOn.continuousAt hs).tendsto.comp h.value.tendsto, ?_⟩
  have small := h.inc.tendsto.norm.const_mul (K : ℝ)
  rw [quotient_diag, norm_zero, mul_zero] at small
  rw [ContinuousAt, quotient_diag, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  have near := h.value.preimage_mem_nhds hs
  filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (b,x,x)) near,
    ((continuous_fst.prodMk continuous_snd.snd).tendsto (b,x,x)) near] with p h₁ h₂
  have bound := hl.dist_le_mul (f p.1 p.2.1) h₁ (f p.1 p.2.2) h₂
  rw [dist_eq_norm,dist_eq_norm] at bound
  rw [norm_quotient,norm_quotient,← mul_div_assoc]
  exact div_le_div_of_nonneg_right bound (Real.rpow_nonneg dist_nonneg _)

theorem postcomp_of_contDiffAt (h : FamilyAt β f b x) (hg : ContDiffAt ℝ 1 g (f b x)) :
    FamilyAt β (fun a y => g (f a y)) b x :=
  h.postcomp hg.exists_lipschitzOnWith

end Kahler.Little.FamilyAt
