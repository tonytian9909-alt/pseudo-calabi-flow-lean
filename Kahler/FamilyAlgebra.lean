module

public import Kahler.HolderSpaces.LittleFamily

/-! # Operations on local little Hölder families -/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set Filter
open scoped Topology NNReal

variable {A X Y E F G : Type*} [TopologicalSpace A] [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {β : ℝ} {b : A} {x : X}

namespace FamilyAt
variable {f g : A → X → E}

theorem congr (h : FamilyAt β f b x)
    (e : ∀ᶠ p : A × X in 𝓝 (b,x), g p.1 p.2 = f p.1 p.2) :
    FamilyAt β g b x := by
  refine ⟨h.value.congr (e.mono fun _ he => he.symm), h.inc.congr ?_⟩
  have l : ContinuousAt (fun p : A × X × X => (p.1,p.2.1)) (b,x,x) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  have r : ContinuousAt (fun p : A × X × X => (p.1,p.2.2)) (b,x,x) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  filter_upwards [l.eventually e, r.eventually e] with p h₁ h₂
  simp only [quotient, h₁, h₂]

theorem add (h : FamilyAt β f b x) (k : FamilyAt β g b x) :
    FamilyAt β (fun a y => f a y + g a y) b x := by
  refine ⟨h.value.add k.value,(h.inc.add k.inc).congr ?_⟩
  exact Eventually.of_forall fun z => by simp only [Pi.add_apply, quotient, add_sub_add_comm, smul_add]

theorem map (h : FamilyAt β f b x) (L : E →L[ℝ] F) :
    FamilyAt β (fun a y => L (f a y)) b x := by
  refine ⟨L.continuous.continuousAt.comp h.value,(L.continuous.continuousAt.comp h.inc).congr ?_⟩
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply, quotient, map_sub, map_smul]

theorem pair {g : A → X → F} (h : FamilyAt β f b x) (L : E →L[ℝ] F →L[ℝ] G)
    (k : FamilyAt β g b x) : FamilyAt β (fun a y => L (f a y) (g a y)) b x := by
  have l : ContinuousAt (fun p : A × X × X => (p.1,p.2.1)) (b,x,x) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  have r : ContinuousAt (fun p : A × X × X => (p.1,p.2.2)) (b,x,x) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  refine ⟨(L.continuous.continuousAt.comp h.value).clm_apply k.value, ?_⟩
  have u := (L.continuous.continuousAt.comp (h.value.comp (f := fun p : A × X × X => (p.1,p.2.1)) l)).clm_apply k.inc
  have v := (L.continuous.continuousAt.comp h.inc).clm_apply (k.value.comp (f := fun p : A × X × X => (p.1,p.2.2)) r)
  exact (u.add v).congr (Eventually.of_forall fun p => (quotient_pair β L (f p.1) (g p.1) p.2).symm)

theorem clm_comp {f : A → X → F →L[ℝ] G} {g : A → X → E →L[ℝ] F}
    (h : FamilyAt β f b x) (k : FamilyAt β g b x) :
    FamilyAt β (fun a y => (f a y).comp (g a y)) b x :=
  h.pair (ContinuousLinearMap.compL ℝ E F G) k

end FamilyAt
end Kahler.Little
