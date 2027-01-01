module

public import Kahler.HolderSpaces.LittleSuperposition
public import Kahler.HolderSpaces.LittlePullback

/-! # Germs of smooth parameter families on a fixed compact set

A family of scalars may have no regularity outside a parameter
neighborhood. The realization in the little Hölder space must agree
on the entire compact set on one such neighborhood.
-/
@[expose] public section
namespace Kahler.Little
open Filter Set
open scoped ContDiff Topology NNReal

variable {P Q X Y E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ} {p : P}

def SmoothFamilyAt (β : ℝ) (f : P → X → E) (p : P) : Prop :=
  ∃ u : P → Space β X E, ContDiffAt ℝ ∞ u p ∧ ∀ᶠ q in 𝓝 p, ∀ x, ev x (u q) = f q x

namespace SmoothFamilyAt
variable {f g : P → X → E}

theorem congr (hf : SmoothFamilyAt β f p) (eq : ∀ᶠ q in 𝓝 p, ∀ x, f q x = g q x) :
    SmoothFamilyAt β g p := by
  obtain ⟨u,hu,e⟩ := hf
  exact ⟨u,hu,(e.and eq).mono fun _ h x => (h.1 x).trans (h.2 x)⟩

theorem reparam {φ : Q → P} {z : Q} (hf : SmoothFamilyAt β f (φ z))
    (h : ContDiffAt ℝ ∞ φ z) : SmoothFamilyAt β (fun q => f (φ q)) z := by
  obtain ⟨u,hu,e⟩ := hf
  exact ⟨u ∘ φ, hu.comp z h, h.continuousAt.eventually e⟩

theorem pullback (hf : SmoothFamilyAt β f p) (hb : 0 < β) {K : ℝ≥0}
    {σ : Y → X} (hs : LipschitzWith K σ) :
    SmoothFamilyAt β (fun q y => f q (σ y)) p := by
  let T : Space β X E →ₗ[ℝ] Space β Y E := {
    toFun := pull hb hs
    map_add' := fun u v => sep _ _ fun y => by simp only [ev_pull, map_add]
    map_smul' := fun k u => sep _ _ fun y => by simp only [ev_pull, map_smul, RingHom.id_apply] }
  let L := T.mkContinuous _ (norm_pull_le hb hs)
  obtain ⟨u,hu,e⟩ := hf
  exact ⟨L ∘ u, L.contDiff.contDiffAt.comp p hu, e.mono fun _ h y => h (σ y)⟩


theorem add (hf : SmoothFamilyAt β f p) (hg : SmoothFamilyAt β g p) :
    SmoothFamilyAt β (fun q x => f q x + g q x) p := by
  obtain ⟨u,hu,e⟩ := hf
  obtain ⟨v,hv,d⟩ := hg
  refine ⟨fun q => u q + v q,hu.add hv,?_⟩
  filter_upwards [e,d] with q eq dq
  intro x
  rw [map_add,eq,dq]

theorem postcomp [CompleteSpace F] (hf : SmoothFamilyAt β f p)
    {φ : E → F} {U : Set E} (op : IsOpen U) (reg : ContDiffOn ℝ ∞ φ U)
    (mem : ∀ x, f p x ∈ U) :
    SmoothFamilyAt β (fun q x => φ (f q x)) p := by
  obtain ⟨u,hu,e⟩ := hf
  have hp : ∀ x, ev x (u p) ∈ U := fun x => by rw [e.self_of_nhds]; exact mem x
  refine ⟨subst φ ∘ u,(smoothAt_subst op reg _ hp).comp p hu,?_⟩
  filter_upwards [e, hu.continuousAt.eventually ((isOpen_substDomain op).eventually_mem hp)]
    with q eq hq
  exact fun x => (subst_apply op reg hq x).trans (congrArg φ (eq x))

theorem map [CompleteSpace F] (hf : SmoothFamilyAt β f p)
    {φ : E → F} (reg : ContDiff ℝ ∞ φ) : SmoothFamilyAt β (fun q x => φ (f q x)) p :=
  hf.postcomp isOpen_univ reg.contDiffOn fun _ => mem_univ _

theorem prod [CompleteSpace E] [CompleteSpace F] {g : P → X → F}
    (hf : SmoothFamilyAt β f p) (hg : SmoothFamilyAt β g p) :
    SmoothFamilyAt β (fun q x => (f q x,g q x)) p := by
  have l := hf.map (ContinuousLinearMap.inl ℝ E F).contDiff
  have r := hg.map (ContinuousLinearMap.inr ℝ E F).contDiff
  refine (l.add r).congr (Eventually.of_forall fun _ _ => ?_)
  exact Prod.ext (add_zero _) (zero_add _)

end SmoothFamilyAt
end Kahler.Little

