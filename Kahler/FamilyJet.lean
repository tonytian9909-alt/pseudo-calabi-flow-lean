module

public import Kahler.HolderSpaces.LittleFamily
public import Kahler.HolderSpaces.JetNorm
import Mathlib.Tactic.NormNum

/-! # Continuous families of little Hölder jets

The local condition at each diagonal point controls the only possible
singularity of the increments. The value and the two derivative fields
can then be restricted to the same compact set and assembled into jets.
-/
@[expose] public section
namespace Kahler.Little

variable {A B : Type*} [TopologicalSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {β : ℝ}

section
variable {X : Type*} [MetricSpace X] {f : A → X → B}

theorem FamilyAt.restrict {K : Set X} {a : A} (x : K) (h : FamilyAt β f a x.val) :
    FamilyAt β (fun b => K.domRestrict (f b)) a x := by
  have v : Continuous (fun p : A × K => (p.1,p.2.val)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have d : Continuous (fun p : A × K × K => (p.1,p.2.1.val,p.2.2.val)) :=
    continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd.fst).prodMk
      (continuous_subtypeVal.comp continuous_snd.snd))
  exact ⟨h.value.comp_of_eq v.continuousAt rfl, h.inc.comp_of_eq d.continuousAt rfl⟩

theorem FamilyAt.continuous_value (h : ∀ a x, FamilyAt β f a x) :
    Continuous (fun p : A × X => f p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun p => (h p.1 p.2).value

theorem FamilyAt.continuous_quotient (h : ∀ a x, FamilyAt β f a x) :
    Continuous (fun p : A × X × X => quotient β (f p.1) p.2) := by
  have c := FamilyAt.continuous_value h
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨a,x,y⟩
  by_cases e : x = y
  · subst y
    exact (h a x).inc
  have hd : ContinuousAt (fun p : A × X × X => dist p.2.1 p.2.2) (a,x,y) :=
    (continuous_snd.fst.dist continuous_snd.snd).continuousAt
  have pos := dist_pos.mpr e
  exact ((hd.rpow_const (p := β) (.inl pos.ne')).inv₀ (Real.rpow_pos_of_pos pos β).ne').smul
    (((c.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (c.comp (continuous_fst.prodMk continuous_snd.snd))).continuousAt)

theorem exists_continuous_family [CompactSpace X] (h : ∀ a x, FamilyAt β f a x) :
    ∃ u : A → Space β X B, Continuous u ∧ ∀ a x, ev x (u a) = f a x := by
  have c := FamilyAt.continuous_value h
  have d := FamilyAt.continuous_quotient h
  let u : A → Space β X B := fun a => lift (f a)
    (c.comp (continuous_const.prodMk continuous_id))
    (d.comp (continuous_const.prodMk continuous_id))
  exact ⟨u, Little.continuous_iff.mpr ⟨c,d⟩, fun _ _ => rfl⟩

theorem exists_continuous_family_on {K : Set X} [CompactSpace ↥K]
    (h : ∀ a x, x ∈ K → FamilyAt β f a x) :
    ∃ u : A → Space β ↥K B, Continuous u ∧ ∀ a, ∀ x : K, ev x (u a) = f a x :=
  exists_continuous_family (f := fun a => K.domRestrict (f a))
    (fun a x => (h a x x.property).restrict x)

end

namespace Jet
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Set W} {f : A → W → B}

omit [TopologicalSpace A] in
private theorem compatible (hf : ∀ a x, x ∈ K → DifferentiableAt ℝ (f a) x)
    {u : A → Space β ↥K B} {v : A → Space β ↥K (W →L[ℝ] B)}
    (e : ∀ a, ∀ x : K, Little.ev x (u a) = f a x)
    (d : ∀ a, ∀ x : K, Little.ev x (v a) = fderiv ℝ (f a) x) (a : A) :
    HasInteriorDeriv K (forget (u a)) (forget (v a)) :=
  .of_hasFDerivAt (f' := f a) (fun x => (e a x).symm) fun x hx =>
    (hf a x (interior_subset hx)).hasFDerivAt.congr_fderiv
      (d a ⟨x,interior_subset hx⟩).symm

theorem exists_continuous_family [CompactSpace ↥K]
    (reg : ∀ a x, x ∈ K → ContDiffAt ℝ 2 (f a) x)
    (h₀ : ∀ a x, x ∈ K → FamilyAt β f a x)
    (h₁ : ∀ a x, x ∈ K → FamilyAt β (fun b => fderiv ℝ (f b)) a x)
    (h₂ : ∀ a x, x ∈ K → FamilyAt β (fun b => fderiv ℝ (fderiv ℝ (f b))) a x) :
    ∃ u : A → Jet β K B, Continuous u ∧ ∀ a, ∀ x : K, ev x (u a) = f a x := by
  obtain ⟨u,cu,eu⟩ := exists_continuous_family_on h₀
  obtain ⟨v,cv,ev₁⟩ := exists_continuous_family_on h₁
  obtain ⟨w,cw,ev₂⟩ := exists_continuous_family_on h₂
  have h (a : A) : (u a,v a,w a) ∈ jetGraph β K B :=
    ⟨compatible (fun b x hx => (reg b x hx).differentiableAt (by norm_num)) eu ev₁ a,
     compatible (f := fun b => fderiv ℝ (f b))
       (fun b x hx => ((reg b x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
         one_ne_zero) ev₁ ev₂ a⟩
  exact ⟨fun a => ⟨_,h a⟩, (cu.prodMk (cv.prodMk cw)).subtype_mk h, eu⟩

end Jet
end Kahler.Little
