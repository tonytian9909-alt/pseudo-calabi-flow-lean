module

public import Kahler.HolderSpaces.LittleHolder
public import Kahler.ClosedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Second order little Hölder fields on a compact coordinate patch

All three fields have little Hölder increments. The two derivative identities
are imposed on the interior and are closed for uniform convergence. Density
of the interior makes the value field determine the entire jet.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little
open Set

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (β : ℝ) (K : Set W) (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]

abbrev JetFields := Space β ↥K B × Space β ↥K (W →L[ℝ] B) ×
  Space β ↥K (W →L[ℝ] W →L[ℝ] B)

def jetGraph : Submodule ℝ (JetFields β K B) where
  carrier := {u | HasInteriorDeriv K (forget u.1) (forget u.2.1) ∧
    HasInteriorDeriv K (forget u.2.1) (forget u.2.2)}
  zero_mem' := by
    simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, map_zero]
    exact ⟨.zero, .zero⟩
  add_mem' := by
    intro u v hu hv
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add]
    exact ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' := by
    intro c u hu
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul]
    exact ⟨hu.1.smul c, hu.2.smul c⟩

abbrev Jet := ↥(jetGraph β K B)

namespace Jet

theorem closed [CompactSpace ↥K] : IsClosed (jetGraph β K B : Set (JetFields β K B)) := by
  have a : Continuous (fun u : JetFields β K B => forget u.1) :=
    forget.continuous.comp continuous_fst
  have b : Continuous (fun u : JetFields β K B => forget u.2.1) :=
    forget.continuous.comp continuous_snd.fst
  have c : Continuous (fun u : JetFields β K B => forget u.2.2) :=
    forget.continuous.comp continuous_snd.snd
  exact ((isClosed_hasInteriorDeriv K).preimage (a.prodMk b)).inter
    ((isClosed_hasInteriorDeriv K).preimage (b.prodMk c))

instance [CompactSpace ↥K] [CompleteSpace B] : CompleteSpace (Jet β K B) :=
  (closed β K B).completeSpace_coe

variable {β K B}

def value : Jet β K B →L[ℝ] Space β ↥K B :=
  (ContinuousLinearMap.fst ℝ _ _).comp (jetGraph β K B).subtypeL

def first : Jet β K B →L[ℝ] Space β ↥K (W →L[ℝ] B) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (jetGraph β K B).subtypeL)

def second : Jet β K B →L[ℝ] Space β ↥K (W →L[ℝ] W →L[ℝ] B) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (jetGraph β K B).subtypeL)

def ev (x : K) : Jet β K B →L[ℝ] B := (Little.ev x).comp value

theorem norm_def [CompactSpace ↥K] (u : Jet β K B) :
    ‖u‖ = max ‖value u‖ (max ‖first u‖ ‖second u‖) := rfl

theorem norm_ev_le [CompactSpace ↥K] (u : Jet β K B) (x : K) : ‖ev x u‖ ≤ ‖u‖ :=
  (Little.norm_ev_le (value u) x).trans (norm_fst_le u.val)

theorem norm_sub_le [CompactSpace ↥K] (u : Jet β K B) (x y : K) :
    ‖ev x u - ev y u‖ ≤ dist x y ^ β * ‖u‖ :=
  (Little.norm_sub_le (value u) x y).trans (mul_le_mul_of_nonneg_left (norm_fst_le u.val)
    (Real.rpow_nonneg dist_nonneg _))

theorem deriv_value (u : Jet β K B) :
    HasInteriorDeriv K (forget (value u)) (forget (first u)) := u.property.1

theorem deriv_first (u : Jet β K B) :
    HasInteriorDeriv K (forget (first u)) (forget (second u)) := u.property.2

omit [NormedSpace ℝ W] in
private theorem forget_injective : Function.Injective (forget : Space β ↥K B → C(↥K,B)) :=
  fun _ _ h => Little.sep _ _ fun x => DFunLike.congr_fun h x

theorem ext {u v : Jet β K B} (e : value u = value v) (e₁ : first u = first v)
    (e₂ : second u = second v) : u = v := by
  apply Subtype.ext
  apply Prod.ext
  · exact e
  · apply Prod.ext
    · exact e₁
    · exact e₂

theorem sep (dense : K ⊆ closure (interior K)) (u v : Jet β K B)
    (h : ∀ x, ev x u = ev x v) : u = v := by
  have e := Little.sep (value u) (value v) h
  have d := u.deriv_value
  rw [e] at d
  have e₁ := d.unique v.deriv_value dense
  have d₁ := u.deriv_first
  rw [e₁] at d₁
  have e₂ := d₁.unique v.deriv_first dense
  exact ext e (forget_injective e₁) (forget_injective e₂)

variable (u : Jet β K B) {f : W → B}

theorem hasFDerivAt (e : ∀ y : K, f y = ev y u) {x : W} (hx : x ∈ interior K) :
    HasFDerivAt f (Little.ev ⟨x,interior_subset hx⟩ (first u)) x :=
  u.deriv_value.hasFDerivAt e hx

theorem hasFDerivAt_fderiv (e : ∀ y : K, f y = ev y u) {x : W} (hx : x ∈ interior K) :
    HasFDerivAt (fderiv ℝ f) (Little.ev ⟨x,interior_subset hx⟩ (second u)) x := by
  apply (u.deriv_first x hx).congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  exact (u.hasFDerivAt e hy).fderiv.trans (Subtype.val_injective.extend_apply
    (forget (first u)) 0 ⟨y,interior_subset hy⟩).symm

theorem contDiffOn (e : ∀ y : K, f y = ev y u) : ContDiffOn ℝ 2 f (interior K) := by
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_interior).mpr
    ⟨fun _ hx => (u.hasFDerivAt e hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_interior).mpr
    ⟨fun _ hx => (u.hasFDerivAt_fderiv e hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero, continuousOn_iff_continuous_domRestrict]
  have c : Continuous (fun x : interior K => (⟨x.val,interior_subset x.property⟩ : K)) :=
    continuous_subtypeVal.subtype_mk _
  exact ((forget (second u)).continuous.comp c).congr
    (fun x => (u.hasFDerivAt_fderiv e x.property).fderiv.symm)

def const (b : B) : Jet β K B :=
  let v : Space β ↥K B := lift (fun _ => b) continuous_const (by
    rw [show quotient β (fun _ : K => b) = fun _ => 0 by
      funext z
      simp [quotient]]
    exact continuous_const)
  ⟨(v,0,0), by
    change HasInteriorDeriv K (forget v) (forget 0) ∧ HasInteriorDeriv K (forget 0) (forget 0)
    rw [map_zero, map_zero]
    exact ⟨.of_hasFDerivAt (f' := fun _ => b) (fun _ => rfl)
      (fun x _ => hasFDerivAt_const b x), .zero⟩⟩

@[simp] theorem ev_const (b : B) (x : K) : ev x (const (β := β) b) = b := rfl

instance [Nonempty ↥K] [Nontrivial B] : Nontrivial (Jet β K B) := by
  obtain ⟨b,c,h⟩ := exists_pair_ne B
  exact ⟨const b, const c, fun e => h (congrArg (ev (Classical.arbitrary ↥K)) e)⟩

end Jet
end Kahler.Little
