module

public import Kahler.HolderSpaces.LittleJet
public import Kahler.HolderSpaces.LittleGap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum

/-! # Restriction of C³ maps to little Hölder jets

The compact set may be nonconvex. Local Lipschitz estimates come from the
open neighborhood on which the two derivatives are continuously differentiable.
-/
@[expose] public section
noncomputable section
namespace Kahler.Little.Jet

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {β : ℝ} {K U : Set W} {f : W → B}

theorem lipschitzOn_of_contDiff (hk : IsCompact K) (ho : IsOpen U) (sub : K ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) : ∃ L, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  obtain ⟨L,s,hs,h⟩ := (hf.contDiffAt (ho.mem_nhds (sub hx))).exists_lipschitzOnWith
  exact ⟨L,s,mem_nhdsWithin_of_mem_nhds hs,h⟩

def field (hb : 0 < β) (lt : β < 1) (hk : IsCompact K) (ho : IsOpen U)
    (sub : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) : Space β ↥K B :=
  ofLipschitz hb lt (lipschitzOn_of_contDiff hk ho sub hf).choose_spec.to_restrict

theorem deriv_field (hb : 0 < β) (lt : β < 1) (hk : IsCompact K) (ho : IsOpen U)
    (sub : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) (hd : ContDiffOn ℝ 1 (fderiv ℝ f) U) :
    HasInteriorDeriv K (forget (field hb lt hk ho sub hf)) (forget (field hb lt hk ho sub hd)) :=
  .of_hasFDerivAt (f' := f) (fun _ => rfl) fun _ hx =>
    ((hf.contDiffAt (ho.mem_nhds (sub (interior_subset hx)))).differentiableAt
      one_ne_zero).hasFDerivAt

/-- Restrict the value and both classical derivatives to the entire compact set. -/
def ofContDiff (hb : 0 < β) (lt : β < 1) (hk : IsCompact K) (ho : IsOpen U)
    (sub : K ⊆ U) (hf : ContDiffOn ℝ 3 f U) : Jet β K B :=
  let h₀ : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  let d : ContDiffOn ℝ 2 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by norm_num)
  let h₁ : ContDiffOn ℝ 1 (fderiv ℝ f) U := d.of_le (by norm_num)
  let h₂ : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) U := d.fderiv_of_isOpen ho (by norm_num)
  ⟨(field hb lt hk ho sub h₀, field hb lt hk ho sub h₁, field hb lt hk ho sub h₂),
    deriv_field hb lt hk ho sub h₀ h₁, deriv_field hb lt hk ho sub h₁ h₂⟩

variable (hb : 0 < β) (lt : β < 1) (hk : IsCompact K) (ho : IsOpen U)
  (sub : K ⊆ U) (hf : ContDiffOn ℝ 3 f U) (x : K)

@[simp] theorem ev_ofContDiff : ev x (ofContDiff hb lt hk ho sub hf) = f x := rfl

@[simp] theorem first_ofContDiff :
    Little.ev x (first (ofContDiff hb lt hk ho sub hf)) = fderiv ℝ f x := rfl

@[simp] theorem second_ofContDiff :
    Little.ev x (second (ofContDiff hb lt hk ho sub hf)) = fderiv ℝ (fderiv ℝ f) x := rfl

end Kahler.Little.Jet
