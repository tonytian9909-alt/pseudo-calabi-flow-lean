module

public import Kahler.SmoothJet
public import Kahler.LocalIncrements
public import Kahler.HolderSpaces.JetNorm
import Kahler.HolderSpaces.LittleCompact
import Kahler.CompactProduct

/-! # Compact lower order fields of a second order jet

On a compact patch with dense interior a C² extension identifies the
two derivative fields even on the boundary. For a continuous linear
family the value and first derivative are compact in the original
Hölder exponent, and the Hessian is compact in the uniform norm.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Set

variable {W B E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K U : Set W} {β δ : ℝ}

theorem HasInteriorDeriv.eq_fderiv {p : C(↥K,B)} {d : C(↥K,W →L[ℝ] B)}
    (h : HasInteriorDeriv K p d) (dense : K ⊆ closure (interior K))
    (op : IsOpen U) (sub : K ⊆ U) {f : W → B} (hf : ContDiffOn ℝ 1 f U)
    (val : ∀ y : K, f y = p y) (x : K) : fderiv ℝ f x = d x := by
  let g : C(↥K,W →L[ℝ] B) := ⟨_, continuousOn_iff_continuous_domRestrict.mp
    ((hf.continuousOn_fderiv_of_isOpen op le_rfl).mono sub)⟩
  have hg : HasInteriorDeriv K p g := .of_hasFDerivAt val fun _ hx =>
    ((hf.contDiffAt (op.mem_nhds (sub (interior_subset hx)))).differentiableAt
      one_ne_zero).hasFDerivAt
  exact DFunLike.congr_fun (hg.unique h dense) x

namespace Little.Jet

theorem hessian_eq (u : Jet β K B) (dense : K ⊆ closure (interior K))
    (op : IsOpen U) (sub : K ⊆ U) {f : W → B} (hf : ContDiffOn ℝ 2 f U)
    (val : ∀ y : K, f y = ev y u) (x : K) :
    fderiv ℝ (fderiv ℝ f) x = Little.ev x (second u) :=
  u.deriv_first.eq_fderiv dense op sub (hf.fderiv_of_isOpen op (by norm_num))
    (u.deriv_value.eq_fderiv dense op sub (hf.of_le (by norm_num)) val) x

-- Use the norm topology for a field of iterated continuous linear maps.
abbrev UniformField (X B : Type*) [MetricSpace X] [NormedAddCommGroup B] := C(X,B)

abbrev LowerFields (β : ℝ) (K : Set W) (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :=
  Space β ↥K B × Space β ↥K (W →L[ℝ] B) × UniformField ↥K (W →L[ℝ] W →L[ℝ] B)

def lower : Jet β K B →L[ℝ] LowerFields β K B :=
  value.prod (first.prod (forget.comp second))

variable [CompactSpace ↥K]

/-- Expose the inherited structure before forming a dependent product
of fields over a finite cover. -/
@[instance_reducible]
def lowerNorm (β : ℝ) (K : Set W) [CompactSpace ↥K] (B : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (LowerFields β K B) :=
  inferInstance

theorem norm_le_of_localHessian (hb : 0 < β) (hd : 0 < δ) (u : Jet β K B)
    {A : ℝ} (lo : ‖lower u‖ ≤ A) (hi : ‖localIncrements δ (second u)‖ ≤ A) :
    ‖u‖ ≤ max 1 (2 / δ ^ β) * A := by
  have le : A ≤ max 1 (2 / δ ^ β) * A :=
    le_mul_of_one_le_left ((norm_nonneg _).trans lo) (le_max_left _ _)
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at lo
  rw [norm_def]
  exact max_le (lo.1.trans le) (max_le (lo.2.1.trans le)
    (norm_le_of_localIncrements hb hd _ lo.2.2 hi))

theorem compact_lower [FiniteDimensional ℝ W] [FiniteDimensional ℝ B] [CompleteSpace E]
    (hb : 0 < β) (lt : β < 1) (dense : K ⊆ closure (interior K))
    (op : IsOpen U) (sub : K ⊆ U) (T : E →L[ℝ] Jet β K B)
    {f : E → W → B} (reg : ∀ v, ContDiffOn ℝ 2 (f v) U)
    (val : ∀ v, ∀ x : K, f v x = ev x (T v)) :
    IsCompactOperator (lower.comp T) := by
  let := FiniteDimensional.proper ℝ B
  let := FiniteDimensional.proper ℝ (W →L[ℝ] B)
  let := FiniteDimensional.proper ℝ (W →L[ℝ] W →L[ℝ] B)
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have v0 : IsCompactOperator (value.comp T) := by
    apply compact_of_lipschitz hb lt
    intro v
    obtain ⟨L,h⟩ := lipschitzOn_of_contDiff hk op sub ((reg v).of_le (by norm_num))
    exact ⟨L, (show K.domRestrict (f v) = ⇑(forget ((value.comp T) v)) from
      funext (val v)) ▸ h.to_restrict⟩
  have v1 : IsCompactOperator (first.comp T) := by
    apply compact_of_lipschitz hb lt
    intro v
    obtain ⟨L,h⟩ := lipschitzOn_of_contDiff hk op sub
      ((reg v).fderiv_of_isOpen op (by norm_num))
    have eq : K.domRestrict (fderiv ℝ (f v)) = ⇑(forget ((first.comp T) v)) :=
      funext ((T v).deriv_value.eq_fderiv dense op sub ((reg v).of_le (by norm_num)) (val v))
    exact ⟨L, eq ▸ h.to_restrict⟩
  exact compactOperator_pair v0
    (compactOperator_pair v1 ((compact_forget hb).comp_clm (second.comp T)))

end Little.Jet
end Kahler
