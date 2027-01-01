module

public import Kahler.HolderSpaces.JetNorm
public import Kahler.Parabolic.SpatialDifferenceQuotient

/-! # Directional bounds on the interior of a little Hölder jet

All directions use the same operator norm. Neither an equivalence of
coordinate norms nor a loss in the exponent is necessary.
-/
@[expose] public section
namespace Kahler.Little
open Set

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {K : Set W} [CompactSpace ↥K]
  {α C : ℝ} {f : W → ℝ}

omit [NormedSpace ℝ W] in
/-- The scalar observation may be evaluation on any unit direction. -/
theorem spatial_zero (u : Space α ↥K B) (hu : ‖u‖ ≤ C) (L : B →L[ℝ] ℝ)
    (contract : ∀ b, ‖L b‖ ≤ ‖b‖)
    (eq : ∀ x (hx : x ∈ interior K), f x = L (ev ⟨x,interior_subset hx⟩ u)) :
    Spatial.Zero α (interior K) f C := by
  constructor
  · intro x hx
    rw [← Real.norm_eq_abs,eq x hx]
    exact (contract _).trans ((norm_ev_le u _).trans hu)
  · intro x hx y hy
    rw [← Real.norm_eq_abs,eq x hx,eq y hy,← map_sub,mul_comm]
    have h := norm_sub_le u ⟨x,interior_subset hx⟩ ⟨y,interior_subset hy⟩
    rw [Subtype.dist_eq, dist_eq_norm] at h
    exact (contract _).trans (h.trans (mul_le_mul_of_nonneg_left hu
      (Real.rpow_nonneg (norm_nonneg _) _)))

namespace Jet

private theorem contract_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] B) {v : E} (hv : ‖v‖ ≤ 1) : ‖L v‖ ≤ ‖L‖ :=
  (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

/-- The order of the two test directions agrees with the iterated
line derivative. Symmetry of the Hessian is unnecessary. -/
theorem directional (u : Jet α K ℝ) (e : ∀ y : K, f y = ev y u) :
    Spatial.Bound α (interior K) ‖u‖ 2 f := by
  refine ⟨spatial_zero (value u) (norm_fst_le u.val) (.id ℝ ℝ)
    (fun _ => le_rfl) (fun _ hx => e ⟨_,interior_subset hx⟩), ?_⟩
  intro v hv
  let V : (W →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  refine ⟨V ∘ fderiv ℝ f, ?_, spatial_zero (first u)
    ((norm_fst_le u.val.2).trans (norm_snd_le u.val)) V (fun p => contract_apply p hv)
    (fun x hx => congrArg V (u.hasFDerivAt e hx).fderiv), ?_⟩
  · intro x hx
    exact (u.hasFDerivAt e hx).differentiableAt.hasFDerivAt.hasLineDerivAt v
  intro w hw
  let L := V.comp (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) w)
  refine ⟨L ∘ fderiv ℝ (fderiv ℝ f), ?_, spatial_zero (second u)
    ((norm_snd_le u.val.2).trans (norm_snd_le u.val)) L
    (fun p => (contract_apply (p w) hv).trans (contract_apply p hw))
    (fun x hx => congrArg L (u.hasFDerivAt_fderiv e hx).fderiv)⟩
  intro x hx
  exact (V.hasFDerivAt.comp x (u.hasFDerivAt_fderiv e hx).differentiableAt.hasFDerivAt).hasLineDerivAt w

end Jet
end Kahler.Little
