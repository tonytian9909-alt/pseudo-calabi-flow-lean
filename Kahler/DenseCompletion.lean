module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Completion of a dense subspace in its induced norm -/
@[expose] public section
noncomputable section
namespace Kahler
open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (D : Submodule ℝ E) (h : Dense (D : Set E))

/-- Extend the identity on the common dense subspace of the two Banach spaces. -/
def denseCompletion (h : Dense (D : Set E)) : Completion ↥D ≃ₗᵢ[ℝ] E :=
  (LinearEquiv.refl ℝ ↥D).extendOfIsometry
    (Completion.toComplₗᵢ : ↥D →ₗᵢ[ℝ] Completion ↥D).toLinearMap D.subtype
    Completion.denseRange_coe h.denseRange_subtypeVal fun x => (Completion.norm_coe x).symm

@[simp] theorem denseCompletion_coe (x : D) : denseCompletion D h x = (x : E) :=
  (LinearEquiv.refl ℝ ↥D).extendOfIsometry_eq
    (Completion.toComplₗᵢ : ↥D →ₗᵢ[ℝ] Completion ↥D).toLinearMap D.subtype
    Completion.denseRange_coe h.denseRange_subtypeVal (fun y => (Completion.norm_coe y).symm) x

@[simp] theorem denseCompletion_symm_coe (x : D) :
    (denseCompletion D h).symm (x : E) = (x : Completion ↥D) :=
  (denseCompletion D h).symm_apply_eq.mpr (denseCompletion_coe D h x).symm

end Kahler
