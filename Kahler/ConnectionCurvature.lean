module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Curvature in a coordinate frame

Our sign is R(U,V)W = ∇ᵤ∇ᵥW − ∇ᵥ∇ᵤW − ∇_{[U,V]} W.
The trace is in U, with the remaining slots V,W in this order.
No metric is used in the contraction.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Γ : E → E →L[ℝ] E →L[ℝ] E) (x v w : E)

def curvatureEnd : E →ₗ[ℝ] E where
  toFun u := fderiv ℝ Γ x u v w + Γ x u (Γ x v w) -
    (fderiv ℝ Γ x v u w + Γ x v (Γ x u w))
  map_add' u u' := by simp; abel
  map_smul' c u := by
    simp [smul_add, smul_sub]

def ricciContraction := LinearMap.trace ℝ E (curvatureEnd Γ x v w)

variable {Γ x} {Γ' : E → E →L[ℝ] E →L[ℝ] E}

theorem curvatureEnd_congr (h : Γ =ᶠ[𝓝 x] Γ') :
    curvatureEnd Γ x v w = curvatureEnd Γ' x v w := by
  ext u
  simp only [curvatureEnd, LinearMap.coe_mk, AddHom.coe_mk, h.fderiv_eq, h.eq_of_nhds]

theorem ricciContraction_congr (h : Γ =ᶠ[𝓝 x] Γ') :
    ricciContraction Γ x v w = ricciContraction Γ' x v w :=
  congrArg (LinearMap.trace ℝ E) (curvatureEnd_congr v w h)

theorem derivative_connection_apply (h : DifferentiableAt ℝ Γ x) (u : E) :
    fderiv ℝ (fun y => Γ y v w) x u = fderiv ℝ Γ x u v w := by
  rw [fderiv_clm_apply (h.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
    fderiv_clm_apply h (differentiableAt_const v)]
  simp

theorem curvatureEnd_apply (h : DifferentiableAt ℝ Γ x) (u : E) :
    curvatureEnd Γ x v w u =
      fderiv ℝ (fun y => Γ y v w) x u + Γ x u (Γ x v w) -
        (fderiv ℝ (fun y => Γ y u w) x v + Γ x v (Γ x u w)) := by
  rw [derivative_connection_apply v w h, derivative_connection_apply u w h]
  rfl

end Kahler
