module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Data.Fin.Tuple.Reflection

/-! # Exterior differentiation of a two-form on fixed vectors

Expand the alternating sum at degree two in the normalization used by
mathlib. The directions and the target space may be arbitrary.
-/
@[expose] public section
namespace Kahler

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ω : E → E [⋀^Fin 2]→L[𝕜] F} {x : E}

theorem extDeriv_two_apply (d : DifferentiableAt 𝕜 ω x) (u v w : E) :
    extDeriv ω x ![u,v,w] =
      fderiv 𝕜 (fun y => ω y ![v,w]) x u - fderiv 𝕜 (fun y => ω y ![u,w]) x v +
      fderiv 𝕜 (fun y => ω y ![u,v]) x w := by
  have h₀ : (0 : Fin 3).removeNth ![u,v,w] = ![v,w] := (FinVec.etaExpand_eq _).symm
  have h₁ : (1 : Fin 3).removeNth ![u,v,w] = ![u,w] := (FinVec.etaExpand_eq _).symm
  have h₂ : (2 : Fin 3).removeNth ![u,v,w] = ![u,v] := (FinVec.etaExpand_eq _).symm
  rw [extDeriv_apply d, Fin.sum_univ_three]
  simp [h₀,h₁,h₂,sub_eq_add_neg]

theorem extDeriv_two_eq_zero_iff (d : DifferentiableAt 𝕜 ω x) :
    extDeriv ω x = 0 ↔ ∀ u v w : E,
      fderiv 𝕜 (fun y => ω y ![v,w]) x u - fderiv 𝕜 (fun y => ω y ![u,w]) x v +
      fderiv 𝕜 (fun y => ω y ![u,v]) x w = 0 := by
  simp_rw [← extDeriv_two_apply d]
  constructor
  · intro h u v w
    rw [h]
    rfl
  · intro h
    ext t
    have e : t = ![t 0,t 1,t 2] := (FinVec.etaExpand_eq t).symm
    rw [e]
    exact h _ _ _

end Kahler
