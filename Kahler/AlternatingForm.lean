module

public import Kahler.FormPower
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Passing from alternating forms to the graded exterior algebra -/
@[expose] public section
noncomputable section
namespace Kahler
open Module

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] {n : ℕ}

def formEquiv : (V [⋀^Fin n]→ₗ[R] R) ≃ₗ[R] (⋀[R]^n (Dual R V)) :=
  exteriorPower.alternatingMapLinearEquiv.trans
    (LinearEquiv.ofBijective (exteriorPower.pairingDual R V n)
      (exteriorPower.bijective_pairingDual _ _ _)).symm

theorem evaluateForm_equiv (ω : V [⋀^Fin n]→ₗ[R] R) (v : Fin n → V) :
    evaluateForm (formEquiv ω) v = ω v := by
  let e := LinearEquiv.ofBijective (exteriorPower.pairingDual R V n)
    (exteriorPower.bijective_pairingDual _ _ _)
  change e (e.symm (exteriorPower.alternatingMapLinearEquiv ω)) (exteriorPower.ιMulti R n v) = _
  rw [e.apply_symm_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

theorem evaluateForm_ext {ω η : ⋀[R]^n (Dual R V)} (h : ∀ v, evaluateForm ω v = evaluateForm η v) :
    ω = η := by
  obtain ⟨w,rfl⟩ := formEquiv.surjective ω
  obtain ⟨z,rfl⟩ := formEquiv.surjective η
  simp only [evaluateForm_equiv] at h
  exact congrArg formEquiv (AlternatingMap.ext h)

end Kahler
