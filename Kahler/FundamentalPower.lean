module

public import Kahler.AlternatingForm
public import Kahler.FundamentalFactor
public import Kahler.RealGram
import Mathlib.Tactic.FinCases

/-! # Top power of the fundamental form in the complex orientation

Order each real axis immediately before its imaginary axis. The answer
is independent of the enumeration of the complex coordinates. This also
covers semipositive matrices of deficient rank and the empty frame.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open MatrixCalculus Module
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] {n : ℕ}
local notation "W" => (ι → ℂ)

/-- An enumeration of the complex axes determines an interleaved real basis. -/
def complexOrientationBasis (e : ι ≃ Fin n) : Basis (Fin (n*2)) ℝ W :=
  realCoordinateBasis.reindex ((e.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv)

theorem complexOrientationBasis_coord (e : ι ≃ Fin n) (i : Fin n) (j : Fin 2) (v : W) :
    (complexOrientationBasis e).coord (finProdFinEquiv (i,j)) v =
      ![(v (e.symm i)).re,(v (e.symm i)).im] j := by
  change (complexOrientationBasis e).repr v _ = _
  rw [complexOrientationBasis, Basis.repr_reindex, Finsupp.equivMapDomain_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm]
  rw [realCoordinateBasis, Basis.repr_reindex, Finsupp.equivMapDomain_apply, Pi.basis_repr]
  rfl

def fundamentalExterior (A : Matrix ι ι ℂ) : ⋀[ℝ]^2 (Dual ℝ W) :=
  formEquiv (fundamental A).toAlternatingMap

theorem fundamentalExterior_apply (A : Matrix ι ι ℂ) (v : Fin 2 → W) :
    evaluateForm (fundamentalExterior A) v = fundamental A v :=
  evaluateForm_equiv _ _

theorem fundamentalExterior_eq {A : Matrix ι ι ℂ} (e : ι ≃ Fin n) (L : W →ₗ[ℝ] W)
    (h : ∀ v w, fundamental A ![v,w] =
      2 * ∑ i, ((L v i).re * (L w i).im - (L w i).re * (L v i).im)) :
    fundamentalExterior A = (2:ℝ) • pairedForm (fun i j =>
      ((complexOrientationBasis e).coord (finProdFinEquiv (i,j))).comp L) := by
  apply evaluateForm_ext
  intro z
  have hz : z = ![z 0,z 1] := by funext j; fin_cases j <;> rfl
  rw [hz, fundamentalExterior_apply, h, evaluate_paired]
  refine congrArg ((2:ℝ) * ·) (Fintype.sum_equiv e _ _ ?_)
  intro i
  simp only [LinearMap.comp_apply, complexOrientationBasis_coord, Equiv.symm_apply_apply]
  rfl

variable [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem fundamental_wedge_power (h : A.PosSemidef) (e : ι ≃ Fin n) :
    evaluateForm (wedgePower n (fundamentalExterior A)) (complexOrientationBasis e) =
      2^n * (n.factorial : ℝ) * A.det.re := by
  obtain ⟨L,det,form⟩ := fundamental_factor h
  rw [fundamentalExterior_eq e L form, evaluate_paired_power, det]

end Kahler.ComplexCoordinates
