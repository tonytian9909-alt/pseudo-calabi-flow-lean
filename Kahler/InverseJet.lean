module

public import Kahler.ComplexHessianMap
import Kahler.HolderSpaces.JetFamilyComp

/-! # The complex Hessian after a smooth real change of variables

The inverse coordinate map need not be holomorphic. Both its first and
second real derivatives contribute to the transformed complex Hessian.
-/
@[expose] public section
noncomputable section
namespace Kahler
open ContinuousLinearMap ComplexHessian ComplexCoordinates
open PotentialChart (complexify)
open scoped ContDiff Matrix.Norms.Operator

abbrev DerivativePair (E B : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :=
  (E →L[ℝ] B) × (E →L[ℝ] E →L[ℝ] B)

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => I → ℂ
local notation "Data" => DerivativePair E ℝ × DerivativePair E E

/-- For input ((A,B),(J,L)), apply the complex Hessian projection to
the real bilinear form (u,v) ↦ A(L(u,v)) + B(Ju,Jv). -/
def inverseHessian (p : Data) : Matrix I I ℂ :=
  fromRealSecond (((compL ℝ E E ℝ p.1.1).comp p.2.2) +
    ((compL ℝ E E ℝ).flip p.2.1).comp (p.1.2.comp p.2.1))

theorem smooth_inverseHessian : ContDiff ℝ ∞ (inverseHessian (I := I)) := by
  have A : ContDiff ℝ ∞ (fun p : Data => p.1.1) := contDiff_fst.fst
  have B : ContDiff ℝ ∞ (fun p : Data => p.1.2) := contDiff_fst.snd
  have J : ContDiff ℝ ∞ (fun p : Data => p.2.1) := contDiff_snd.fst
  have L : ContDiff ℝ ∞ (fun p : Data => p.2.2) := contDiff_snd.snd
  have left := ((compL ℝ E E ℝ).contDiff.comp A).clm_comp L
  have right := ((compL ℝ E E ℝ).flip.contDiff.comp J).clm_comp (B.clm_comp J)
  exact fromRealSecond.contDiff.comp (left.add right)

variable {v : (I → ℂ) → ℝ} {ψ : (I → ℂ) → I → ℂ} {w z : I → ℂ}

theorem gram_eq_inverseHessian (hv : ContDiffAt ℝ 2 v (ψ w)) (hψ : ContDiffAt ℝ 2 ψ w) :
    gram X Y (complexify (v ∘ ψ)) w = inverseHessian
      ((fderiv ℝ v (ψ w), fderiv ℝ (fderiv ℝ v) (ψ w)),
        (fderiv ℝ ψ w, fderiv ℝ (fderiv ℝ ψ) w)) :=
  (gram_eq_fromRealSecond (hv.comp w hψ)).trans
    (congrArg fromRealSecond (Little.second_comp hv hψ))

theorem gram_eq_inverseHessian_of_eq (eq : ψ w = z)
    (hv : ContDiffAt ℝ 2 v z) (hψ : ContDiffAt ℝ 2 ψ w) :
    gram X Y (complexify (v ∘ ψ)) w = inverseHessian
      ((fderiv ℝ v z, fderiv ℝ (fderiv ℝ v) z),
        (fderiv ℝ ψ w, fderiv ℝ (fderiv ℝ ψ) w)) := by
  subst z
  exact gram_eq_inverseHessian hv hψ

end Kahler
