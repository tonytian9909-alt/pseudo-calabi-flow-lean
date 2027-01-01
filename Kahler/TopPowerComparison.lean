module

public import Kahler.FundamentalPower
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Comparing top powers as elements of the real exterior algebra

The scalar is intrinsic. Evaluation in one ordered frame suffices because
the two alternating forms have top degree. Semidefinite matrices are allowed,
including singular ones. No determinant is divided out.
-/
@[expose] public section
noncomputable section
namespace Kahler
open Module
open scoped ComplexOrder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ}

/-- The value on a full frame determines the exterior form. -/
theorem topForm_eq_iff_evaluate (b : Basis (Fin m) ℝ V) (ω η : ⋀[ℝ]^m (Dual ℝ V)) :
    ω = η ↔ evaluateForm ω b = evaluateForm η b := by
  refine ⟨fun h => by rw [h], ?_⟩
  obtain ⟨u, rfl⟩ := formEquiv.surjective ω
  obtain ⟨v, rfl⟩ := formEquiv.surjective η
  rw [evaluateForm_equiv, evaluateForm_equiv]
  intro eq
  apply congrArg formEquiv
  exact (AlternatingMap.eq_smul_basis_det b u).trans
    (by rw [eq, ← AlternatingMap.eq_smul_basis_det b v])

/-- A two-form represented in the full exterior algebra. -/
def exteriorTwo (ω : V [⋀^Fin 2]→L[ℝ] ℝ) : ExteriorAlgebra ℝ (Dual ℝ V) :=
  (formEquiv ω.toAlternatingMap).val

/-- The representation depends only on the bilinear pairing. -/
theorem exteriorTwo_eq_of_eval {ω : V [⋀^Fin 2]→L[ℝ] ℝ}
    {η : ⋀[ℝ]^2 (Dual ℝ V)}
    (h : ∀ v w, evaluateForm η ![v, w] = ω ![v, w]) :
    η.val = exteriorTwo ω := by
  apply congrArg Subtype.val
  apply evaluateForm_ext
  intro z
  rw [evaluateForm_equiv]
  have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  rw [hz, h]
  rfl

namespace ComplexCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- Both ordered-frame coefficients contain exactly the factor `2^n n!`.
The equality is in the full exterior algebra and works for any real scalar. -/
theorem fundamental_power_eq_iff_det (hA : A.PosSemidef) (hB : B.PosSemidef) (s : ℝ) :
    exteriorTwo (fundamental B) ^ Fintype.card ι =
      s • exteriorTwo (fundamental A) ^ Fintype.card ι ↔
    B.det = (s : ℂ) * A.det := by
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  change (wedgePower n (fundamentalExterior B)).val =
    (s • wedgePower n (fundamentalExterior A)).val ↔ _
  rw [Subtype.val_inj, topForm_eq_iff_evaluate (complexOrientationBasis e)]
  have scale (η : ⋀[ℝ]^(n*2) (Dual ℝ (ι → ℂ))) :
      evaluateForm (s • η) (complexOrientationBasis e) =
        s * evaluateForm η (complexOrientationBasis e) := by
    rw [evaluateForm, map_smul, LinearMap.smul_apply]
    rfl
  rw [scale, fundamental_wedge_power hB e, fundamental_wedge_power hA e, mul_left_comm s,
    mul_right_inj' (by positivity : (2:ℝ)^n * (n.factorial : ℝ) ≠ 0)]
  have imA := (Complex.nonneg_iff.mp hA.det_nonneg).2
  have imB := (Complex.nonneg_iff.mp hB.det_nonneg).2
  rw [Complex.ext_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← imA, ← imB, mul_zero,
    eq_self, and_true]

end ComplexCoordinates
end Kahler
