module

public import Kahler.RealMetricForm
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Tactic.Ring

/-! # The real fundamental two-form of a Hermitian matrix

Use row vectors and the same factor two as the real metric. Alternating
the pairing for iA gives a real two-form even off the Hermitian subspace.
The extension is real linear, so one can differentiate a matrix family
in the ambient space.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open Matrix MatrixCalculus ContinuousAlternatingMap
open scoped ComplexConjugate Matrix.Norms.Operator ContDiff

variable {ι : Type*} [Fintype ι]
local notation "W" => (ι → ℂ)

/-- The convention is $ω = i ∑ A_{ij} dz_i ∧ d\bar z_j$. The alternating sum has
two terms, hence the factor one half in front of the real metric. -/
def fundamental (A : Matrix ι ι ℂ) : W [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatizeUncurryFin ((ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv ∘L
    ((2 : ℝ)⁻¹ • realMetricForm (Complex.I • A)))

theorem fundamental_eval (A : Matrix ι ι ℂ) (v : Fin 2 → W) :
    fundamental A v = -(v 0 ⬝ᵥ A *ᵥ star (v 1)).im + (v 1 ⬝ᵥ A *ᵥ star (v 0)).im := by
  rw [fundamental,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul]
  change (2 : ℝ)⁻¹ * realMetricForm (Complex.I • A) (v 0) (v 1) +
    -((2 : ℝ)⁻¹ * realMetricForm (Complex.I • A) (v 1) (v 0)) = _
  simp only [realMetricForm_apply,smul_mulVec,dotProduct_smul,smul_eq_mul,Complex.I_mul_re]
  ring

theorem fundamental_apply_dot {A : Matrix ι ι ℂ} (herm : A.IsHermitian) (v w : W) :
    fundamental A ![v,w] = -2 * (v ⬝ᵥ A *ᵥ star w).im := by
  have h : w ⬝ᵥ A *ᵥ star v = conj (v ⬝ᵥ A *ᵥ star w) := by
    rw [dotProduct_mulVec,dotProduct_star,star_vecMul,herm.eq,Complex.star_def]
  rw [fundamental_eval]
  change -(v ⬝ᵥ A *ᵥ star w).im + (w ⬝ᵥ A *ᵥ star v).im = _
  rw [h,Complex.conj_im]
  ring

theorem fundamental_apply {A : Matrix ι ι ℂ} (herm : A.IsHermitian) (v w : W) :
    fundamental A ![v,w] = -2 * (∑ i, ∑ j, v i * A i j * conj (w j)).im := by
  rw [fundamental_apply_dot herm]
  simp only [mulVec,dotProduct,Pi.star_apply,Complex.star_def,Finset.mul_sum,mul_assoc]

theorem fundamental_metric {A : Matrix ι ι ℂ} (herm : A.IsHermitian) (v w : W) :
    fundamental A ![v,w] = realMetricForm A (Complex.I • v) w := by
  rw [fundamental_apply_dot herm,realMetricForm_apply,smul_dotProduct,smul_eq_mul,Complex.I_mul_re]
  ring

def fundamentalCLM : Matrix ι ι ℂ →L[ℝ] W [⋀^Fin 2]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fundamental
    map_add' := by
      intro A B
      ext v
      change fundamental (A+B) v = fundamental A v + fundamental B v
      simp only [fundamental_eval,add_mulVec,dotProduct_add,Complex.add_im]
      ring
    map_smul' := by
      intro t A
      ext v
      change fundamental (t • A) v = t * fundamental A v
      simp only [fundamental_eval,smul_mulVec,dotProduct_smul,Complex.smul_im,smul_eq_mul]
      ring }

theorem fundamentalCLM_apply (A : Matrix ι ι ℂ) : fundamentalCLM A = fundamental A := rfl

theorem fundamental_smooth : ContDiff ℝ ∞ (fundamental (ι := ι)) :=
  (fundamentalCLM (ι := ι)).contDiff

end Kahler.ComplexCoordinates
