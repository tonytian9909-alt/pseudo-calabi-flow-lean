module

public import Kahler.ComplexCoordinates
import Kahler.CoordinateJacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior closure and symmetry of the Wirtinger derivatives

A matrix field represents a real (1,1)-form by taking minus twice the
imaginary part of its pairing. The forward test on the coordinate
vectors requires no regularity hypotheses.
-/
@[expose] public section
noncomputable section
namespace Kahler.ComplexCoordinates
open ComplexHessian Filter
open Complex (I)
open scoped ComplexConjugate Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => (ι → ℂ)

/-- Directional variation of the real two-form on constant vectors. -/
def variation (T : W → Matrix ι ι ℂ) (z u v w : W) : ℝ :=
  -2 * (∑ i, ∑ j, v i * (fderiv ℝ (fun y => T y i j) z u) * conj (w j)).im

variable {T : (ι → ℂ) → Matrix ι ι ℂ} {z : ι → ℂ}

/-- The cyclic exterior derivative vanishes only if ∂T is symmetric.
Rotating the first two arguments leaves the third term unchanged. -/
theorem dz_symm_of_cyclic
    (cyc : ∀ u v w, variation T z u v w - variation T z v u w + variation T z w u v = 0)
    (i j k : ι) :
    dz (X i) (Y i) (fun y => T y j k) z = dz (X j) (Y j) (fun y => T y i k) z := by
  have h₁ := cyc (X i) (X j) (Y k)
  have h₂ := cyc (Y i) (Y j) (Y k)
  have h₃ := cyc (X i) (X j) (X k)
  have h₄ := cyc (Y i) (Y j) (X k)
  apply Complex.ext
  · simp [variation,X,Y,Pi.single_apply,apply_ite,ite_mul,dz] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  · simp [variation,X,Y,Pi.single_apply,apply_ite,ite_mul,dz] at h₃ h₄ ⊢
    linarith only [h₃,h₄]

private def holPart (T : W → Matrix ι ι ℂ) (z u v w : W) : ℂ :=
  ∑ k, ∑ j, ∑ i, u i * v j * dz (X i) (Y i) (fun y => T y j k) z * conj (w k)

private theorem holPart_symm
    (sym : ∀ i j k, dz (X i) (Y i) (fun y => T y j k) z =
      dz (X j) (Y j) (fun y => T y i k) z) (u v w : W) :
    holPart T z u v w = holPart T z v u w := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sym i j k,mul_comm (u i)]

private theorem variation_split (herm : ∀ᶠ y in 𝓝 z, (T y).IsHermitian) (u v w : W) :
    variation T z u v w = -2 * ((holPart T z u v w).im - (holPart T z u w v).im) := by
  have hc (j k : ι) (x : W) : conj (fderiv ℝ (fun y => T y k j) z x) =
      fderiv ℝ (fun y => T y j k) z x := by
    have e : Complex.conjCLE ∘ (fun y => T y k j) =ᶠ[𝓝 z] (fun y => T y j k) :=
      herm.mono fun _ h => h.apply j k
    rw [← e.fderiv_eq,Complex.conjCLE.comp_fderiv]
    rfl
  have eq : (∑ j, ∑ k, v j * fderiv ℝ (fun y => T y j k) z u * conj (w k)) =
      holPart T z u v w + conj (holPart T z u w v) := by
    unfold holPart
    rw [Finset.sum_comm]
    conv_rhs => rhs; rhs; rw [Finset.sum_comm]
    simp only [map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [expand u,map_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have split : u i • X i = (u i).re • X i + (u i).im • Y i := by
      rw [Y_eq,← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
    simp only [split,map_add,map_smul,Complex.real_smul,dz,map_mul,map_div₀,map_sub,
      Complex.conj_I,hc,map_ofNat,starRingEnd_self_apply]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  rw [variation,eq,Complex.add_im,Complex.conj_im,sub_eq_add_neg]

/-- Converse for a locally Hermitian matrix field. Only the germ of
the Hermitian identity is needed to conjugate the real derivatives. -/
theorem cyclic_of_dz_symm (herm : ∀ᶠ y in 𝓝 z, (T y).IsHermitian)
    (sym : ∀ i j k, dz (X i) (Y i) (fun y => T y j k) z =
      dz (X j) (Y j) (fun y => T y i k) z) (u v w : W) :
    variation T z u v w - variation T z v u w + variation T z w u v = 0 := by
  simp only [variation_split herm]
  rw [holPart_symm sym v u w,holPart_symm sym w u v,holPart_symm sym w v u]
  ring

end Kahler.ComplexCoordinates
