module

public import Kahler.RealGram
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.Basis.Prod

/-! # Product of a scaled metric with the Euclidean line

The extra direction has unit length. Scaling the horizontal metric by
ℓ² therefore multiplies the volume density by ℓ to the horizontal real
dimension, even though the Gram matrix has one more row and column.
-/
@[expose] public section
noncomputable section
namespace Kahler

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous bilinear form ℓ²B + ds² on E × ℝ. -/
def productMetricForm (l : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  let π₁ := ContinuousLinearMap.fst ℝ E ℝ
  let π₂ := ContinuousLinearMap.snd ℝ E ℝ
  l^2 • B.bilinearComp π₁ π₁ + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp π₂ π₂

theorem productMetricForm_apply (l : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (p q : E × ℝ) :
    productMetricForm l B p q = l^2 * B p.1 q.1 + p.2 * q.2 := rfl

variable {B : E →L[ℝ] E →L[ℝ] ℝ}

theorem productMetricForm_symm (l : ℝ) (hB : ∀ v w, B v w = B w v) (p q : E × ℝ) :
    productMetricForm l B p q = productMetricForm l B q p := by
  rw [productMetricForm_apply, productMetricForm_apply, hB p.1 q.1, mul_comm p.2 q.2]

theorem productMetricForm_pos {l : ℝ} (hl : 0 < l) (hB : ∀ v, v ≠ 0 → 0 < B v v)
    (p : E × ℝ) (hp : p ≠ 0) : 0 < productMetricForm l B p p := by
  rw [productMetricForm_apply]
  by_cases h : p.1 = 0
  · have ne : p.2 ≠ 0 := fun e => hp (Prod.ext h e)
    simpa [h] using mul_self_pos.mpr ne
  · exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hl 2) (hB _ h)) (mul_self_nonneg _)

end

namespace MatrixCalculus
open Matrix
variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℂ)
local notation "I" => ((ι × Fin 2) ⊕ Unit)

/-- Append the unit vector in the line to the real coordinate basis. -/
def productCoordinateBasis : Module.Basis I ℝ (E × ℝ) :=
  realCoordinateBasis.prod (Module.Basis.singleton Unit ℝ)

def productGram (P : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => P (productCoordinateBasis i) (productCoordinateBasis j)

theorem productGram_apply (P : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) (i j : I) :
    productGram P i j = P (productCoordinateBasis i) (productCoordinateBasis j) := rfl

theorem productGram_eq (l : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    productGram (productMetricForm l B) = fromBlocks (l^2 • realGram B) 0 0 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [productGram_apply, productCoordinateBasis, productMetricForm_apply, realGram_apply]

variable [DecidableEq ι]

theorem det_productGram (l : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (productGram (productMetricForm l B)).det =
      (l ^ (2 * Fintype.card ι))^2 * (realGram B).det := by
  rw [productGram_eq, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul,
    Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card ι), ← pow_mul,
    mul_comm 2 (2 * Fintype.card ι), pow_mul]

theorem sqrt_det_productGram (l : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    Real.sqrt (productGram (productMetricForm l B)).det =
      l ^ (2 * Fintype.card ι) * Real.sqrt (realGram B).det := by
  have h : 0 ≤ l ^ (2 * Fintype.card ι) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg l) _
  rw [det_productGram, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h]

end MatrixCalculus
end Kahler
