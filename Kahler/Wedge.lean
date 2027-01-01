module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # The mixed trace in an orthonormal diagonal frame

The background metric is the identity. The moving inverse metric has
entries wᵢ. With T = ∑ wᵢ, the mixed contraction of a form with diagonal
entries fᵢ is ∑ᵢ wᵢ (T − wᵢ) fᵢ. For ordinary exterior powers and n ≥ 2
the intended normalization is n(n−1) times the ratio of the mixed wedge
to the moving volume. We prove the frame algebra here. Identifying these
expressions with differential forms still requires the geometric model.
-/
@[expose] public section
noncomputable section
namespace Kahler.Wedge
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

def trace (w : ι → ℝ) : ℝ := ∑ i, w i
def weight (w : ι → ℝ) (i : ι) : ℝ := (trace w - w i) * w i
def contract (w f : ι → ℝ) : ℝ := ∑ i, weight w i * f i
def remainder (w : ι → ℝ) := contract w (fun _ => 1)

theorem contract_eq (w f : ι → ℝ) :
    contract w f = trace w * (∑ i, w i * f i) - ∑ i, w i ^ 2 * f i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold weight; ring

theorem remainder_eq (w : ι → ℝ) : remainder w = trace w ^ 2 - ∑ i, w i ^ 2 := by
  simp only [remainder, contract_eq, mul_one, trace, sq]

/-- The moving metric contributes (n−1)T. This prefactor is required
when the mixed trace and the Laplacian use the above conventions. -/
theorem contract_metric {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    contract (fun i => (a i)⁻¹) a =
      ((Fintype.card ι : ℝ) - 1) * trace (fun i => (a i)⁻¹) := by
  unfold contract weight
  simp_rw [mul_assoc, inv_mul_cancel₀ (ha _).ne', mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold trace
  ring

theorem contract_potential {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    contract (fun i => (a i)⁻¹) (fun i => a i - 1) =
      ((Fintype.card ι : ℝ) - 1) * trace (fun i => (a i)⁻¹) - remainder (fun i => (a i)⁻¹) := by
  rw [← contract_metric ha]
  simp only [remainder, contract, mul_sub, Finset.sum_sub_distrib]

/-- The frame formula makes sense also in dimension one, where no
negative exterior power is needed. -/
theorem weight_eq_zero [Subsingleton ι] (w : ι → ℝ) (i : ι) : weight w i = 0 := by
  have : Unique ι := ⟨⟨i⟩, fun _ => Subsingleton.elim _ _⟩
  simp [weight, trace, show (default : ι) = i from Subsingleton.elim _ _]

variable {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
include hw

theorem weight_nonneg (i : ι) : 0 ≤ weight w i :=
  mul_nonneg (sub_nonneg.mpr (Finset.single_le_sum (f := w) (fun j _ => hw j)
    (Finset.mem_univ i))) (hw i)

theorem contract_nonneg {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ contract w f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg hw i) (hf i)

theorem remainder_nonneg : 0 ≤ remainder w := contract_nonneg hw (fun _ => zero_le_one)

theorem matrix_posSemidef [DecidableEq ι] : (Matrix.diagonal (weight w)).PosSemidef :=
  Matrix.PosSemidef.diagonal (weight_nonneg hw)

omit hw in
theorem trace_mul [DecidableEq ι] (w : ι → ℝ) (F : Matrix ι ι ℝ) :
    (Matrix.diagonal (weight w) * F).trace = contract w (fun i => F i i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, contract]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Use E = ℂ as a real inner product space for complex derivatives. -/
def metric (w : ι → ℝ) (v h : ι → E) : ℝ := ∑ i, w i * ⟪v i, h i⟫
def pair (w : ι → ℝ) (v h : ι → E) : ℝ := metric (weight w) v h

theorem metric_nonneg (v : ι → E) : 0 ≤ metric w v v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) real_inner_self_nonneg

theorem metric_gram (v h : ι → E) : metric w v h ^ 2 ≤ metric w v v * metric w h h := by
  unfold metric
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hw i) real_inner_self_nonneg)
    (fun i _ => mul_nonneg (hw i) real_inner_self_nonneg) ?_
  intro i _
  rw [mul_pow, mul_mul_mul_comm, ← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v i) (h i)) 2) (sq_nonneg _)

theorem pair_nonneg (v : ι → E) : 0 ≤ pair w v v := metric_nonneg (weight_nonneg hw) v

theorem pair_gram (v h : ι → E) : pair w v h ^ 2 ≤ pair w v v * pair w h h :=
  metric_gram (weight_nonneg hw) v h

theorem pair_le (v : ι → E) : pair w v v ≤ trace w * metric w v v := by
  unfold pair metric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ (hw i)) (hw i)) real_inner_self_nonneg

theorem pair_gram_le (v h : ι → E) :
    pair w v h ^ 2 ≤ pair w v v * (trace w * metric w h h) :=
  (pair_gram hw v h).trans (mul_le_mul_of_nonneg_left (pair_le hw h) (pair_nonneg hw v))

end Kahler.Wedge
