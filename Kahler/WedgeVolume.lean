module

public import Kahler.Wedge
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! # The mixed determinant derivative in a fixed diagonal frame

If A is the diagonal matrix of the moving metric and I is the background,
then the mixed derivative of det(A + tI + sF) / det A is the mixed trace
of F. No smooth choice of eigenbasis or diagonalization of F is needed.
-/
@[expose] public section
namespace Kahler.Wedge
open Finset Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]

private theorem moved_outside {σ : Equiv.Perm ι} (h : σ ≠ 1) (i : ι) :
    ∃ j ∈ univ.erase i, σ j ≠ j := by
  obtain ⟨j, hj⟩ := not_forall.mp (mt Equiv.Perm.ext_iff.mpr h)
  change σ j ≠ j at hj
  by_cases e : j = i
  · subst j
    exact ⟨σ i, mem_erase.mpr ⟨hj, mem_univ _⟩, fun e => hj (σ.injective e)⟩
  · exact ⟨j, mem_erase.mpr ⟨e, mem_univ _⟩, hj⟩

section Field
variable [NontriviallyNormedField 𝕜]

/-- First variation at any diagonal matrix, even a singular one. -/
theorem det_variation (a : ι → 𝕜) (F : Matrix ι ι 𝕜) :
    HasDerivAt (fun s : 𝕜 => (diagonal a + s • F).det)
      (∑ i, (∏ j ∈ univ.erase i, a j) * F i i) 0 := by
  let A (σ : Equiv.Perm ι) (i : ι) (s : 𝕜) := diagonal a (σ i) i + s * F (σ i) i
  have d (σ : Equiv.Perm ι) (i : ι) : HasDerivAt (A σ i) (F (σ i) i) 0 := by
    simpa only [A, one_mul] using
      (((hasDerivAt_id' (0 : 𝕜)).mul_const (F (σ i) i)).const_add (diagonal a (σ i) i))
  have D := HasDerivAt.fun_sum (u := univ) (fun σ _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => d σ i)).const_mul
      ((Equiv.Perm.sign σ : ℤ) : 𝕜))
  rw [sum_eq_single_of_mem 1 (mem_univ _)] at D
  · simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa [A] using D
  · intro σ _ hσ
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨j, hj, h⟩ := moved_outside hσ i
    rw [prod_eq_zero hj (show A σ j 0 = 0 by simp [A, diagonal_apply_ne a h]), zero_smul]

omit [Fintype ι] in
private theorem prod_without {a : ι → 𝕜} (ha : ∀ i, a i ≠ 0)
    {S : Finset ι} {i : ι} (hi : i ∈ S) :
    ∏ j ∈ S.erase i, a j = (∏ j ∈ S, a j) * (a i)⁻¹ := by
  rw [← mul_prod_erase S a hi, mul_comm (a i), mul_assoc, mul_inv_cancel₀ (ha i), mul_one]

omit [Fintype ι] in
private theorem prod_variation {a : ι → 𝕜} (ha : ∀ i, a i ≠ 0) (S : Finset ι) :
    HasDerivAt (fun t : 𝕜 => ∏ j ∈ S, (a j + t))
      ((∏ j ∈ S, a j) * (∑ j ∈ S, (a j)⁻¹)) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := S) (fun j _ =>
    (hasDerivAt_id' (0 : 𝕜)).const_add (a j))
  simp only [add_zero, smul_eq_mul, mul_one] at h
  rw [mul_sum, sum_congr rfl (fun i hi => (prod_without ha hi).symm)]
  exact h

/-- Mixed variation with one slot equal to the identity. The two
omitted indices are distinct, also when the dimension is one. -/
theorem det_mixed_variation {a : ι → 𝕜} (ha : ∀ i, a i ≠ 0) (F : Matrix ι ι 𝕜) :
    HasDerivAt (fun t : 𝕜 => deriv (fun s : 𝕜 =>
      (diagonal (fun i => a i + t) + s • F).det / (diagonal a).det) 0)
      (∑ i, ((∑ j, (a j)⁻¹) - (a i)⁻¹) * (a i)⁻¹ * F i i) 0 := by
  have hd (t : 𝕜) := ((det_variation (fun i => a i + t) F).div_const (diagonal a).det).deriv
  simp_rw [hd]
  have h := (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    (prod_variation ha (univ.erase i)).mul_const (F i i))).div_const (diagonal a).det
  rw [sum_div] at h
  convert h using 1
  refine sum_congr rfl fun i hi => ?_
  rw [prod_without ha hi, sum_erase_eq_sub hi, det_diagonal]
  have hn := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => ha i)
  apply (eq_div_iff hn).mpr
  ring

end Field

/-- For real or complex tests with real diagonal the mixed derivative
is exactly the real contraction used in the positive pairing. -/
theorem contract_hasDerivAt [RCLike 𝕜] {a f : ι → ℝ} (ha : ∀ i, 0 < a i)
    (F : Matrix ι ι 𝕜) (hf : ∀ i, F i i = (f i : 𝕜)) :
    HasDerivAt (fun t : 𝕜 => deriv (fun s : 𝕜 =>
      (diagonal (fun i => (a i : 𝕜) + t) + s • F).det /
        (diagonal (fun i => (a i : 𝕜))).det) 0)
      ((contract (fun i => (a i)⁻¹) f : ℝ) : 𝕜) 0 := by
  have h := det_mixed_variation (a := fun i => (a i : 𝕜))
    (fun i => RCLike.ofReal_ne_zero.mpr (ha i).ne') F
  simpa only [hf, contract, weight, trace, RCLike.ofReal_sum, RCLike.ofReal_mul,
    RCLike.ofReal_sub, RCLike.ofReal_inv] using h

end Kahler.Wedge
