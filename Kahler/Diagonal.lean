module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Diagonal metric comparisons in either direction -/
@[expose] public section
namespace Kahler.Diagonal
open Finset
variable {n : ℕ} {a : Fin n → ℝ} {F T : ℝ} (pos : ∀ i, 0 < a i)
  (det : ∏ i, a i = Real.exp F) (tr : ∑ j, (a j)⁻¹ = T)
include pos det tr

theorem entry (i : Fin n) :
    a i ≤ Real.exp F * T ^ (n-1) := by
  have hinv : ∀ j, 0 ≤ (a j)⁻¹ := fun j => (inv_pos.mpr (pos j)).le
  have hT : ∀ j, (a j)⁻¹ ≤ T := fun j => (single_le_sum (fun j _ => hinv j) (mem_univ j)).trans_eq tr
  have h := prod_le_prod₀ (s := univ.erase i) (fun j _ => hinv j) (fun j _ => hT j)
  rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
  have hpos := prod_pos (s := univ.erase i) (fun j _ => pos j)
  calc
    a i = Real.exp F * ∏ j ∈ univ.erase i, (a j)⁻¹ := by
      rw [← det, ← prod_erase_mul _ a (mem_univ i), prod_inv_distrib]
      field_simp
    _ ≤ _ := mul_le_mul (le_refl _) h
      (prod_nonneg fun j _ => hinv j) (Real.exp_pos _).le

theorem gradient {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) :
    ∑ i, b i ≤ Real.exp F * T^(n-1) * ∑ i, b i / a i := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc
    b i = a i * (b i / a i) := (mul_div_cancel₀ _ (pos i).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (entry pos det tr i)
      (div_nonneg (hb i) (pos i).le)

omit tr in
/-- The cofactor estimate of Chen–Cheng I (4.6), by interchanging the metrics. -/
theorem reciprocal (i : Fin n) :
    (a i)⁻¹ ≤ Real.exp (-F) * (∑ j, a j)^(n-1) := by
  exact entry (fun j => inv_pos.mpr (pos j))
    (by rw [prod_inv_distrib, det, Real.exp_neg]) (by simp) i

omit tr in
theorem dual_trace :
    (∑ i, (a i)⁻¹) ≤ n * Real.exp (-F) * (∑ j, a j)^(n-1) := by
  have h := sum_le_sum (s := univ) fun i _ => reciprocal pos det i
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using h

/-- Gradient coercivity common to Chen–Cheng I, p. 12 and Cheng–Tian (4.69).
We bound both nonnegative factors by their sum. -/
theorem gradient_power {b : Fin n → ℝ} (hn : 0 < n) (hb : ∀ i, 0 ≤ b i) :
    (Real.exp (-F) * ∑ i, b i)^((n : ℝ)⁻¹) ≤ T + ∑ i, b i/a i := by
  let G := ∑ i, b i/a i
  have ht : 0 ≤ T := (sum_nonneg fun j _ => (inv_pos.mpr (pos j)).le).trans_eq tr
  have hg : 0 ≤ G := sum_nonneg fun j _ => div_nonneg (hb j) (pos j).le
  have h := mul_le_mul_of_nonneg_left (gradient pos det tr hb) (Real.exp_pos (-F)).le
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  apply (Real.rpow_inv_le_iff_of_pos (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun i _ => hb i))
    (add_nonneg ht hg) (by positivity : 0 < (n : ℝ))).mpr
  rw [Real.rpow_natCast]
  refine h.trans ?_
  calc T^(n-1)*G ≤ (T+G)^(n-1)*(T+G) :=
        mul_le_mul (pow_le_pow_left₀ ht (le_add_of_nonneg_right hg) _)
          (le_add_of_nonneg_left ht) hg (by positivity)
       _ = (T+G)^n := by rw [← pow_succ, Nat.sub_add_cancel hn]

end Kahler.Diagonal
