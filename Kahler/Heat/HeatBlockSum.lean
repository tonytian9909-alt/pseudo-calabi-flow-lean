module

public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing a geometric family of heat blocks

The numerical step in Tian–Zheng, Lemma 5.19, (5.35b). The inner
sum at time scale j involves only larger scales i ≤ j. Reversing
this triangle charges the entire tail to its first radius. -/

@[expose] public section
namespace Kahler.HeatBlock
open Finset

variable {r V f : ℕ → ℝ} {a q C : ℝ} {n : ℕ}

/-- The tail bound follows by telescoping. Only the contraction
up to the final index is needed. -/
theorem tail_le {i J : ℕ} (le : i ≤ J) (ha : a < 1)
    (last : 0 ≤ r J) (step : ∀ j ∈ Ico i J, r (j+1) ≤ a * r j) :
    ∑ j ∈ Ico i J, r j ≤ r i / (1-a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha), sum_mul]
  calc
    _ ≤ ∑ j ∈ Ico i J, -(r (j+1) - r j) := by
      refine sum_le_sum fun j hj => ?_
      linarith only [step j hj]
    _ ≤ r i := by rw [sum_neg_distrib, sum_Ico_sub r le]; linarith only [last]

/-- A weighted Hardy inequality for partial sums. The power q can
equal one, as it does in complex dimension two. -/
theorem prefix_le (J : ℕ) (ha : a < 1) (hr : ∀ j, 0 ≤ r j)
    (step : ∀ j, r (j+1) ≤ a * r j) (hf : ∀ i, 0 ≤ f i)
    (hq : 0 < q) (small : q ≤ 1) :
    ∑ j ∈ range J, r j * (∑ i ∈ range (j+1), f i) ^ q ≤
      (∑ i ∈ range J, r i * (f i) ^ q) / (1-a) := by
  calc
    _ ≤ ∑ j ∈ range J, ∑ i ∈ range (j+1), r j * (f i) ^ q := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_sum_le_sum_rpow _ (fun i _ => hf i) hq small) (hr j)
    _ = ∑ i ∈ range J, ∑ j ∈ Ico i J, r j * (f i) ^ q := by
      apply sum_comm'
      intro j i
      simp only [mem_range,mem_Ico,Nat.lt_succ_iff]
      omega
    _ ≤ _ := by
      rw [Finset.sum_div]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right
        (tail_le (mem_range.mp hi).le ha (hr J) (fun j _ => step j))
        (Real.rpow_nonneg (hf i) _)

/-- The critical exponent turns one radius and its q-th power into
the q-th power of the n-dimensional parabolic volume. -/
theorem sum_le (J : ℕ) (hn : 2 ≤ n) (ha : a < 1) (hc : 0 ≤ C)
    (hr : ∀ i, 0 < r i) (hv : ∀ i, 0 < V i) (step : ∀ j, r (j+1) ≤ a * r j) :
    let q := ((n:ℝ)-1)⁻¹
    ∑ j ∈ range J, r j * (∑ i ∈ range (j+1), C * r i / V i) ^ q ≤
      C ^ q / (1-a) * ∑ i ∈ range J, (r i ^ n / V i) ^ q := by
  intro q
  have bound : 1 ≤ (n:ℝ)-1 := by
    have dim : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [dim]
  have pos := zero_lt_one.trans_le bound
  have gain : (n:ℝ) * q = q+1 := by
    have h : ((n:ℝ)-1) * q = 1 := mul_inv_cancel₀ pos.ne'
    linarith only [h]
  have nn (i : ℕ) : 0 ≤ C * r i / V i :=
    div_nonneg (mul_nonneg hc (hr i).le) (hv i).le
  refine (prefix_le J ha (fun j => (hr j).le) step nn
    (inv_pos.mpr pos) (inv_le_one_of_one_le₀ bound)).trans_eq ?_
  rw [div_mul_eq_mul_div, mul_sum]
  apply congrArg (· / (1-a))
  refine sum_congr rfl fun i _ => ?_
  change r i * (C * r i / V i) ^ q = C ^ q * (r i ^ n / V i) ^ q
  rw [Real.div_rpow (mul_nonneg hc (hr i).le) (hv i).le,
    Real.mul_rpow hc (hr i).le, Real.div_rpow (pow_nonneg (hr i).le _) (hv i).le,
    ← Real.rpow_natCast_mul (hr i).le, gain, Real.rpow_add_one (hr i).ne']
  ring

end Kahler.HeatBlock
