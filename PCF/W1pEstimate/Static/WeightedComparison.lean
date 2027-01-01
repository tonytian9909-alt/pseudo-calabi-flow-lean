module

public import PCF.W1pEstimate.Static.Pointwise
import Mathlib.Tactic.Linarith

/-! # Converting the inverse trace to a weighted forward trace -/
@[expose] public section
noncomputable section
namespace PCF.ContinuationEstimates.Static

/-- Only the lower bound on the exponent enters the comparison. -/
def inverseTraceCost (n : ℕ) (B h : ℝ) :=
  (1 + n * Real.exp B) * Real.exp h ^ (n : ℝ)

theorem inverseTraceCost_nonneg (n : ℕ) (B h : ℝ) : 0 ≤ inverseTraceCost n B h :=
  mul_nonneg (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le))
    (Real.rpow_nonneg (Real.exp_pos _).le _)

/-- Weighted (4.170). The +1 on the right uses h ≥ 0.
No volume normalization or estimate of an evolving quantity is used. -/
theorem inverse_trace_weighted {n : ℕ} {B F H h : ℝ} {e : Fin n → ℝ}
    (he : ∀ i, 0 < e i) (hd : ∏ i, e i = Real.exp F) (hf : |F| ≤ B)
    (hh : 0 ≤ h) (hl : -h ≤ H) :
    1 + ∑ i, (e i)⁻¹ ≤ inverseTraceCost n B h *
      ((Real.exp H * ∑ i, e i) ^ (n : ℝ) + 1) := by
  have ht := Finset.sum_nonneg (s := Finset.univ) fun i _ => (he i).le
  have hw : (1 : ℝ) ≤ Real.exp h * Real.exp H := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hT := le_mul_of_one_le_left ht hw
  rw [mul_assoc] at hT
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hu := Real.rpow_le_rpow ht hT hn
  rw [Real.mul_rpow (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le ht)] at hu
  refine (inverse_trace he hd hf).trans ?_
  rw [inverseTraceCost, mul_assoc, mul_add (Real.exp h ^ (n : ℝ)), mul_one]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hu (Real.one_le_rpow (Real.one_le_exp_iff.mpr hh) hn))
    (add_nonneg zero_le_one (mul_nonneg hn (Real.exp_pos _).le))

end PCF.ContinuationEstimates.Static
