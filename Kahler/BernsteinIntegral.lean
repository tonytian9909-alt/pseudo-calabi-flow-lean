module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The mass of each Bernstein basis polynomial

Integration by parts transfers one power from one endpoint to the other.
The binomial recurrence cancels the transfer factor, including at the two
ends of the row.
-/
@[expose] public section
namespace Kahler
open intervalIntegral
open scoped Interval

private theorem bernstein_transfer (k j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (∫ t in (0:ℝ)..1, t ^ (k+1) * (1-t) ^ j) =
    ((k + 1 : ℕ) : ℝ) * (∫ t in (0:ℝ)..1, t ^ k * (1-t) ^ (j+1)) := by
  have hu : ∀ x ∈ [[(0:ℝ),1]], HasDerivAt (fun t : ℝ => t ^ (k+1))
      (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ => hasDerivAt_pow (k+1) x
  have hv : ∀ x ∈ [[(0:ℝ),1]], HasDerivAt (fun t : ℝ => (1-t) ^ (j+1))
      (-(((j + 1 : ℕ) : ℝ) * (1-x) ^ j)) x := by
    intro x _
    simpa only [Pi.pow_apply, Nat.add_sub_cancel, mul_neg_one] using!
      ((hasDerivAt_id' x).const_sub 1).pow (j+1)
  have h := integral_mul_deriv_eq_deriv_mul hu hv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [one_pow,sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul,
    zero_sub,mul_neg,mul_left_comm _ ((j + 1 : ℕ) : ℝ),mul_assoc,integral_neg,
    integral_const_mul,neg_inj] at h
  exact h

theorem choose_mul_integral_bernsteinFactor {k n : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (∫ t in (0:ℝ)..1, t ^ k * (1-t) ^ (n-k)) = ((n:ℝ)+1)⁻¹ := by
  induction k with
  | zero =>
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero]
    rw [integral_comp_sub_left (fun t : ℝ => t ^ n) 1]
    simp
  | succ k ih =>
    have step := bernstein_transfer k (n-(k+1))
    rw [show n-(k+1)+1 = n-k by omega] at step
    have coeff := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq n k)
    simp only [Nat.cast_mul] at coeff
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.sub_pos_of_lt hk).ne')
    rw [mul_left_comm,step,← mul_assoc,coeff,mul_assoc,mul_left_comm,ih (by omega)]

theorem integral_bernsteinFactor {k n : ℕ} (hk : k ≤ n) :
    (∫ t in (0:ℝ)..1, t ^ k * (1-t) ^ (n-k)) = ((n:ℝ)+1)⁻¹ / (n.choose k : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'),mul_comm]
  exact choose_mul_integral_bernsteinFactor hk

end Kahler
