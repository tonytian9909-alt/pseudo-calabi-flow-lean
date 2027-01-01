module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The mass of each Bernstein basis polynomial

At integer parameters the beta integral gives the ratio of factorials.
The binomial factor cancels both numerator factorials.
-/
@[expose] public section
namespace Kahler

theorem choose_mul_integral_bernsteinFactor {k n : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (∫ t in (0:ℝ)..1, t ^ k * (1-t) ^ (n-k)) = ((n:ℝ)+1)⁻¹ := by
  have beta := Complex.betaIntegral_eq_Gamma_mul_div (k + 1) (↑(n-k) + 1)
    (by simp; positivity) (by simp; positivity)
  have sum : (k : ℂ) + 1 + (↑(n-k) + 1) = ↑(n+1 : ℕ) + 1 := by
    rw [← add_assoc, add_right_comm (k : ℂ), ← Nat.cast_add, Nat.add_sub_of_le hk, Nat.cast_succ]
  rw [sum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Nat.factorial_succ] at beta
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast] at beta ⊢
  rw [beta, ← mul_div_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.choose_mul_factorial_mul_factorial hk, Nat.cast_mul, Nat.cast_succ,
    mul_comm ((n : ℂ) + 1), div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem integral_bernsteinFactor {k n : ℕ} (hk : k ≤ n) :
    (∫ t in (0:ℝ)..1, t ^ k * (1-t) ^ (n-k)) = ((n:ℝ)+1)⁻¹ / (n.choose k : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'),mul_comm]
  exact choose_mul_integral_bernsteinFactor hk

end Kahler
