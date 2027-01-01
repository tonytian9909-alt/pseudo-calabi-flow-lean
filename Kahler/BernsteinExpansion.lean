module

public import Kahler.BernsteinIntegral
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integrating a homogenized polynomial on the unit segment

Using degree n, possibly larger than the degree of p, supplies the
complementary powers of 1-s. The slope s/(1-s) represents the affine
chart away from s = 1. The integral ignores this exceptional endpoint.
-/
@[expose] public section
namespace Kahler
open Polynomial

/-- Recover a function on the half-open segment from its polynomial in
the nonnegative slope, both for top powers and their first variations. -/
theorem homogeneous_eval_of_slope {n : ℕ} {p : ℝ[X]} {f : ℝ → ℝ}
    (ev : ∀ t : ℝ, 0 ≤ t → p.eval t = (1+t)^n * f (t/(1+t)))
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    f s = (1-s)^n * p.eval (s/(1-s)) := by
  have h := sub_pos.mpr hs.2
  have e := ev (s/(1-s)) (div_nonneg hs.1 h.le)
  have factor : 1 + s/(1-s) = (1-s)⁻¹ := by field_simp; ring
  rw [factor, div_inv_eq_mul, div_mul_cancel₀ _ h.ne'] at e
  rw [e, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h.ne'), one_mul]

theorem homogeneous_eval_eq_sum {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {s : ℝ} (hs : s ≠ 1) :
    (1-s)^n * p.eval (s/(1-s)) =
      ∑ k ∈ Finset.range (n+1), p.coeff k * (s^k * (1-s)^(n-k)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [div_pow, pow_sub₀ _ (sub_ne_zero.mpr hs.symm) le]
  ring

/-- Each coefficient contributes its reciprocal binomial weight times
the common mass of a Bernstein basis polynomial. -/
theorem integral_homogeneous_eval {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (∫ s in (0:ℝ)..1, (1-s)^n * p.eval (s/(1-s))) =
      ((n:ℝ)+1)⁻¹ * ∑ k ∈ Finset.range (n+1), p.coeff k / (n.choose k : ℝ) := by
  let term (k : ℕ) (s : ℝ) := p.coeff k * (s^k * (1-s)^(n-k))
  calc
    _ = ∫ s in (0:ℝ)..1, ∑ k ∈ Finset.range (n+1), term k s :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun _ hs =>
        homogeneous_eval_eq_sum hp hs.2.ne
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (f := term) (fun k _ =>
        Continuous.intervalIntegrable (by unfold term; fun_prop) _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      unfold term
      rw [intervalIntegral.integral_const_mul, integral_bernsteinFactor le]
      ring

end Kahler
