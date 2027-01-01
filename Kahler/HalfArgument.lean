module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dyadic control of a centered logarithmic moment

The proof of Tian–Zheng (3.30)–(3.31) uses only the derivative at
zero and a scalar inequality on the prescribed interval.
-/
@[expose] public section
namespace Kahler
open Filter
open scoped Topology

/-- The slope at zero along the ray through a controls the terminal
error for both signs of a, including the constant ray. -/
theorem half_argument_limit {f : ℝ → ℝ} (hz : f 0 = 0) (hd : HasDerivAt f 0 0) (a : ℝ) :
    Tendsto (fun j : ℕ => 2^j * f ((1/2)^j * a)) atTop (𝓝 0) := by
  have d : HasDerivAt (fun s => f (s*a)) 0 0 := by
    have h : HasDerivAt f 0 (0*a) := by rwa [zero_mul]
    simpa only [Function.comp_def,zero_mul] using h.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const a)
  have small := tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simpa only [Function.comp_def,zero_add,zero_mul,hz,sub_zero,smul_eq_mul,one_div,
    ← inv_pow,inv_inv] using d.tendsto_slope_zero_right.comp small

/-- Subtracting the quadratic term makes the iteration homogeneous.
No sign assumptions on f or C are needed. -/
theorem half_argument {f : ℝ → ℝ} {C D : ℝ} (hz : f 0 = 0) (hd : HasDerivAt f 0 0)
    (step : ∀ t : ℝ, |t| ≤ D → f t ≤ 2*f (t/2) + C*t^2/2)
    {a : ℝ} (ha : |a| ≤ D) : f a ≤ C*a^2 := by
  let g (t : ℝ) := f t - C*t^2
  have zero : g 0 = 0 := by simp [g,hz]
  have deriv : HasDerivAt g 0 0 := by
    have d := hasDerivAt_id' (0:ℝ)
    simpa only [g,pow_two,mul_zero,zero_mul,add_zero,sub_zero] using!
      hd.sub ((d.mul d).const_mul C)
  have one (t : ℝ) (ht : |t| ≤ D) : g t ≤ 2 * g (t/2) := by
    unfold g
    linarith only [step t ht]
  have iter (j : ℕ) : g a ≤ 2^j * g ((1/2)^j * a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have inside : |(1/2)^j * a| ≤ D := by
        rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (1/2)^j)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (pow_le_one₀ (by norm_num) (by norm_num))).trans ha
      rw [pow_succ,pow_succ,mul_assoc,mul_right_comm ((1/2:ℝ)^j),← div_eq_mul_one_div]
      exact ih.trans (mul_le_mul_of_nonneg_left (one _ inside) (by positivity))
  exact sub_nonpos.mp (ge_of_tendsto (half_argument_limit zero deriv a)
    (Eventually.of_forall iter))

end Kahler
